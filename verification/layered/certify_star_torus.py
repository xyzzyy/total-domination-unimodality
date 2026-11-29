"""Build and certify a bipartite graph with bundled roots and leaf stars."""
from argparse import ArgumentParser
from collections import Counter, deque
from decimal import Decimal, localcontext
from hashlib import sha256
from itertools import product
from math import comb
import json
from pathlib import Path
import sys

sys.set_int_max_str_digits(0)
HERE = Path(__file__).resolve().parent
from flint import fmpz_poly as Poly

X = Poly([0, 1])
ONE = Poly([1])
ZERO = Poly([])


def root_profiles(stars, b_count):
    if isinstance(stars[0], int):
        return (stars,) * b_count
    assert len(stars) == b_count
    return stars


def graph(width, length, a_count, b_count, stars, twist, previous, current):
    names = []
    edges = []

    def vertex(name):
        result = len(names)
        names.append(name)
        return result

    a_roots = [[[vertex(('A', layer, position, root)) for root in range(a_count)]
                for position in range(width)] for layer in range(length)]
    b_roots = [[[vertex(('B', layer, position, root)) for root in range(b_count)]
                for position in range(width)] for layer in range(length)]
    profiles = root_profiles(stars, b_count)
    for layer, position in product(range(length), range(width)):
        neighbors = [(layer, (position + shift) % width) for shift in current]
        wrap = -twist if layer == 0 else 0
        neighbors += [((layer - 1) % length, (position + shift + wrap) % width)
                      for shift in previous]
        for b, profile in zip(b_roots[layer][position], profiles):
            for target_layer, target_position in neighbors:
                for a in a_roots[target_layer][target_position]:
                    clause = vertex(('bridge', a, b))
                    edges.extend(((a, clause), (b, clause)))
            for index, size in enumerate(profile):
                guard = vertex(('guard', b, index))
                edges.append((b, guard))
                for leaf_index in range(size):
                    leaf = vertex(('leaf', guard, leaf_index))
                    edges.append((guard, leaf))
    return names, sorted(tuple(sorted(edge)) for edge in edges)


def parse_graph(names, edges):
    adjacency = [set() for _ in names]
    for u, v in edges:
        assert 0 <= u < v < len(names) and v not in adjacency[u]
        adjacency[u].add(v)
        adjacency[v].add(u)
    side = {0: 0}
    queue = deque([0])
    while queue:
        u = queue.popleft()
        for v in adjacency[u]:
            if v not in side:
                side[v] = 1 - side[u]
                queue.append(v)
            assert side[v] != side[u]
    assert len(side) == len(names)
    return adjacency, side


def mask_weights(full, unrestricted, width):
    partial = unrestricted - full
    return [full ** (width - k) * partial ** k for k in range(width + 1)]


def trace_sum(counts, row_weights, column_weights, length, twist):
    width = len(row_weights) - 1
    masks = range(1 << width)
    pops = [m.bit_count() for m in masks]
    groups = [[[] for _ in column_weights] for _ in masks]
    for source, target in product(masks, masks):
        groups[target][counts[source][target]].append(source)

    def rotate(mask, shift):
        return ((mask << shift) | (mask >> (width - shift))) & ((1 << width) - 1)

    result = ZERO
    remaining = set(masks)
    for start in masks:
        if start not in remaining:
            continue
        orbit = {rotate(start, s) for s in range(width)}
        remaining.difference_update(orbit)
        states = [ONE if s == start else ZERO for s in masks]
        for _ in range(length):
            updated = []
            for target in masks:
                value = sum((weight * sum((states[s] for s in sources), ZERO)
                             for weight, sources in zip(column_weights, groups[target])
                             if sources), ZERO)
                updated.append(row_weights[pops[target]] * value)
            states = updated
        result += len(orbit) * states[rotate(start, twist % width)]
    return result


def by_a_masks(width, length, a_count, b_count, stars, twist, previous, current):
    # Each state records the partially selected A bundles. A B bundle has
    # no restrictions on its roots exactly when its adjacent A bundles are full.
    full_a, any_a = X ** a_count, (1 + X) ** a_count
    profiles = root_profiles(stars, b_count)
    full_b = any_b = ONE
    for profile, copies in Counter(profiles).items():
        root_b = X * (1 + X) ** sum(profile)
        no_root_b = ONE
        for size in profile:
            no_root_b *= (1 + X) ** size - 1
        full_b *= root_b ** copies
        any_b *= (root_b + no_root_b) ** copies
    masks = range(1 << width)
    sources = [sum(1 << ((p + shift) % width) for shift in previous) for p in range(width)]
    targets = [sum(1 << ((p + shift) % width) for shift in current) for p in range(width)]
    counts = [[sum(not (source & s or target & t) for s, t in zip(sources, targets))
               for target in masks] for source in masks]
    b_weights = [full_b ** (width - k) * any_b ** k for k in range(width + 1)]
    left = trace_sum(counts, mask_weights(full_a, any_a, width), b_weights,
                     length, -twist)
    degree = (len(previous) + len(current)) * b_count
    right = X ** (length * width * sum(map(len, profiles)))
    right *= ((1 + X) ** degree - 1) ** (length * width * a_count)
    return left * right


def by_edge_neighborhoods(names, edges, width, length, twist):
    # Reconstruct the independent covering problems from the graph. The first
    # factor covers one side with forced guards and disjoint bridge neighborhoods.
    adj, side = parse_graph(names, edges)
    side_zero = [v for v in range(len(adj)) if side[v] == 0]
    side_one = [v for v in range(len(adj)) if side[v] == 1]
    forced = {next(iter(adj[v])) for v in side_zero if len(adj[v]) == 1}
    right = X ** len(forced)
    available = set(side_one) - forced
    for v in side_zero:
        if adj[v] & forced:
            continue
        assert adj[v] <= available
        right *= (1 + X) ** len(adj[v]) - 1
        available.difference_update(adj[v])
    right *= (1 + X) ** len(available)

    # The second factor uses inclusion-exclusion on the bridge clauses. Group
    # edges into complete joins on roots. Expand by the number of distinct B
    # bundles that contain absent roots, using cyclic elimination on B layers.
    a_groups = {}
    b_groups = {}
    for v in side_zero:
        kind, *fields = names[v]
        if kind in ('A', 'B'):
            layer, position, _ = fields
            (a_groups if kind == 'A' else b_groups).setdefault((layer, position), []).append(v)
    a_owner = {v: key for key, roots in a_groups.items() for v in roots}
    b_owner = {v: key for key, roots in b_groups.items() for v in roots}
    by_pair = Counter()
    leaf_arities = {v: [] for v in b_owner}
    for v in side_one:
        a = adj[v] & a_owner.keys()
        b = adj[v] & b_owner.keys()
        assert len(b) == 1
        (b_root,) = b
        if a:
            assert len(a) == 1 and len(adj[v]) == 2
            by_pair[a_owner[next(iter(a))], b_owner[b_root]] += 1
        else:
            assert all(len(adj[l]) == 1 for l in adj[v] - b)
            leaf_arities[b_root].append(len(adj[v]) - 1)
    for (a, b), num in by_pair.items():
        assert num == len(a_groups[a]) * len(b_groups[b])
    shapes = {tuple(sorted(tuple(sorted(leaf_arities[v])) for v in roots))
              for roots in b_groups.values()}
    assert len(shapes) == 1
    (profiles,) = shapes
    sizes_a = {len(roots) for roots in a_groups.values()}
    (a_count,) = sizes_a
    assert len(a_groups) == len(b_groups) == width * length
    # If B has any missing root, all neighboring A roots must be selected.
    full_b = any_b = ONE
    for profile, copies in Counter(profiles).items():
        b_selected = X
        b_missing = ONE
        for arity in profile:
            # Count the nonempty subsets of the leaves by size.
            accepted = Poly([0] + [comb(arity, i) for i in range(1, arity + 1)])
            b_selected *= accepted + 1
            b_missing *= accepted
        full_b *= b_selected ** copies
        any_b *= (b_selected + b_missing) ** copies
    full_a = X ** a_count
    any_a = (1 + X) ** a_count

    raw = {key: set() for key in a_groups}
    for a, b in by_pair:
        raw[a].add(b)
    normal = []
    for layer in range(length):
        pairs = []
        for position in range(width):
            now = after = 0
            for b_layer, b_position in raw[(layer, position)]:
                if b_layer == layer:
                    now |= 1 << b_position
                else:
                    assert b_layer == (layer + 1) % length
                    shift = twist if layer == length - 1 else 0
                    after |= 1 << ((b_position - shift) % width)
            pairs.append((now, after))
        normal.append(pairs)
    assert all(pairs == normal[0] for pairs in normal)
    masks = range(1 << width)
    counts = [[sum(not (source & s or target & t) for s, t in normal[0])
               for target in masks] for source in masks]
    # Count patterns by the number of A bundles with no restrictions and
    # the number of incomplete B bundles. Each field has enough bits for
    # all 2**area patterns. Integer addition therefore preserves each count.
    area = width * length
    bits = area + 1
    stride = area + 1
    shifts = [[bits * (stride * counts[s][t] + t.bit_count()) for t in masks]
              for s in masks]
    shift = -twist % width
    rotated = [((m << shift) | (m >> (width - shift))) & ((1 << width) - 1)
               for m in masks]
    packed = 0
    for start, end in zip(masks, rotated):
        states = [int(m == start) for m in masks]
        for _ in range(length):
            states = [sum(states[s] << shifts[s][t] for s in masks) for t in masks]
        packed += states[end]
    field_mask = (1 << bits) - 1
    a_weights = [full_a ** (area - k) * any_a ** k for k in range(area + 1)]
    b_weights = mask_weights(full_b, any_b, area)
    left = ZERO
    pattern_count = 0
    for free_a in range(area + 1):
        b_polynomial = ZERO
        for weight in b_weights:
            multiplicity = packed & field_mask
            if multiplicity:
                b_polynomial += multiplicity * weight
                pattern_count += multiplicity
            packed >>= bits
        left += a_weights[free_a] * b_polynomial
    assert packed == 0 and pattern_count == 1 << area
    return right * left


def brute_force(names, edges):
    neighborhood = [0] * len(names)
    for u, v in edges:
        neighborhood[u] |= 1 << v
        neighborhood[v] |= 1 << u
    result = [0] * (len(names) + 1)
    for mask in range(1 << len(names)):
        if all(n & mask for n in neighborhood):
            result[mask.bit_count()] += 1
    return Poly(result)


def check_small():
    for params in [(1, 2, 1, 1, (1,), 0, (0,), (0,)),
                   (2, 2, 1, 1, (1,), 1, (0,), (0,)),
                   (1, 2, 1, 1, (2,), 0, (0,), (0,)),
                   (1, 1, 1, 2, ((1,), (2,)), 0, (), (0,))]:
        names, edges = graph(*params)
        exact = brute_force(names, edges)
        assert exact == by_a_masks(*params)
        assert exact == by_edge_neighborhoods(names, edges, params[0], params[1], params[5])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--width', type=int, default=4)
    parser.add_argument('--length', type=int, default=7)
    parser.add_argument('--a-count', type=int, default=4)
    parser.add_argument('--b-count', type=int, default=13)
    parser.add_argument('--stars', type=int, nargs='+', default=[2] * 5)
    parser.add_argument('--minority-stars', type=int, nargs='+')
    parser.add_argument('--minority-count', type=int, default=1)
    parser.add_argument('--twist', type=int, default=0)
    parser.add_argument('--previous', type=int, nargs='+', default=[0, 1])
    parser.add_argument('--current', type=int, nargs='+', default=[0])
    args = parser.parse_args()
    stars = tuple(args.stars)
    if args.minority_stars:
        copies = args.minority_count
        assert 0 < copies < args.b_count
        stars = (tuple(args.minority_stars),) * copies + (stars,) * (args.b_count - copies)
    params = (args.width, args.length, args.a_count, args.b_count, stars,
              args.twist, tuple(args.previous), tuple(args.current))
    check_small()
    print('Brute-force checks passed.', flush=True)
    names, edges = graph(*params)
    adjacency, side = parse_graph(names, edges)
    first = by_a_masks(*params)
    print('First recurrence complete.', flush=True)
    second = by_edge_neighborhoods(names, edges, args.width, args.length, args.twist)
    assert first == second
    print('Both recurrences agree on every coefficient.', flush=True)
    coefficients = [int(c) for c in first.coeffs()]
    assert len(coefficients) == len(names) + 1 and coefficients[-1] == 1
    candidates = []
    for v in range(1, len(names)):
        if not (coefficients[v - 1] >= coefficients[v] <= coefficients[v + 1]):
            continue
        i = max(range(v), key=coefficients.__getitem__)
        k = max(range(v + 1, len(coefficients)), key=coefficients.__getitem__)
        if min(coefficients[i], coefficients[k]) > coefficients[v] > 0:
            candidates.append((i, v, k))
    assert candidates, 'No strict valley.'
    i, j, k = max(candidates, key=lambda triple: min(coefficients[triple[0]], coefficients[triple[2]]) / coefficients[triple[1]])
    with localcontext() as context:
        context.prec = 24
        ratios = [str(Decimal(coefficients[index]) / coefficients[j]) for index in (i, k)]
    encoded = ''.join(f'{value}\n' for value in coefficients).encode()
    stem = f'star_torus_{len(names)}'
    edge_text = ''.join(f'{u} {v}\n' for u, v in edges)
    (HERE / f'{stem}.edges').write_text(edge_text)
    certificate = {
        'parameters': vars(args),
        'vertices': len(names),
        'edges': len(edges),
        'edge_list_sha256': sha256(edge_text.encode()).hexdigest(),
        'simple': True,
        'connected': True,
        'bipartite': True,
        'bipartition_sizes': [sum(s == i for s in side.values()) for i in (0, 1)],
        'minimum_degree': min(map(len, adjacency)),
        'coefficient_vector_sha256': sha256(encoded).hexdigest(),
        'coefficient_vector_encoding': 'ASCII, one decimal integer and LF per degree from zero',
        'strict_valley_indices': [i, j, k],
        'strict_valley_coefficients': [str(coefficients[t]) for t in (i, j, k)],
        'peak_to_valley_ratios': ratios,
    }
    (HERE / f'{stem}.json').write_text(json.dumps(certificate, indent=2) + '\n')
    print(len(names), len(edges), (i, j, k), ratios)


if __name__ == '__main__':
    main()
