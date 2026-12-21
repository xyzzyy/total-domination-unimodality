"""Generate and verify the shared-gate counterexample family."""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import gzip
from hashlib import sha256
from itertools import cycle, product
import json
from pathlib import Path

from verification_common import (
    HERE, ONE, X, Y, ZERO, brute_force, graph_info, read_edges, read_json,
    rotated, row_orbits, turning_points, valleys,
)


def read_configuration(path):
    args = read_json(path)
    offsets = tuple(tuple(map(tuple, row)) for row in args["offsets"])
    if "groups" in args:
        groups = tuple(tuple(row) for row in args["groups"])
    else:
        masks = args["gate_masks"]
        if len(masks) % 2:
            raise ValueError("Gate masks must occur in pairs")
        groups = tuple((2, 2, u, v) for u, v in zip(masks[::2], masks[1::2]))
    width = args["width"]
    parameters = width, args["length"], args["a_roots_per_cell"], offsets, groups
    if "changed_row" in args:
        change = args["changed_row"]
        row = [(offsets, groups)] * width
        for cell in change["cells"]:
            dirs = tuple(tuple(map(tuple, d)) for d in cell.get("offsets", offsets))
            gates = tuple(map(tuple, cell.get("groups", groups)))
            row[cell["cell"]] = (dirs, gates)
        parameters += ((change["layer"], tuple(row)),)
    return parameters


def bit_count(mask):
    return bin(mask).count("1")


def bit_indices(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def build(width, length, p, offsets, groups, changed=None):
    names = []
    edges = []

    def vertex(role, *location):
        names.append((role, *location))
        return len(names) - 1

    def edge(u, v):
        edges.append(tuple(sorted((u, v))))

    hub = vertex("hub")
    edge(hub, vertex("leaf"))
    a_roots = {}
    for layer, cell in product(range(length), range(width)):
        a_roots[layer, cell] = tuple(vertex("A", layer, cell, i) for i in range(p))
        for a in a_roots[layer, cell]:
            edge(hub, a)

    for layer, cell in product(range(length), range(width)):
        cell_offsets, cell_groups = changed[1][cell] if changed and layer == changed[0] else (offsets, groups)
        b_roots = tuple(vertex("B", layer, cell, i) for i in range(len(cell_offsets)))
        for b, directions in zip(b_roots, cell_offsets):
            edge(hub, b)
            targets = {(i, d % width) for i, d in directions}
            for ago, delta in sorted(targets):
                for a in a_roots[(layer - ago) % length, (cell + delta) % width]:
                    bridge = vertex("bridge")
                    edge(a, bridge)
                    edge(b, bridge)
        for left_arity, right_arity, left_mask, right_mask in cell_groups:
            left = tuple(vertex("group", layer, cell) for _ in range(left_arity))
            right = tuple(vertex("group", layer, cell) for _ in range(right_arity))
            for u, v in product(left, right):
                edge(u, v)
            for change, mask in ((right, left_mask), (left, right_mask)):
                root_indices = bit_indices(mask)
                if not 1 <= len(root_indices) <= len(change):
                    raise ValueError("Attachment group does not fit its gate mask")
                for u, i in zip(change, cycle(root_indices)):
                    edge(u, b_roots[i])
    return names, sorted(edges)


def wrap_trace(matrix, width, length, changed=None):
    masks = range(1 << width)
    for start, _ in row_orbits(width):
        for shift in range(width):
            row = matrix[rotated(start, shift, width)]
            if any(row[rotated(j, shift, width)] != matrix[start][j] for j in masks):
                raise ValueError("The transfer matrix lacks rotational symmetry")

    total = ZERO
    for start, size in row_orbits(width):
        dp = [ONE if j == start else ZERO for j in masks]
        for _ in range(length - (changed is not None)):
            dp = [sum((dp[i]*matrix[i][j] for i in masks), ZERO) for j in masks]
        if changed is None:
            total += size*dp[start]
        else:
            orbit = {}
            for shift in range(width):
                orbit.setdefault(rotated(start, shift, width), shift)
            for row, shift in orbit.items():
                total += sum((dp[j]*changed[rotated(j, shift, width)][row] for j in masks), ZERO)
    return total


def trace_by_products(matrix, width, length, changed=None):
    """Compute the same trace by matrix powers on rotation orbits."""
    size = 1 << width
    remaining = set(range(size))
    representatives = []
    for row in range(size):
        if row not in remaining:
            continue
        orbit = {}
        for shift in range(width):
            orbit.setdefault(rotated(row, shift, width), shift)
        remaining.difference_update(orbit)
        representatives.append((row, orbit))
        for other, shift in orbit.items():
            if any(matrix[other][rotated(j, shift, width)] != matrix[row][j]
                   for j in range(size)):
                raise ValueError("The B matrix does not respect row rotation")

    if length == 1:
        only = matrix if changed is None else changed
        return sum((only[j][j] for j in range(size)), ZERO)

    @lru_cache(maxsize=None)
    def power(exponent):
        if exponent == 1:
            return matrix
        left = power(exponent // 2)
        right = power(exponent - exponent // 2)
        columns = list(zip(*right))
        result = [None] * size
        for row, orbit in representatives:
            values = [sum((u*v for u, v in zip(left[row], col)), ZERO)
                      for col in columns]
            for rotated_row, shift in orbit.items():
                target = [ZERO] * size
                for j, value in enumerate(values):
                    target[rotated(j, shift, width)] = value
                result[rotated_row] = target
        return result

    if changed is not None:
        original = power(length - 1)
        return sum((original[i][j]*changed[j][i] for i in range(size) for j in range(size)), ZERO)
    low = power(length // 2)
    high = power(length - length // 2)
    return sum((len(orbit)*sum((low[row][j]*high[j][row]
                               for j in range(size)), ZERO)
                for row, orbit in representatives), ZERO)


def bonus_polynomials(b_count, groups):
    """Sum covers by expanding each group's free-choice bonus."""
    states = {0: ONE}
    for m1, m2, g1, g2 in groups:
        for size, mask in ((m1, g1), (m2, g2)):
            nonempty = Y**size-1
            nxt = defaultdict(lambda: ZERO)
            for required, poly in states.items():
                nxt[required] += poly*nonempty
                nxt[required | mask] += poly
            states = nxt

    roots = [X**i*Y**(b_count-i) for i in range(b_count+1)]
    return [
        sum((weight*roots[bit_count(mask | forced)] for mask, weight in states.items()), ZERO)
        for forced in range(1 << b_count)
    ]


def count_by_a(width, length, p, offsets, groups, changed=None):
    """Use A status and sum selected B sets with a bonus expansion."""
    masks = range(1 << width)
    a_weights = [X**(p*(width-i))*(Y**p-X**p)**i for i in range(width+1)]
    weight_by_profile = {}
    base_row = ((offsets, groups),) * width

    @lru_cache(maxsize=None)
    def normalized(directions):
        return frozenset((ago, d % width) for ago,d in directions)

    @lru_cache(maxsize=None)
    def local(b_count, gate_groups):
        return bonus_polynomials(b_count, gate_groups)

    def a_matrix(row_spec):
        b_masks = []
        for j, (cell_offsets, cell_groups) in enumerate(row_spec):
            row = []
            for directions in cell_offsets:
                targets = normalized(directions)
                row.append((
                    sum(1 << ((j+d) % width) for ago, d in targets if ago),
                    sum(1 << ((j+d) % width) for ago, d in targets if not ago),
                ))
            b_masks.append((tuple(row), cell_groups))
        matrix = []
        for s in masks:
            row = []
            for t in masks:
                forced = [
                    ((len(b), g), sum(1 << i for i, (prior, now) in enumerate(b)
                                      if prior & s or now & t))
                    for b, g in b_masks
                ]
                key = frozenset(Counter(forced).items())
                if key not in weight_by_profile:
                    weight = ONE
                    for ((b_count, profile), f), count in key:
                        weight *= local(b_count, profile)[f]**count
                    weight_by_profile[key] = weight
                row.append(weight_by_profile[key]*a_weights[bit_count(t)])
            matrix.append(row)
        return matrix

    def row_bridge_count(row):
        return p*sum(len(normalized(direction)) for dirs, _ in row for direction in dirs)

    bridges = length*row_bridge_count(base_row)
    modified_matrix = None
    if changed:
        modified_row = changed[1]
        bridges += row_bridge_count(modified_row)-row_bridge_count(base_row)
        modified_matrix = a_matrix(modified_row)
    return X*Y**(bridges+1)*wrap_trace(a_matrix(base_row),width,length,modified_matrix)


def describe_edges(names, adjacency):
    by_role = defaultdict(set)
    for i, label in enumerate(names):
        by_role[label[0]].add(i)
    hub, = by_role["hub"]
    leaf, = by_role["leaf"]
    a_roots, b_roots = by_role["A"], by_role["B"]
    bridges = by_role["bridge"]
    isolated_groups = set(by_role["group"])

    if adjacency[leaf] != {hub} or adjacency[hub] != {leaf} | a_roots | b_roots:
        raise ValueError("Invalid forced hub")
    if not bridges:
        raise ValueError("No bridge requirement to dominate the hub")

    a_cells = defaultdict(set)
    b_cells = defaultdict(dict)
    coupling = defaultdict(Counter)
    for u in a_roots:
        a_cells[names[u][1:3]].add(u)
    for u in b_roots:
        b_cells[names[u][1:3]][u] = names[u][3]
    for u in bridges:
        a, = adjacency[u] & a_roots
        b, = adjacency[u] & b_roots
        if adjacency[u] != {a,b}:
            raise ValueError("Invalid bridge")
        coupling[b][a] += 1

    width = 1 + max(cell for _, cell in a_cells)
    length = 1 + max(layer for layer, _ in a_cells)
    p, = {len(roots) for roots in a_cells.values()}
    positions = set(product(range(length), range(width)))
    if set(a_cells) != positions or set(b_cells) != positions:
        raise ValueError("Missing cell")

    gate_groups = defaultdict(list)
    while isolated_groups:
        u = min(isolated_groups)
        other = adjacency[u] & isolated_groups
        if not other:
            raise ValueError("Missing attachment side")
        side = adjacency[min(other)] & isolated_groups
        if u not in side or side & other:
            raise ValueError("Missing opposite attachment side")
        cell = names[u][1:3]
        root_ids = b_cells[cell]
        for source, target in ((side, other), (other, side)):
            mask = 0
            for v in source:
                root, = adjacency[v] & b_roots
                if adjacency[v] != target | {root} or names[v][1:3] != cell:
                    raise ValueError("Invalid attachment or root link")
                mask |= 1 << root_ids[root]
            gate_groups[cell].append((len(target), mask))
        isolated_groups.difference_update(side | other)

    descriptions = []
    for layer in range(length):
        description = []
        for cell in range(width):
            r = b_cells[layer, cell]
            root_ids = sorted(r, key=r.get)
            if [r[b] for b in root_ids] != list(range(len(root_ids))):
                raise ValueError("Invalid local root labels")
            local_meta = []
            for b in root_ids:
                if not coupling[b] or set(coupling[b].values()) != {1}:
                    raise ValueError("Invalid B root coupling multiplicity")
                target_cells = defaultdict(set)
                for a in coupling[b]:
                    target_cells[names[a][1:3]].add(a)
                before = now = 0
                for target, vertices in target_cells.items():
                    if vertices != a_cells[target]:
                        raise ValueError("Bridge bundle is incomplete")
                    i, j = target
                    delta = (j-cell) % width
                    if i == layer:
                        now |= 1 << delta
                    elif i == (layer-1) % length:
                        before |= 1 << delta
                    else:
                        raise ValueError("Bridge leaves adjacent layers")
                local_meta.append((before, now))
            description.append((tuple(local_meta), tuple(sorted(gate_groups[layer, cell]))))
        descriptions.append(tuple(description))
    return width, length, p, len(bridges), descriptions


def count_by_b(names, adjacency):
    """Use B selections and the actual edges to count forced A bundles."""
    width, length, p, bridges, rows = describe_edges(names, adjacency)
    common, frequency = Counter(rows).most_common(1)[0]
    if length - frequency > 1:
        raise ValueError("The verifier supports at most one changed row")

    @lru_cache(maxsize=None)
    def b_choices(offset_masks, groups):
        b_count = len(offset_masks)
        local = defaultdict(lambda: ZERO)
        all_roots = (1 << b_count) - 1
        group_arity = sum(size for size, _ in groups)
        for chosen in range(1 << b_count):
            before = now = 0
            for b in bit_indices(all_roots ^ chosen):
                before |= offset_masks[b][0]
                now |= offset_masks[b][1]
            by_size = Counter(size for size, required in groups if chosen & required != required)
            poly = X**bit_count(chosen)*Y**(group_arity-sum(size*count for size, count in by_size.items()))
            for size, count in by_size.items():
                poly *= (Y**size-1)**count
            local[before, now] += poly
        return local

    def b_matrix(row):
        states = {(0, 0): ONE}
        for cell, description in enumerate(row):
            opts = [(rotated(before, cell, width), rotated(now, cell, width), weight)
                    for (before, now), weight in b_choices(*description).items()]
            merged = defaultdict(lambda: ZERO)
            for (before, now), value in states.items():
                for mask1, mask2, weight in opts:
                    merged[before | mask1, now | mask2] += value*weight
            states = merged

        masks = range(1 << width)
        a_weights = [X**(p*k)*Y**(p*(width-k)) for k in range(width+1)]
        matrix = [[ZERO for _ in masks] for _ in masks]
        for incoming in masks:
            for (before, now), value in states.items():
                matrix[incoming][now] += value*a_weights[bit_count(incoming | before)]
        return matrix

    exception = next((row for row in rows if row != common), None)
    changed = b_matrix(exception) if exception is not None else None
    matrix = b_matrix(common)
    return X*Y*Y**bridges*trace_by_products(matrix, width, length, changed)


def small_checks():
    cases = (
        (1, 2, 1, (((0, 0),), ((1, 0),)), ((2, 2, 3, 1),)),
        (2, 2, 1, (((1, 1),),), ((1, 1, 1, 1),)),
        (1, 2, 1, (((0, 0),), ((0, 0),)), ((1, 2, 3, 2),)),
        (1, 3, 1, (((0, 0), (1, 0)),), ((1, 1, 1, 1),),
         (0, (((((0, 0),),), ((1, 1, 1, 1),)),))),
    )
    results = []
    for parameters in cases:
        labels, edge_list = build(*parameters)
        adj, _ = graph_info(labels, edge_list)
        direct = brute_force(adj)
        if direct != count_by_a(*parameters) or direct != count_by_b(labels, adj):
            raise ValueError("Brute force and transfer results differ")
        results.append({"n": len(labels), "parameters": parameters})
    return results


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    params = read_configuration(args.candidate)
    names, expected = build(*params)
    n = len(names)
    graph_path = HERE / f"graph_{n}.edgelist"
    if args.generate:
        graph_path.write_text("".join(f"{u} {v}\n" for u, v in expected))
    edges = read_edges(graph_path)
    if expected != edges:
        raise ValueError("Edge list and candidate parameters differ")
    adj, structure = graph_info(names, edges)
    print("graph checked", structure, flush=True)
    tests = small_checks()
    print("brute force checked", tests, flush=True)

    a = count_by_a(*params)
    print("A transfer complete", flush=True)
    b = count_by_b(names, adj)
    print("B transfer complete", flush=True)
    if a != b or a.degree() != n or a[n] != 1:
        raise ValueError("Exact validation of both transfers failed")

    coefficients = [int(a[i]) for i in range(n + 1)]
    turns = turning_points(coefficients)
    witnesses = valleys(coefficients, turns)
    if not witnesses:
        raise ValueError("No strict valley")
    data = ("\n".join(map(str, coefficients)) + "\n").encode()
    coefficient_file = f"polynomial_{n}.txt.gz"
    (HERE / coefficient_file).write_bytes(gzip.compress(data, mtime=0))
    certificate = {
        "graph": structure,
        "edge_list_sha256": sha256(graph_path.read_bytes()).hexdigest(),
        "coefficient_file": coefficient_file,
        "uncompressed_coefficients_sha256": sha256(data).hexdigest(),
        "coefficient_file_format": "Gzip text with one decimal integer per line, starting at degree zero",
        "support": [next(i for i, v in enumerate(coefficients) if v), n],
        "turning_points": turns,
        "strict_valleys": witnesses,
        "brute_force_checks": tests,
        "exact_methods_agree_in_all_degrees": True,
    }
    (HERE / f"certificate_{n}.json").write_text(json.dumps(certificate, indent=2) + "\n")
    print("verified", turns, [w["ratio_decimal"] for w in witnesses], flush=True)


if __name__ == "__main__":
    main()
