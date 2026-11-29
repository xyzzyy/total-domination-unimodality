"""Verify a torus with multiple coupling patterns by two exact counts."""
from argparse import ArgumentParser
from collections import Counter
from decimal import Decimal, localcontext
from hashlib import sha256
from itertools import product
import json
from math import comb
from pathlib import Path

from certify_star_torus import ONE, X, ZERO, Poly, brute_force as count_subsets, parse_graph


def geometry(n, edges):
    return parse_graph(range(n), edges)


def brute_force(n, edges):
    return count_subsets(range(n), edges)

HERE = Path(__file__).resolve().parent


def parameters(candidate):
    width, length, p = (candidate[key] for key in ("width","length","roots_a"))
    patterns = [(tuple(map(tuple, entry['directions'])), tuple(entry['stars']), entry['roots'])
                for entry in candidate['types']]
    return width, length, p, patterns


def build(width,length,p,patterns):
    layers_a, layers_b = [],[]
    next_id = 0
    edges = []

    def vertex():
        nonlocal next_id
        index = next_id
        next_id += 1
        return index

    def add_edge(u,v):
        edges.append(tuple(sorted((u,v))))

    for layer in range(length):
        layers_a.append([[vertex() for _ in range(p)] for _ in range(width)])
        layers_b.append([
            [[vertex() for _ in range(count)] for _,_,count in patterns]
            for _ in range(width)
        ])

    for layer, pos in product(range(length),range(width)):
        for b_group,(directions,private,_) in zip(layers_b[layer][pos],patterns):
            for b in b_group:
                for ago,delta in directions:
                    for a in layers_a[(layer-ago)%length][(pos+delta)%width]:
                        bridge = vertex()
                        add_edge(a,bridge)
                        add_edge(b,bridge)
                for size in private:
                    guard = vertex()
                    add_edge(b,guard)
                    for _ in range(size):
                        add_edge(guard,vertex())
    return next_id,sorted(edges),layers_a,layers_b


def from_a(width, length, p, patterns):
    """Track A bundles with an absent root. Evaluate each B type separately."""
    masks = range(1 << width)
    p_a = [X ** (p*(width-k)) * ((1+X)**p-X**p)**k for k in range(width+1)]
    b_weights = []
    eligibility = []
    for directions, arities, count in patterns:
        b_selected = X * (1+X)**sum(arities)
        b_absent = ONE
        for size in arities:
            b_absent *= (1+X)**size - 1
        b_all = b_selected + b_absent
        b_weights.append([b_selected**((width-k)*count) * b_all**(k*count)
                          for k in range(width+1)])
        bits = [(sum(1<<((position+offset)%width) for ago,offset in directions if ago),
                 sum(1<<((position+offset)%width) for ago,offset in directions if not ago))
                 for position in range(width)]
        eligibility.append([[sum(not (s&before or t&now) for before,now in bits)
                             for t in masks] for s in masks])
    groups = []
    for t in masks:
        grouped = {}
        for s in masks:
            grouped.setdefault(tuple(matrix[s][t] for matrix in eligibility), []).append(s)
        groups.append(grouped)
    weights = {}
    for key in {key for group in groups for key in group}:
        weight = ONE
        for b, free in zip(b_weights, key):
            weight *= b[free]
        weights[key] = weight
    h = ZERO
    remaining = set(masks)
    for start in masks:
        if start not in remaining:
            continue
        orbit = {((start<<r)|(start>>(width-r)))&((1<<width)-1) for r in range(width)}
        remaining.difference_update(orbit)
        states = [ONE if s==start else ZERO for s in masks]
        for _ in range(length):
            states = [p_a[t.bit_count()] * sum((weights[key] *
                     sum((states[s] for s in source), ZERO)
                     for key, source in groups[t].items()), ZERO) for t in masks]
        h += len(orbit) * states[start]
    forced = length * width * sum(len(arities)*count for _,arities,count in patterns)
    bridges = sum(len(directions)*count for directions,_,count in patterns)
    return h * X**forced * ((1+X)**bridges-1)**(length*width*p)


def from_b(n,edges,a_layers,b_layers):
    """Use the edge list and count B omissions by the A blocks they force."""
    adjacency, side = geometry(n,edges)
    length, width, p = len(a_layers),len(a_layers[0]),len(a_layers[0][0])
    a_owner = {a:(i,j) for i, row in enumerate(a_layers) for j, group in enumerate(row) for a in group}
    b_owner = {b:(i,j) for i, row in enumerate(b_layers) for j, groups in enumerate(row)
               for group in groups for b in group}
    forced = {next(iter(adjacency[u])) for u in range(n) if side[u]==0 and len(adjacency[u])==1}
    eligible = {u for u in range(n) if side[u]==1} - forced
    dual = X**len(forced)
    for a in a_owner:
        neighbors = adjacency[a]
        if not neighbors <= eligible:
            raise ValueError("Bridge neighborhoods must be disjoint")
        dual *= Poly([0] + [comb(len(neighbors),k) for k in range(1,len(neighbors)+1)])
        eligible.difference_update(neighbors)
    if eligible or any(not (adjacency[b]&forced) for b in b_owner):
        raise ValueError("Some vertices on the variable side are uncovered")
    row_types = [Counter() for _ in range(length)]
    for b,(layer,_) in b_owner.items():
        guards = adjacency[b]&forced
        arities = tuple(sorted(len(adjacency[c])-1 for c in guards))
        hit = Counter()
        for bridge in adjacency[b]-guards:
            if len(adjacency[bridge])!=2:
                raise ValueError("Invalid bridge")
            neighbor, = adjacency[bridge]-{b}
            hit[a_owner[neighbor]] += 1
        previous,current = 0,0
        for (i,j),num in hit.items():
            if num!=p:
                raise ValueError("Incomplete bridge bundle")
            if i==layer:
                current |= 1<<j
            elif i==(layer-1)%length:
                previous |= 1<<j
            else:
                raise ValueError("Bridge outside adjacent layers")
        row_types[layer][previous,current,arities] += 1
    if any(row!=row_types[0] for row in row_types):
        raise ValueError("Rows have different coupling types")

    # Attach the roots of a layer one type at a time. Roots with identical
    # incidence either all occur or jointly force the same A vertices.
    states = {(0,0):ONE}
    for (before,now,arities),count in sorted(row_types[0].items()):
        chosen,omitted = X,ONE
        for arity in arities:
            accepted = Poly([0]+[comb(arity,i) for i in range(1,arity+1)])
            chosen *= 1+accepted
            omitted *= accepted
        full = chosen**count
        some_omitted = (chosen+omitted)**count-full
        updated = {}
        for (s,t),total in states.items():
            unchanged = (s,t)
            marked = (s|before,t|now)
            updated[unchanged] = updated.get(unchanged,ZERO) + total*full
            updated[marked] = updated.get(marked,ZERO) + total*some_omitted
        states = updated

    # A block is forced if either adjacent B row forces it. A transfer step
    # counts the preceding A row from the union of those two masks.
    masks = range(1<<width)
    a_weights = [X**(p*k)*(1+X)**(p*(width-k)) for k in range(width+1)]
    matrix = [[ZERO for _ in masks] for _ in masks]
    for incoming in masks:
        for (before,now),value in states.items():
            matrix[incoming][now] += value*a_weights[(incoming|before).bit_count()]

    def rotate(mask, shift):
        return ((mask << shift) | (mask >> (width-shift))) & ((1 << width)-1)

    remaining = set(masks)
    orbits = []
    for start in masks:
        if start not in remaining:
            continue
        shifts = {}
        for shift in range(width):
            shifts.setdefault(rotate(start, shift), shift)
        remaining.difference_update(shifts)
        orbits.append((start, shifts))
        for row, shift in shifts.items():
            assert all(matrix[row][rotate(t, shift)] == matrix[start][t] for t in masks)

    def multiply(left, right):
        cols = list(zip(*right))
        result = [None] * len(masks)
        for start, shifts in orbits:
            row = [sum((a*b for a,b in zip(left[start], col) if a and b), ZERO) for col in cols]
            for source, shift in shifts.items():
                result[source] = [row[rotate(t, (-shift) % width)] for t in masks]
        return result

    def power(exponent):
        if exponent == 1:
            return matrix
        half = power(exponent//2)
        square = multiply(half, half)
        return multiply(square, matrix) if exponent%2 else square

    left = power(length//2)
    right = left if length%2==0 else multiply(left, matrix)
    trace = sum((len(shifts)*sum((left[s][t]*right[t][s] for t in masks), ZERO)
                 for s, shifts in orbits), ZERO)
    return dual*trace


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("candidate",type=Path)
    parser.add_argument("--out",type=Path,default=HERE)
    args = parser.parse_args()
    specs = [
        (1,3,1,[(((1,0),(0,0)),(1,),1)]),
        (1,2,1,[(((1,0),(0,0)),(1,),1),(((0,0),),(2,),1)]),
    ]
    for spec in specs:
        n,edges,a,b = build(*spec)
        wanted = brute_force(n,edges)
        if wanted != from_a(*spec) or wanted != from_b(n,edges,a,b):
            raise ValueError("Brute-force check failed")
    print("Small graph checks passed", flush=True)
    candidate = json.loads(args.candidate.read_text())
    config = parameters(candidate)
    n,edges,a,b = build(*config)
    if n != candidate["n"]:
        raise ValueError("Unexpected order")
    first = from_a(*config)
    print("A-mask calculation complete",flush=True)
    second = from_b(n,edges,a,b)
    print("B-mask calculation complete",flush=True)
    if first != second:
        raise ValueError("Independent coefficient counts differ")
    coeff = [int(c) for c in first.coeffs()]
    adj,side = geometry(n,edges)
    strict_peaks = [i for i in range(1,n) if coeff[i-1]<coeff[i]>coeff[i+1]]
    if len(strict_peaks) != 2:
        raise ValueError(f"Expected two strict peaks, found {strict_peaks}")
    i,k = strict_peaks
    j = min(range(i+1,k),key=coeff.__getitem__)
    if not coeff[i]>coeff[j]<coeff[k]:
        raise ValueError("The recorded valley is not strict")
    first_nonzero = next(i for i,c in enumerate(coeff) if c)
    with localcontext() as ctx:
        ctx.prec = 24
        ratios = [str(Decimal(coeff[t])/coeff[j]) for t in (i,k)]
        plot_start = max(0, i-8)
        plot_values = [str(Decimal(value)/coeff[j]) for value in coeff[plot_start:k+9]]
    encoded_edges = f"# {n} vertices, {len(edges)} edges. Vertex labels start at zero.\n" + "".join(
        f"{u} {v}\n" for u,v in edges
    )
    cert = {
        **candidate, "order":n, "edge_count":len(edges), "simple":True,
        "connected":True, "bipartite":True,
        "side_sizes":[sum(s==i for s in side.values()) for i in (0,1)],
        "minimum_degree":min(map(len,adj)), "maximum_degree":max(map(len,adj)),
        "support":[first_nonzero,n], "strict_peaks":strict_peaks,
        "peak_valley_peak":[i,j,k], "peak_to_valley_ratios":ratios,
        "normalized_plot":{"first_index":plot_start,"coefficients":plot_values},
        "exact_coefficients":[str(coeff[t]) for t in (i,j,k)],
        "coefficients_sha256":sha256(("\n".join(map(str,coeff))+"\n").encode()).hexdigest(),
        "edge_list_sha256":sha256(encoded_edges.encode()).hexdigest(),
        "small_graph_checks":len(specs),
    }
    args.out.mkdir(parents=True,exist_ok=True)
    (args.out/f"graph_{n}.edgelist").write_text(encoded_edges)
    (args.out/f"cert_{n}.json").write_text(json.dumps(cert,indent=2)+"\n")
    print(n,len(edges),(i,j,k),*ratios,cert["coefficients_sha256"])


if __name__=="__main__":
    main()
