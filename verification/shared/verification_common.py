"""Common graph, polynomial, and certificate operations."""

from collections import deque
from decimal import Decimal, localcontext
from fractions import Fraction
import json
from pathlib import Path

from flint import fmpz_poly

HERE = Path(__file__).resolve().parent
X = fmpz_poly([0, 1])
Y = 1 + X
ONE = fmpz_poly([1])
ZERO = fmpz_poly()


def read_json(path):
    return json.loads(path.read_text())


def read_edges(path):
    return [tuple(map(int, s.split())) for s in path.read_text().splitlines()]


def graph_info(names, edges):
    n = len(names)
    adjacency = [set() for _ in names]
    for u, v in edges:
        if not 0 <= u < v < n or v in adjacency[u]:
            raise ValueError(f"Invalid edge: {(u, v)}")
        adjacency[u].add(v)
        adjacency[v].add(u)

    colour = {0: 0}
    pending = deque([0])
    bipartite = True
    while pending:
        u = pending.popleft()
        for v in adjacency[u]:
            if v not in colour:
                colour[v] = 1 - colour[u]
                pending.append(v)
            elif colour[v] == colour[u]:
                bipartite = False
    if len(colour) != n:
        raise ValueError("Disconnected graph")
    return adjacency, {
        "vertices": n,
        "edges": len(edges),
        "connected": True,
        "simple": True,
        "bipartite": bipartite,
        "minimum_degree": min(map(len, adjacency)),
        "maximum_degree": max(map(len, adjacency)),
    }


def rotated(mask, shift, width):
    return ((mask << shift) | (mask >> (width - shift))) & ((1 << width) - 1)


def row_orbits(width):
    unseen = set(range(1 << width))
    while unseen:
        start = min(unseen)
        orbit = {rotated(start, shift, width) for shift in range(width)}
        unseen.difference_update(orbit)
        yield start, len(orbit)


def brute_force(adjacency):
    masks = [sum(1 << u for u in fact) for fact in adjacency]
    counts = [0 for _ in range(len(adjacency) + 1)]
    for subset in range(1 << len(adjacency)):
        if all(mask & subset for mask in masks):
            counts[bin(subset).count("1")] += 1
    return fmpz_poly(counts)


def turning_points(coefficients):
    differences = [(i, (b > a) - (a > b)) for i, (a, b) in
                   enumerate(zip(coefficients, coefficients[1:]), 1) if a != b]
    turns = [{"first": i, "last": j - 1, "type": "peak" if sign > 0 else "valley"}
             for (i, sign), (j, later_sign) in zip(differences, differences[1:])
             if sign != later_sign]
    return turns


def valleys(coefficients, turns):
    results = []
    for left, middle, right in zip(turns, turns[1:], turns[2:]):
        if (left["type"], middle["type"], right["type"]) != ("peak", "valley", "peak"):
            continue
        degrees = [t["first"] for t in (left, middle, right)]
        a, b, c = (coefficients[k] for k in degrees)
        if not 0 < b < min(a, c):
            raise ValueError("Turning points do not give a strict valley")
        fractions = [Fraction(a, b), Fraction(c, b)]
        with localcontext() as context:
            context.prec = 42
            decimal = [str(Decimal(f.numerator) / Decimal(f.denominator)) for f in fractions]
        results.append({
            "degrees": degrees,
            "coefficients": list(map(str, (a, b, c))),
            "peak_to_valley_ratios": [[str(f.numerator), str(f.denominator)] for f in fractions],
            "ratio_decimal": decimal,
        })
    return results
