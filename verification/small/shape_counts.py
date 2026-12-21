#!/usr/bin/env python3
"""Count the shape multisets independently of the C search."""
from math import comb
from pathlib import Path


def shape_count(order, junctions):
    degree_two = order - junctions
    counts = [1] + [0] * degree_two
    for length in range(1, degree_two + 1):
        distinct_ends = comb(junctions, 2)
        equal_ends = junctions if length >= 2 else 0
        cycles = int(length >= 3)
        for _ in range(distinct_ends + equal_ends + cycles):
            for weight in range(length, degree_two + 1):
                counts[weight] += counts[weight - length]
    return counts[-1]


def check_log(filename):
    for line in Path(filename).read_text().splitlines():
        if not line.startswith("q="):
            continue
        fields = dict(item.split("=") for item in line.split())
        q, j, count = (int(fields[key]) for key in ("q", "j", "shapes"))
        if count != shape_count(q, j):
            raise ValueError(f"{filename}: shape count differs for q={q}, j={j}")


def main():
    for order in (12, 13, 14):
        counts = [shape_count(order, j) for j in range(order + 1)]
        print(f"Order {order}: {counts}, total {sum(counts)}")
    for filename in ("order12_forced.log", "order13.log", "order14.log",
                     "order14_edges.log", "order14_two_forced.log",
                     "order14_one_forced.log"):
        check_log(filename)
        print(f"Shape counts agree with {filename}")


if __name__ == "__main__":
    main()
