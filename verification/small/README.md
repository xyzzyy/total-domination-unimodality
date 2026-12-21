# Small graphs

This directory checks Theorem D: every graph on at most 14 vertices has a unimodal total domination polynomial.

## Orders through 12

The exhaustive check uses geng from nauty 2.9.3 for orders 2 through 11.
It covers every isomorphism class with minimum degree at least one,
including disconnected graphs.
[nauty download and documentation](https://pallini.di.uniroma1.it/)

Run these commands from this directory.

~~~sh
sh build.sh
sh run.sh
~~~

The checker uses the complement of a proposed total dominating set. A
complement is invalid if it contains every neighbor of at least one vertex.
For each rank, the checker counts complements that remain after it removes
all invalid complements. It executes this exact count for every graph with
at most 10 vertices.

At order 11, the checker first tries a degree bound. Let $c_r$ count valid
complements of size $r$. For a vertex of degree $d$, exactly
$\binom{n-d}{r-d}$ sets of size $r$ contain all its neighbors. This term is
zero when $d>r$. Thus
$c_r\ge\binom{n}{r}-\sum_v\binom{n-\deg(v)}{r-\deg(v)}$, while
$c_{r-1}\le\binom{n}{r-1}$. The checker uses these inequalities to
prove that $c_r\ge c_{r-1}$ for $1\le r<\lfloor n/2\rfloor$.
The family of valid complements is closed under taking subsets. Counting
inclusions between consecutive ranks gives
$(r+1)c_{r+1}\le (n-r)c_r$. Thus $c_{r+1}\le c_r$ for
$r\ge\lfloor n/2\rfloor$. The one comparison across the two ranges can
have either sign and cannot form a valley. If the degree bound cannot
settle a graph, the checker counts all coefficients directly.

If the checker finds a strict valley, it prints the graph in graph6 format
and exits with status 1.

At order 12, a mathematical reduction leaves only graphs with minimum
degree two and at most five vertices of degree greater than two. The
skeleton program covers these graphs and counts their coefficients
exactly. The reduction is proved in Section 6 of the paper and formalized in
`mathlib/SmallOrderReduction.lean` and `mathlib/SmallOrderUnimodality.lean`.

No graph of order at most 12 has a nonunimodal total domination
polynomial. See [the run log](exhaustive.log).

## Orders 13 and 14

[PROOF.md](PROOF.md) proves the exclusion at orders 13 and 14. It uses the
complement counts above, analytic bounds on the low-rank differences, and a
budget for drops at rank four. `verifier.c` performs the finite checks the
proof needs: shape multisets of paths and cycles on the vertices of degree
two, an exact search over the edges between junctions, and the cases with
one or two forced vertices. It counts independent sets of the pair graph in
packed 12-bit digits and checks ranks four and five again with bitsets.

Run the script from any directory. It needs a C17 compiler with
`unsigned __int128`, Python 3, and nauty's `geng`.

~~~sh
./run_13_14.sh
SANITIZE=1 ./run_13_14.sh
~~~

The script rewrites the logs below. Each mode exits with status 1 and prints
the case if a check fails.

| Log | Command | What it checks |
| --- | --- | --- |
| `order12_forced.log` | `verifier 12 audit` | Order 13 with one forced vertex: 8,152 shapes and 65,042 marked cases |
| `order13.log` | `verifier 13 audit` | Order 13 without forced vertices: the 86 rank-three shapes and the rank-four edge search (2,690 nodes) |
| `order13_all_edges.log` | `verifier 13 all-edges` | The same with the edge symmetry disabled |
| `order13_all_labels.log` | `verifier 13 all-labels` | The same with the junction-label symmetry disabled |
| `order14.log` | `verifier 14` | Order 14 shape survey and rank-three cycle cases |
| `order14_edges.log` | `verifier 14 edges14 audit` | Order 14 rank-four edge search (54,147 nodes, 2,133 completions) |
| `order14_all_edges.log` | `verifier 14 edges14 all-edges` | The same with the edge symmetry disabled |
| `order14_two_forced.log` | `verifier 12 two-forced audit` | Order 14 with two forced vertices: 1,253,877 double-marked cases |
| `order14_one_forced.log` | `verifier 13 marked13 audit` | Order 14 with one forced vertex: 278 marks from 1,258 shapes |
| `shape_counts.log` | `python3 shape_counts.py` | Independent count of the shape multisets |
| `brute.log` | `geng -q n \| verifier brute` | Direct coefficient counts for every graph of order at most 8 |
| `sanitizers.log` | `SANITIZE=1` | The main modes under AddressSanitizer and UndefinedBehaviorSanitizer |

The audit option compares the packed pair counts and selected bitset counts
with direct subset counts. The unforced checks take 0.05 seconds at order 13
and about 5 seconds at order 14 on an Apple M1 Max.

`mathlib/SmallOrderRankThree.lean` evaluates the 86 order-13 rank-three
shape checks in Lean's kernel. The rest of the order-13 and order-14
argument is not formalized in Lean.
