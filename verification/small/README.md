# Small graphs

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
