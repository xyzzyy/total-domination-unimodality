# Exclusion through order 14

Let $F$ be the vertices forced by leaves, and let $U=V(G)\setminus F$, with $q=|U|$. Let $B$ be the distinct open neighborhoods disjoint from $F$. Write $c_r(B)$ for the number of $r$-subsets of $U$ that contain no member of $B$.

If $G$ has an isolated vertex, its total domination polynomial is zero. Otherwise, $B$ contains at most $q$ sets, each of size at least two. Each forced vertex accounts for a distinct singleton neighborhood outside $B$. The coefficient of $x^{|V(G)|-r}$ is $c_r(B)$ for $0\le r\le q$. The other coefficients below those ranks are zero. Reversing the sequence preserves unimodality.

Let $D$ be the distinct forbidden pairs, and let $p=|D|$. In an unforced graph, write $d$ for the number of vertices of degree two and $j=q-d$. Then $p\le d$ and $B\setminus D$ has at most $j$ members. Different vertices of degree two can give the same pair.

## Rank bounds

The valid sets are closed under subsets. Counting inclusions between ranks gives $(r+1)c_{r+1}\le(q-r)c_r$. Thus the counts are nonincreasing from rank $\lfloor q/2\rfloor$. Also, the Kruskal–Katona bound gives $c_{r+1}\le c_r$ if $c_r\le\binom{2r+1}{r}$. These ceilings increase with $r$. Once a count reaches its ceiling or goes below it, all later comparisons are nonincreasing.

Put $\Delta_r=c_{r+1}-c_r$, and take a binomial coefficient with a negative lower index as zero. Adding one forbidden $s$-set lowers $\Delta_r$ by at most
$$
 w_s(q,r)=\binom{q-s}{r+1-s}-\binom{q-s}{r-s}.
$$
This bound holds at every rank in the table below. To see this, count the supersets of the new forbidden set that were already invalid. They form an upward-closed family on the other $q-s$ vertices. Their count at rank $r+1-s$ is at least their count at rank $r-s$, by double counting between the two ranks. Subtract these counts from the unrestricted counts to get the new losses.

| $q$ | $r$ | Empty-family $\Delta_r$ | Weights for $s=2,3,\ldots,r+1$ |
| ---: | ---: | ---: | --- |
| 13 | 1 | 65 | 1 |
| 13 | 2 | 208 | 10, 1 |
| 13 | 3 | 429 | 44, 9, 1 |
| 13 | 4 | 572 | 110, 35, 8, 1 |
| 13 | 5 | 429 | 165, 75, 27, 7, 1 |
| 14 | 1 | 77 | 1 |
| 14 | 2 | 273 | 11, 1 |
| 14 | 3 | 637 | 54, 10, 1 |
| 14 | 4 | 1001 | 154, 44, 9, 1 |
| 14 | 5 | 1001 | 275, 110, 35, 8, 1 |
| 14 | 6 | 429 | 297, 165, 75, 27, 7, 1 |

For $q=13$, ranks zero through two increase. The direct loss bound requires $p\ge9$ for a drop at $r=3$ and $p\ge2$ for a drop at $r=4$. There can be no later increase after a drop at $r=5$. For example, the cycle $C_{13}$ has $c_4=182$, $c_5=91$, and $c_6=13$, so both $r=4$ and $r=5$ can drop. A drop at $r=5$ also occurs without pairs. The disjoint union of two copies of $K_4$ and one $K_5$ has $c_5=940$ and $c_6=840$.

## Order 13, from rank three to rank four

Insert the distinct pairs first. Suppose $k$ pairs precede a new pair $A$. If all earlier pairs are disjoint from $A$, the correction to the loss $w_2(q,3)$ is exactly $k$. Each earlier pair excludes a distinct two-set of extensions, and none excludes a one-set.

If an earlier pair meets $A$, choose its vertex $x$ outside $A$. Extensions that contain $x$ give $q-3$ already invalid two-sets and one already invalid singleton. Among the extensions that omit $x$, upward closure gives at least as many invalid two-sets as invalid singletons. The correction in this case is at least $q-4$.

The following lower bound uses the maximum loss $q-4$ for each remaining forbidden set of size at least three.
$$
 \Delta_3\ge
 \binom q4-\binom q3-w_2(q,3)p
 +\sum_{k=0}^{p-1}\min(k,q-4)-(q-4)(q-p).
$$
At $q=13$, this bound is at least $7$ for $p\le10$. At $p=11$, the bound is $-19$. An order of insertion with more intersections supplies at least $20$ additional units in that case.

If a component of the pair graph has at least four edges, insert four edges of a connected subgraph first. Grow the subgraph one edge at a time. The new edges at $k=1,2,3$ improve the bound by $8+7+6=21$. Otherwise, the pair graph has a component with three edges and another component with at least two. Indeed, 11 edges in components with at most two edges need at least 17 vertices. A single three-edge component and eight disjoint edges also need more than 13 vertices. Insert the three connected edges and then two connected edges of the other component. The corrections improve the bound by $8+7+5=20$.

It remains to check $p\ge12$, which implies $j\le1$. Check the 10 shapes at $j=0$ and the 76 shapes at $j=1$. They all satisfy $c_4(D)-c_3(D)\ge9j$. Each larger forbidden set lowers this difference by at most nine. Therefore $c_4(B)\ge c_3(B)$ in every unforced order-13 graph.

## Order 13, from rank four to rank five

A drop here can be followed by a rise only if $c_4\ge464$. If $c_4\le463$, then a strict drop gives $c_5\le462=\binom{11}{5}$. The Kruskal–Katona bound applies at all later ranks.

Consider the addition of a larger forbidden set $A$ after the pairs and any earlier larger sets. Let $R_i$ be the number of valid $i$-sets removed by $A$. The loss in $\Delta_4$ is $R_5-R_4$.

- If $|A|=3$, write $m=R_4\le10$. Each newly removed five-set has two valid extensions of $A$ by one vertex. Thus $R_5-R_4\le\binom m2-m\le3m+5$.
- If $|A|=4$ and $R_4=1$, at most nine five-sets are removed. If $R_4=0$, no five-set is removed.
- If $|A|\ge5$, the loss is at most one.

In all cases $R_5-R_4\le3R_4+5$. At any stage with current counts $a=c_4$ and $b=c_5$, a completion with $c_4\ge464$ and $c_5<c_4$ requires
$$
 b-a < 3(a-464)+5h
$$
where $h$ is the number of rows left. This follows by summing the losses and using $\sum R_4\le a-464$.

**At least four pairs.** Let $s(D)=c_5(D)-4c_4(D)$. Inserting a pair removes $R_4,R_5$ valid sets that contain it. Each removed five-set has three four-subsets that contain the pair and each removed four-set has at most nine five-supersets. Thus $3R_5\le9R_4$, so $s(D)$ is nondecreasing as pairs are inserted.

For four distinct pairs, inclusion–exclusion starts at $s(\varnothing)=1287-4\cdot715=-1573$. The contribution for a single pair is $55$. For a union of size $u=3,4,5$, the value
$$
 4\binom{13-u}{4-u}-\binom{13-u}{5-u}
$$
is $-5,-5,-1$, respectively. For $u\ge6$, it is zero. Each two-pair union has size three or four and contributes $+5$ after the change of sign. A three-pair union contributes at least $-5$, and the four-pair union contributes a nonnegative term. Therefore $s(D)\ge-1573+220+30-20=-1343$ for any $p\ge4$. Since $j\le9$, this is greater than or equal to $-1392+5j$. The required inequality for a completion with $c_4\ge464$ and $c_5<c_4$ fails already at the pair stage.

**At most two pairs.** For zero or one pair, the direct loss bound suffices. For two intersecting pairs, inclusion–exclusion gives $c_5(D)-c_4(D)=572-220+35=387\ge35j$. For two disjoint pairs, the gap is $360$. A larger forbidden row lowers the gap by at most $33$. If a triple avoids the four endpoints, two of the 45 possible two-vertex extensions contain a forbidden pair. When all ten one-vertex extensions are present, the loss is at most $43-10=33$. When there are at most nine one-vertex extensions, the loss is at most $\binom92-9=27$. If a triple meets the endpoints, it either contains a pair or loses at least one permissible one-vertex extension. Thus the cap is $27$ for any row that meets the endpoints, including a row of size at least four.

If $d\ge3$, then $33j\le330$, and the gap stays nonnegative. If $d=2$, some junction's neighborhood meets the four endpoints. Otherwise each endpoint would have all its neighbors among the two vertices of degree two. Each endpoint would then have degree at most two, and four such endpoints cannot fit among those two vertices. The total loss is at most $10\cdot33+27=357<360$.

**Exactly three pairs.** Every larger row has loss at most 32. A triple disjoint from all pair endpoints has 42 possible two-vertex extensions, so it can lose at most $42-10=32$ if all ten one-vertex extensions are present. If at most nine one-vertex extensions are present, the cap is 27. The same cap applies if the triple meets any endpoint. Rows of size four and above have smaller caps.

Inclusion–exclusion gives a pair gap of $572-330+3\cdot8=266$ when the pairs are disjoint. If exactly two pairs intersect and the third is disjoint from both, the gap is $572-330+35+8+8-1=292$. If there are at least two intersections, the sum of the two-pair corrections is at least $35+35+8$. The three-pair correction is at most eight unless the pairs form a triangle. In the triangle case the gap is $572-330+3\cdot35-35=312$. Hence the gap is at least 266 in all cases, and $32j\le256$ for $j\le8$.

The only cases that remain for a possible drop followed by an increase have $p=3$ and $j=9$ or 10. There are four or three vertices of degree two, respectively. At $j=9$, the pair gap also excludes any intersection of pairs, since $32\cdot9=288<292$.

## Shape and junction edge enumeration

The subgraph induced by the vertices of degree two splits into paths and cycles. A path has two labeled junction endpoints and at least one internal vertex. If the endpoints are equal, it has at least two internal vertices. A cycle has at least three vertices. Even a singleton path has two distinct endpoints. Order a path's endpoint labels and its internal vertices to fix a representation. Each shape multiset then specifies all edges except the edges between distinct junctions. This representation covers disconnected graphs.

For each shape, the open neighborhoods of the degree-two vertices give the pair graph on $U$. Its independent sets are the subsets that avoid $D$. The C count uses
$$
 I(H,x)=I(H-v,x)+xI(H-N_H[v],x).
$$
It also factors off isolated vertices and isolated edges. It stores the coefficients through rank seven in base 4096. Every coefficient is at most $\binom{14}{7}=3432$, so the relevant digits cannot carry into each other. The search also counts ranks four and five with bitsets. Each row clears the bits for its supersets.

The search first applies the $3(a-464)+5h$ bound. It then uses a cap for every junction row that still has optional neighbors. For a triple $A$ that avoids $D$, form a graph on the permissible one-vertex extensions of $A$. Join two such vertices if their two-vertex extension still avoids $D$. With earlier larger rows present, the loss from $A$ is at most $e(S)-|S|$ for some subset $S$ of these vertices. In each connected component $K$, a nonempty subset can grow to fill $K$ one vertex at a time, adding at least one edge per vertex. Thus $e(S)-|S|\le\sum_K\max(0,e(K)-|K|)$. For a four-set, the cap is the number of permissible one-vertex extensions minus one, or zero if this is negative. For a five-set it is one. A row containing a pair has cap zero. The caps apply in any row insertion order.

Assign junctions in label order. At junction $v$ an edge to any later junction has two options. Earlier choices have fixed the other incident edges. Require the completed row to have degree at least three. Skip a branch if $c_4\le463$, if the remaining rank-four budget cannot cause a drop, or if the sum of the remaining row caps cannot cause a drop. Each cap takes the maximum over all possible rows that agree with the fixed edges. All comparisons require a strict drop.

Two symmetries reduce the search. For the shape enumeration, sort the junction labels by the sum of squared lengths of their incident paths, counting both incidences for a returning path. Every shape has such a labeling. For the edge search, two later junctions with identical partially fixed rows can be exchanged. They have the same neighbors among the internal vertices and earlier junctions, so the exchange preserves every fixed edge and every forbidden pair. It suffices to select an initial segment from each such equality class as neighbors of the current junction. The verifier also has options to disable either symmetry.

The completed search found no completion with $c_4\ge464$ and $c_5<c_4$ in the cases that required edge enumeration. Together with the analytic cases, any drop from four to five forces $c_5\le462$. If there is no drop from four to five, a drop from five to six cannot be followed by an increase. This proves the unforced order-13 case.

## Forced vertices at order 13

The order-12 proof for $|U|\le11$ applies directly, including when $|F|\ge2$. Suppose $F=\{f\}$, so $q=12$. Use the order-12 lemmas for a rank-four drop at $q=12$. They cover $p\le8$ without enumeration. They also cover larger $p$ if $c_3(D)\le127$ or $c_4(D)-c_3(D)\ge8|B\setminus D|$. See [SmallOrderReduction.lean](../../mathlib/SmallOrderReduction.lean).

In $G-f$, let $W$ be the vertices of degree two in $G$ whose open neighborhoods avoid $f$. Each vertex in $W$ still has degree two in $G-f$. Use their path and cycle shapes on $U$, with all other vertices of $U$ as the $j=12-|W|$ junctions. These junctions can have degree less than three.

If $f$ has degree at least three, the shapes give all forbidden pairs. Then $p\ge9$ implies $j\le3$. There are at most $j$ larger forbidden sets. In fact, the neighbors of $f$ are omitted as row sources, and $f$ adds at most one larger forbidden set.

If $f$ has degree two, its two neighbors are junctions and give one extra forbidden pair. Both neighbors' rows are omitted. There are at most $j-2$ larger forbidden sets. If the extra pair duplicates a pair from $W$, the ordinary shape check suffices since $j\le3$ when $p\ge9$. Otherwise $p\ge9$ implies $|W|\ge8$ and $j\le4$. Mark a pair of distinct junctions and add it to the shape's pair graph. A forced $f$ of degree one would belong to an isolated edge and would force a second vertex, so that case already has $q\le11$.

The verifier checks the order-12 inequality on all 8,152 ordinary shapes and all 65,042 applicable marked cases. The marked check includes some extra shapes where the designated pair cannot be the actual neighborhood of $f$. All cases pass. The order-12 proof for orders through 12 completes the exclusion for all graphs of order at most 13.

## Order 14 without forced vertices

The prefix through $r=2$ increases and the nonincreasing tail starts at rank 7. The overlap bound for $r=3$ above gives a nonnegative difference for $p\le13$. At $p=13$, the sum of corrections is 75 and the bound is exactly zero. The remaining case $p=14$ has $j=0$. All 13 cycle multisets pass.

A drop $c_5<c_4$ can still occur before a later increase. The simple incremental bound requires $p\ge4$, so $j\le10$. The rank-four shape test requires both $c_4(D)>463$ and $c_5(D)-c_4(D)<44j$ for a drop that could be followed by a rise. The C survey counts the cases that pass these necessary conditions.

For the edge search at $q=14$, use the same rank-four budget proof as at $q=13$, with multiplier four. For a triple, $m\le11$ and $\binom m2-m\le4m$. For a four-set, the loss is at most nine if $R_4=1$. Thus the loss from any larger row is at most $4R_4+5$. The search uses the same row caps and exact bitsets. It checks all junction completions that can have $c_4\ge464$ and $c_5<c_4$.

The search reaches 2,133 such completions. In 400 of them, $c_5\le462$, so Kruskal–Katona gives the nonincreasing tail. For the other 1,733, the verifier directly counts subsets and checks $c_6\le c_5$ and $c_7\le c_6$. All pass.

There is also a new possible valley $c_5>c_6<c_7$, even when the first drop is $c_5\to c_6$. It requires $c_5\ge1718$, because $c_6\le1716=\binom{13}{6}$ would prevent the rise. Two distinct pairs exclude at least $2\cdot220-55=385$ five-sets, so $p\ge2$ gives $c_5\le1617$. For $p=1$, first remove all forbidden sets that contain a smaller forbidden set. A rank-five drop requires at least four remaining triples by the incremental bound $275+110t+35(13-t)>1001$. Each triple excludes at least 45 five-sets outside the pair's excluded sets, and two triples overlap in at most ten five-sets. Thus the pair and any two such triples exclude at least $220+90-10=300$ five-sets, giving $c_5\le1702$.

The rank-six valley therefore requires $p=0$, so the minimum degree is at least three. If $t$ is the number of distinct forbidden triples, the loss bound $110t+35(14-t)>1001$ requires $t\ge7$. This is the case left by the pair-shape test. It has 14 junctions and no pair constraints.

The rank-five budget excludes this last case. Since a valley requires $c_5\ge1718$, adding all forbidden sets removes at most $2002-1718=284$ five-sets. For each new triple $A$, count the newly removed valid sets of ranks five and six that contain $A$. Each six-set has three five-subsets that still contain $A$. Each five-set has at most nine such six-supersets. Thus $3R_6\le9R_5$ and the rank-five loss from a triple is at most $2R_5$. All triples together cause a loss of at most $568$. The at most seven other forbidden sets have loss at most $35$ each. Thus the total loss is at most $813<1001$, so the required drop cannot occur. A drop at $r=6$ has no later increase. This completes the unforced case.

## Forced vertices at order 14

If $|F|\ge3$, the order-12 argument for $q\le11$ applies. If $G$ has an isolated edge component, remove it. Its total domination polynomial is $x^2$, so the component shifts the coefficients of a graph of order at most 12. In the rest of the proof, every forced vertex has degree at least two. A forced vertex of degree one would lie in an isolated edge component.

### Two forced vertices

Here $q=12$. Use the same order-12 inequalities at $q=12$ and the same shapes for the active vertices of degree two in $U$. Let $A$ be the set of neighbors in $U$ of either forced vertex. Every vertex in $A$ has its neighborhood discarded. The two forced vertices have distinct leaf witnesses in $A$, so $|A|\ge2$. All vertices in $A$ are junctions.

If the forced vertices are adjacent, their rows are discarded. The shape provides all forbidden pairs and there are at most $j$ larger rows. The ordinary shape check applies.

If the forced vertices are nonadjacent, each can provide a pair or a larger row. Write $k$ for the number that provide a pair. There are at most $j-|A|+2-k$ larger rows. For $k=0$, this is at most $j$. For $k=1$, the pair consists of one forced vertex's own leaf and another neighbor distinct from the other forced vertex's leaf. This gives $|A|\ge3$ and a bound of $j-2$. For $k=2$, the pair marks are distinct since each contains its own leaf and excludes the other leaf. Their union is $A$, and the bound is $j-|A|$.

When at most one mark adds a new pair, the order-13 forced checks at $q=12$ cover the shape and that mark. If both marks add new pairs and $p\ge9$, there are at least seven active vertices of degree two, so $j\le5$. Enumerate two distinct new junction pairs and apply the same inequality with $j-|A|$ larger rows. All 1,253,877 double-marked cases pass.

### One forced vertex

Here $q=13$. Let $F=\{f\}$. The $\deg(f)$ neighbors of $f$ have their rows discarded. Thus $B$ has at most $14-\deg(f)\le12$ members. The analytic rank-three bound for $q=13$ covers $p\le11$. The only other case has $p=12$, all rows are pairs, and $f$ has degree two. The 11 other pairs come from active vertices of degree two in $U$. The two junctions are the neighbors of $f$, and they give the extra marked pair. The verifier checks all 278 such marks from 1,258 shapes and proves $c_4\ge c_3$.

At rank four, the $q=13$ score proof covers $p\ge4$, since there are at most $13-p$ larger rows. The proof for $p=0,1$ also applies. For two pairs, the cap of 33 for disjoint pairs and 35 for intersecting pairs leaves a nonnegative gap with at most ten larger rows.

There remain three pairs. The pair gap is at least 266, so at most eight larger rows cannot make it drop. If there are nine, the pair gap for intersecting pairs is at least 292, again too large. Therefore the only candidate has three disjoint pairs and nine larger rows. The nine rows must all be triples. With eight triples and any larger row, the total loss is at most $8\cdot32+8=264$. There are now 12 distinct remaining rows, so $\deg(f)=2$. Write $N(f)=\{\ell,a\}$ with $\ell$ a leaf. The other two pairs come from two vertices of degree two, say $W=\{u,v\}$, and the other nine active vertices have degree three. Call these nine vertices cubic vertices for this argument.

Let $S$ be the six endpoints of the three disjoint pairs. A forbidden triple that contains a pair has no effect after the pairs. For any other triple $T$, let $k=|T\cap S|$. It blocks the $k$ partners of the endpoints that it contains. Among its $10-k$ permissible one-vertex extensions, the two-vertex extensions exclude the remaining $3-k$ pairs. If all $10-k$ one-vertex extensions are available, the loss is at most
$$
 \binom{10-k}{2}-(3-k)-(10-k).
$$
If fewer one-vertex extensions are available, the upper bound $\max_{0\le m<10-k}(\binom m2-m)$ is smaller for each $k=0,1,2,3$. The four caps are $32,25,19,14$. The loss is at most $32-6k$, also when the triple contains a pair.

There are at least four incidences of $S$ in the nine cubic neighborhoods. To see this, distinguish the two possibilities for $W$.

- If $u$ and $v$ are adjacent, each has one cubic neighbor, and these two neighbors are distinct because the pairs are disjoint. All four vertices belong to $S$. Each of the two cubic neighbors includes its neighbor from $W$ in its row. Each of those cubic vertices has exactly one neighbor in $W$ and no neighbor in $\{f,\ell\}$. Of its two other neighbors, at most one is $a$. Thus each also appears in at least one cubic row.
- If $u$ and $v$ are nonadjacent, they have four distinct cubic neighbors, all in $S$. Each of those four vertices has exactly one neighbor in $W$, no neighbor in $\{f,\ell\}$, and at most one neighbor equal to $a$. Thus each appears in at least one cubic row.

The total loss from the nine larger rows is at most $9\cdot32-4\cdot6=264$, below the pair gap. This excludes the final rank-four case. The $q=13$ tail argument now applies. All graphs of order at most 14 have unimodal total domination polynomials.
