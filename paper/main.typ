#set document(title: "Counterexamples to the Unimodality of Total Domination Polynomials", author: "Andrew MacKenzie")
#set page(paper: "us-letter", margin: (x: 1.0in, top: 0.77in, bottom: 0.77in), numbering: "1")
#set text(font: "New Computer Modern", size: 10.8pt, lang: "en")
#show math.equation: set text(font: "New Computer Modern Math")
#set par(justify: true, leading: 0.65em, spacing: 0.65em, first-line-indent: 1.5em)
#set heading(numbering: (..nums) => numbering("1.1", ..nums))
#show heading.where(level: 1): set text(size: 14pt)
#show heading.where(level: 2): set text(size: 11pt)
#show figure.caption: set text(size: 10pt)
#show figure.where(kind: table): set block(below: 1.1em)
#show table: set par(justify: false)
#show figure.where(kind: image): set block(below: 1.1em)
#show figure.where(kind: "thm"): it => block(width: 100%, breakable: false, above: 1em, below: 1em, align(left, it.body))
#let env(sup, title: none, italic: true, body) = figure(
  kind: "thm", supplement: sup, numbering: "1", outlined: false,
  [#strong[#sup #context counter(figure.where(kind: "thm")).display()#if title != none [ (#title)].] #if italic {emph(body)} else {body}],
)
#let result(letter, title, body) = block(breakable: false, above: 0.95em, below: 0.95em)[
  *Theorem #letter (#title).* #emph(body)
]
#let proof = emph[Proof.]
#let qed = h(0.45em) + sym.square.stroked
#let fam = math.cal
#let lg = math.op("log")
#let tr = math.op("tr")
#let Vvar = $V_("var")$

#align(center)[
  #text(16pt, weight: "bold")[Counterexamples to the Unimodality of\ Total Domination Polynomials]
  #v(0.5em)
  #text(11pt)[Andrew MacKenzie] \
  #text(9pt)[#link("mailto:andrew@xyzzyy.dev")[andrew\@xyzzyy.dev] #h(1em) #link("https://orcid.org/0009-0001-3913-4693")[ORCID: 0009-0001-3913-4693]] \
  #text(9pt)[November 2026]
]
#v(1.0em)
#block(inset: (x: 2.2em))[
  #align(center)[*Abstract*]
  #v(0.35em)
  #set par(first-line-indent: (amount: 1.5em, all: true))
  We construct connected bipartite graphs whose total domination polynomials are not unimodal. These graphs disprove a conjecture of Alikhani and Jafari. An analytic construction gives a valley coefficient less than $2^(-68)$ times each of two surrounding coefficients. Exact counts give smaller examples, including a graph on $6 thin 580$ vertices with maximum degree $25$. We prove unimodality for every graph on at most $12$ vertices, so the smallest counterexample has between $13$ and $6 thin 580$ vertices. By adapting a criterion for ordinary domination, we show that for $n >= 4$, minimum degree at least $log_2 n + log_2 log_2 n + 1$ guarantees unimodality with a mode at $ceil(n/2)$. This bound is sharp up to an additive constant for guaranteeing a mode at that index. Lean 4 verifies these results using only its standard axioms.
]

#v(1.5em)
= Introduction

Let $G$ be a finite simple graph with $n$ vertices. A subset $S subset.eq V(G)$ is a *total dominating set* if every vertex of $G$ has at least one neighbor in $S$ @HY (so a graph with an isolated vertex has no total dominating sets and its total domination polynomial is identically zero). Writing $d_t (G,k)$ for the number of total dominating sets of cardinality $k$, the *total domination polynomial* of $G$ is
$ D_t (G,x) = sum_(k=0)^n d_t (G,k) x^k. $
A sequence $(a_0, dots, a_n)$ of real numbers is *unimodal* if it is weakly increasing up to some index $m$ (called a *mode*) and weakly decreasing thereafter. Equivalently, the sequence contains no *strict valley*, meaning no triple $i < j < k$ with $a_j < min(a_i, a_k)$.

Alikhani and Jafari conjectured that the total domination polynomial of every graph is unimodal (@AJ16, Conjecture 2.9; circulated in 2016 and published in 2020). In the same work they proved unimodality for complete graphs and friendship graphs and used Hall’s marriage theorem to show that $d_t (G,i) <= d_t (G,i+1)$ for all $0 <= i < n/2$ (@AJ16, Theorem 2.8). Subsequent work established unimodality for certain lollipops and firecrackers, iterated coronas, book graphs, and helms, and verified unimodality computationally for all graphs of order at most $6$ @AJ21.

The corresponding unimodality question for ordinary (closed-neighborhood) domination polynomials, posed earlier by Alikhani and Peng @AP, has been studied extensively. Beaton and Brown proved unimodality for paths, cycles, complete multipartite graphs, and graphs with minimum degree at least $2 log_2 n$ (hence asymptotically almost all graphs), while showing that ordinary domination polynomials need not be log-concave @BB. Further unimodal families, root bounds, and partial monotonicity results were obtained by Bencs, Csikvári, and Regts @BCR, Zhang @Z, Burcroff and O’Brien @BO, and Omar @O, while Beaton and Schoonhoven @BS24 and Du, Heilman, and Panova @DHP26 constructed trees whose ordinary domination polynomials fail log-concavity (without necessarily failing unimodality). Recently, Chalmers @Chalmers26 and an Evidence Press preprint @EP independently refuted the Alikhani–Peng conjecture, with Chalmers constructing connected bounded-degree bipartite graphs having arbitrarily many deep peaks and @EP also identifying the sharp minimum-degree scale $log_2 n + log_2 log_2 n + O(1)$ for a central mode in ordinary domination.

Although total domination differs from ordinary domination because selected vertices must themselves be dominated by other selected vertices, combining the two-phase concentration estimates in Chalmers’s Proposition 3.2 @Chalmers26 with Latheeshkumar’s prism identity $D_t (K_2 square H, x) = D(H, x)^2$ for bipartite $H$ (@Latheesh17, Theorem 5.2.1) already yields an indirect existence proof of connected bounded-degree counterexamples to Alikhani–Jafari with arbitrarily many strict valleys (see Section 8). We give direct counterexamples, prove a minimum-degree threshold for a central mode that is sharp up to an additive constant, and exclude counterexamples through order $12$. Lean 4 verifies all four theorems.

#result("A", "Analytic counterexample")[
  The graph $G = G(18000,210,359)$ defined in @sec-construction is simple, connected, and bipartite, has no isolated vertices, and has $4 thin 094 thin 226 thin 002$ vertices. At indices $k_1 = 2 thin 050 thin 344 thin 001$, $k_2 = 2 thin 050 thin 725 thin 001$, and $k_3 = 2 thin 051 thin 157 thin 001$,
  $ d_t (G,k_2) < 2^(-68) min(d_t (G,k_1), d_t (G,k_3)). $
]

#result("B", "Smaller explicit counterexamples")[
  #set enum(numbering: "(i)")
  There exist connected bipartite graphs without isolated vertices whose total domination polynomials fail to be unimodal at much smaller orders:
  + *(Hub-ring graphs, strictly bimodal.)* The graphs $G_1$ and $G_2$ on $22 thin 601$ and $25 thin 423$ vertices defined in @sec-small-ring satisfy
    $ d_t (G_1, 11 thin 843) > d_t (G_1, 11 thin 858) < d_t (G_1, 11 thin 888),
      quad d_t (G_2, 13 thin 299) > d_t (G_2, 13 thin 356) < d_t (G_2, 13 thin 380). $
    Each coefficient sequence has support $[Q+1, n]$ ($Q=969$ for $G_1$ and $Q=1090$ for $G_2$), has no equal adjacent nonzero entries, and is strictly bimodal with its only local maxima at the outer indices above.
  + *(Hub-free layered graphs, low maximum degree.)* The graphs $L_1$, $L_2$, and $L_3$ on $6 thin 580$, $6 thin 685$, and $6 thin 790$ vertices (with maximum degrees $25$, $26$, and $27$, respectively) defined in @sec-layered satisfy
    $ d_t (L_1, 4 thin 054) > d_t (L_1, 4 thin 064) < d_t (L_1, 4 thin 072), $
    $ d_t (L_2, 4 thin 105) > d_t (L_2, 4 thin 115) < d_t (L_2, 4 thin 128), $
    $ d_t (L_3, 4 thin 149) > d_t (L_3, 4 thin 175) < d_t (L_3, 4 thin 183). $
]

#result("C", "Minimum-degree threshold for a central mode")[
  Let $n >= 4$, $L = log_2 n$, and let $delta$ be the minimum degree of an $n$-vertex graph $G$. If $delta >= L + log_2 L + 1$, then $D_t (G,x)$ is unimodal with a mode at $ceil(n/2)$. Conversely, for every sufficiently large $n$ there exists a bipartite graph of order $n$ with minimum degree $floor(L + log_2 L - 3)$ satisfying $d_t (G, ceil(n/2) + 1) > d_t (G, ceil(n/2))$. Hence the least minimum degree guaranteeing a mode at $ceil(n/2)$ for all $n$-vertex graphs is $L + log_2 L + O(1)$.
]

#result("D", "Exclusion of small orders")[
  For every finite simple graph $G$ of order $n <= 12$ (including disconnected graphs and graphs with isolated vertices), the total domination polynomial $D_t (G,x)$ is unimodal. Together with Theorem B(ii), the minimum order of a non-unimodal total domination polynomial lies in $[13, 6 thin 580]$.
]

= Hub-ring construction <sec-construction>

Let $m,p >= 1$, $1 <= w <= m$, $d >= 0$, and $q_0, dots, q_(m-1) >= 0$ be integers with $Q = sum_(i=0)^(m-1) q_i >= 1$, and set $bold(q) = (q_0, dots, q_(m-1))$ and $P = m p$. We define a graph $G = G_(w,d)(m,p; bold(q))$, with block indices taken modulo $m$, on the following disjoint vertex sets:

- a *hub* $h$ and a pendant *leaf* $ell$ adjacent only to $h$;
- *variable vertices* $A_(i,a)$, $B_(i,b)$, and $Z_(i,b,e)$ for $i in ZZ_m$, $0 <= a < p$, $0 <= b < q_i$, and $0 <= e < d$, each adjacent to $h$;
- *private clause vertices* $z_(i,b,e)$ adjacent to $B_(i,b)$ and $Z_(i,b,e)$ for each $(i,b,e)$;
- *coupling clause vertices* $c_(i,b,s,a)$ adjacent to $B_(i,b)$ and $A_(i-s,a)$ for each $(i,b,a)$ and $0 <= s < w$.

No other vertices or edges are present. Denote the set of variable vertices by #Vvar, and call the leaf together with all clause vertices the *free vertices*. There are $|Vvar| = P + (1+d)Q$ variable vertices and $Q(d + w p)$ clause vertices, so setting $C = 1 + Q(d + w p)$ for the number of free vertices gives
$ |V(G)| = 1 + C + P + (1+d)Q, quad |E(G)| = 1 + P + (1+d)Q + 2Q(d + w p). $

For the analytic proof in Section 3 we specialize to the uniform case $w=3$, $d=1$, and $q_i = q >= 1$ for all $i$, writing $G(m,p,q) = G_(3,1)(m,p;(q,dots,q))$ for $m >= 3$. In this case we abbreviate $Z_(i,b,0)$ and $z_(i,b,0)$ to $Z_(i,b)$ and $z_(i,b)$, so that $Q = m q$ and $C = 1 + m q + 3 m p q$.

When $w = m$ (full coupling across all blocks) and $d = 1$, the bipartite constraint graph whose edges are the neighborhoods of clause vertices is the two-phase construction of Bhattacharyya and Kahn (@BK13, Section 2), where valid variable subsets correspond to vertex covers (complements of independent sets). The hub and leaf translate vertex-cover constraints into total domination. With fixed block sizes and window width $w$, the number of clause vertices grows linearly in $m$. Section 3 shows that the valley survives the free-vertex factor $(1+x)^C$ at the chosen parameters.

#figure(
  image("construction.svg", width: 91%),
  caption: [Clause vertices incident to a single variable vertex $B_(i,b)$ in $G(m,2,q)$. The variable vertices $A_(i-s,a)$ belong to blocks $i-2$, $i-1$, and $i$.],
) <fig-construction>

#env("Lemma", title: [Characterization of total dominating sets])[
  A subset $S subset.eq V(G)$ is a total dominating set if and only if $h in S$ and the variable subset $X = S inter Vvar$ intersects the two-element neighborhood of every clause vertex. Call such a subset $X subset.eq Vvar$ *valid*. The membership of every free vertex in $S$ is unconstrained.
] <lem-tds>

#proof Because $ell$ has unique neighbor $h$, any total dominating set $S$ must contain $h$. Moreover, every clause vertex has degree two with both neighbors in #Vvar, so $X = S inter Vvar$ must contain at least one of the two neighbors of every clause vertex, i.e., $X$ is valid.

Conversely, suppose $h in S$ and $X$ is valid. Then $h$ dominates $ell$ and every vertex of #Vvar, while validity ensures that every clause vertex has a neighbor in $X subset.eq S$. It remains only to check that $h$ itself has a neighbor in $S$. Since $Q, p, w >= 1$, there is at least one coupling clause. Validity gives this clause a neighbor in $X$, and that neighbor is also adjacent to $h$. Since no free vertex is needed to dominate any vertex once $h in S$ and $X$ is valid, all $C$ free vertices may be chosen independently. #qed

#env("Lemma", title: [Structural properties])[
  The graph $G_(w,d)(m,p; bold(q))$ is simple, connected, and bipartite, and has no isolated vertices.
] <lem-graph>

#proof Every edge joins a vertex in ${h} union {"clause vertices"}$ to a vertex in ${ell} union Vvar$, so the graph is bipartite. No edge is repeated and no loop is formed because all clause vertices are distinct and each is joined to two distinct variable vertices ($B_(i,b)$ is distinct from every $A$- and $Z$-vertex). Every vertex in ${ell} union Vvar$ is adjacent to $h$, and every clause vertex is adjacent to some $B_(i,b)$ and thus lies at distance two from $h$; hence $G$ is connected and has minimum degree at least one. #qed

#block(breakable: false, above: 0.75em)[
  By @lem-tds, summing over all subsets of free vertices and all valid variable subsets yields the factorization
  #set math.equation(numbering: "(1)")
  $ D_t (G,x) = x(1+x)^C H(x), quad H(x) = sum_(X "valid") x^(|X|). $ <eq-factor>
]

= Analytic proof of Theorem A

== Two pure families and a Chernoff valley bound

Fix $G = G(m,p,q)$ with $m >= 3$ and $3 divides Q$, and set $N_1 = C + P + Q$. We cover all valid variable sets $X subset.eq Vvar$ by three families:
- $fam(I)$ consists of all valid sets containing every $B$ vertex;
- $fam(I I)$ consists of all valid sets containing every $A$ vertex;
- $fam(I I I)$ consists of all remaining valid sets (those omitting at least one $B$ vertex and at least one $A$ vertex).

Notice that $fam(I)$ and $fam(I I)$ overlap (their intersection contains valid sets with all $A$ and all $B$ vertices); each family individually yields a lower bound, while summing all three contributions yields an upper bound.

Within $fam(I)$, every clause vertex is already dominated by its $B$ neighbor, so all $P$ vertices of type $A$ and all $Q$ vertices of type $Z$ are unconstrained; together with the hub and $C$ free vertices, $fam(I)$ contributes $x^(1+Q)(1+x)^(N_1)$ to $D_t (G,x)$. Within $fam(I I)$, every coupling clause $c_(i,b,s,a)$ is already dominated by its $A$ neighbor, leaving only the private clauses $z_(i,b)$, which allow three choices for each pair $(B_(i,b), Z_(i,b))$: two of size one and one of size two. Thus $fam(I I)$ contributes $x^(1+P+Q)(1+x)^C (2+x)^Q$ to $D_t (G,x)$.

For the left peak, set $k_1 = 1 + Q + floor(N_1 / 2)$. Because the central binomial coefficient is a maximum among the $N_1 + 1$ terms summing to $2^(N_1)$, restricting to $fam(I)$ gives
$ d_t (G,k_1) >= binom(N_1, floor(N_1/2)) >= B_1 := 2^(N_1)/(N_1 + 1). $

For the right peak, set $k_3 = 1 + P + Q + floor(C/2) + Q/3$. Let $a_j = binom(Q,j) 2^(Q-j)$ for $0 <= j <= Q$. Since $a_(j+1)/a_j = (Q-j)/(2(j+1))$, the sequence $(a_j)$ increases up to $j = Q/3$ and decreases thereafter, so $a_(Q/3)$ is a maximum among the $Q+1$ terms summing to $3^Q$. Retaining only the single convolution term $(floor(C/2), Q/3)$ from $fam(I I)$ gives
$ d_t (G,k_3) >= binom(C, floor(C/2)) binom(Q, Q/3) 2^(Q - Q/3)
  >= B_3 := (2^C 3^Q)/((C+1)(Q+1)). $

For an intermediate index $k_2$ satisfying $1 + Q <= k_2 <= 1 + Q + N_1$ and $1 + P + Q <= k_2 <= 1 + P + C + 2Q$, put $j_1 = k_2 - 1 - Q$ and $s = k_2 - 1 - P$, and write $H_3(x) = sum_(X in fam(I I I)) x^(|X|)$. Because $fam(I) union fam(I I) union fam(I I I)$ covers all valid variable sets, $d_t (G,k_2) <= U_1 + U_2 + U_3$, where
$ U_1 = binom(N_1, j_1), quad U_2 = [x^s](1+x)^C (x(2+x))^Q, $
$ U_3 = [x^(k_2)] x(1+x)^C H_3(x) <= 2^C |fam(I I I)|. $
The final inequality holds because every valid variable set in $fam(I I I)$ has $2^C$ total extensions over the free vertices.

#env("Lemma", title: [Chernoff coefficient bound])[
  If $f(x) = sum_(r >= 0) f_r x^r$ is a polynomial with nonnegative coefficients and $t > 0$, then $[x^a] f <= f(t) / t^a$ for every integer $a >= 0$.
] <lem-coeff>

#proof Every term in the sum $f(t) = sum_(r >= 0) f_r t^r$ is nonnegative, so $f_a t^a <= f(t)$. #qed

Applying @lem-coeff to $(1+x)^(N_1)$ at $t = (T+1)/T$ with $T = 2675$ (close to the minimizer $j_1 / (N_1 - j_1)$ for the parameters in Section 3.3), and to $(1+x)^C (x(2+x))^Q$ at $x = alpha / beta$ with $(alpha, beta) = (2374, 2375)$, gives
$ U_1 <= (1+t)^(N_1)/t^(j_1), quad
  U_2 dot alpha^s beta^(C + 2Q - s) <= (alpha + beta)^C (alpha(alpha + 2beta))^Q. $ <eq-chernoff>

== Suppressing mixed configurations

For any valid set $X subset.eq Vvar$, define a cyclic binary word $tau in {0,1}^(ZZ_m)$ by setting $tau_j = 1$ if some $B_(j,b)$ is absent from $X$, and $tau_j = 0$ otherwise. Whenever $tau_j = 1$, the coupling clauses incident to that absent vertex force all $A$ vertices in blocks $j$, $j-1$, and $j-2$ into $X$. In particular, if $tau$ is constant, then either $tau equiv 0$ (all $B$ vertices present, so $X in fam(I)$) or $tau equiv 1$ (every block $A_j$ forced in by $tau_j = 1$, so $X in fam(I I)$). Every $X in fam(I I I)$ therefore has a nonconstant word $tau$, which must contain at least one index $i in ZZ_m$ with $(tau_i, tau_(i+1)) = (0,1)$.

#env("Lemma", title: [Mixed-family bound])[
  Suppose $L >= 1$ and $Lambda > 0$ satisfy $(2^(p+q) + 2^q L) L <= Lambda$ and $3^q (1 + L) <= Lambda$. Then
  $ |fam(I I I)| L^(m-1) <= m dot 2^q dot L dot Lambda^(m-1). $
] <lem-mixed>

#proof Fix a cyclic word $tau in {0,1}^(ZZ_m)$. In block $j$, the pairs $(B_(j,b), Z_(j,b))$ admit $2^q$ choices when $tau_j = 0$ (all $B_(j,b)$ present, each $Z_(j,b)$ optional) and $3^q - 2^q <= 3^q$ choices when $tau_j = 1$. Meanwhile, the $A$ vertices of block $j$ are forced into $X$ whenever any of $tau_j$, $tau_(j+1)$, or $tau_(j+2)$ equals $1$. Relaxing the constraint from $tau_(j+2)$ for an upper bound leaves at most $2^p$ choices for block $A_j$ when $tau_j = tau_(j+1) = 0$, and a single choice otherwise. Multiplying across blocks, the number of valid sets $X$ with word $tau$ is at most $product_(j in ZZ_m) W_(tau_j, tau_(j+1))$, where
$ W = mat(2^(p+q), 2^q; 3^q, 3^q). $

Each $X in fam(I I I)$ admits at least one position $i in ZZ_m$ with $(tau_i, tau_(i+1)) = (0,1)$. Fixing $i$ and summing the product of transition weights over all $(m-1)$-step walks from $tau_(i+1) = 1$ to $tau_i = 0$ contributes $W_(0,1) (W^(m-1))_(1,0) = 2^q (W^(m-1))_(1,0)$. Summing over the $m$ choices of $i$ gives
$ |fam(I I I)| <= m dot 2^q (W^(m-1))_(1,0). $

Now set $v = (1, L)^(top)$. By hypothesis,
$ (W v)_0 = 2^(p+q) + 2^q L <= (Lambda / L) dot 1, quad (W v)_1 = 3^q (1 + L) <= (Lambda / L) dot L, $
so $W v <= (Lambda / L) v$ entrywise. Since $W$ has nonnegative entries, induction yields $W^(m-1) v <= (Lambda / L)^(m-1) v$. Finally, $(W^(m-1))_(1,0) <= (W^(m-1))_(1,0) dot 1 + (W^(m-1))_(1,1) dot L = (W^(m-1) v)_1 <= (Lambda / L)^(m-1) L$. Multiplying through by $m dot 2^q L^(m-1)$ completes the proof. #qed

== Parameters and rational certification for Theorem A

Specialize to $(m,p,q) = (18000, 210, 359)$. Then
$ C = 4 thin 077 thin 522 thin 001, quad P = 3 thin 780 thin 000, quad Q = 6 thin 462 thin 000, $
$ N_1 = 4 thin 087 thin 764 thin 001, quad n = 4 thin 094 thin 226 thin 002, $
and the chosen indices are $k_1 = 2 thin 050 thin 344 thin 001$, $k_2 = 2 thin 050 thin 725 thin 001$, and $k_3 = 2 thin 051 thin 157 thin 001$, giving $j_1 = 2 thin 044 thin 263 thin 000$ and $s = 2 thin 046 thin 945 thin 000$.

In @lem-mixed, choose $L = 2^18$ and $Lambda = 3^q (1 + L)$. The second hypothesis holds with equality. For the first, exact integer arithmetic gives $3^359 > 2^569$, whence
$ (2^(p+q) + 2^q L) L = 2^587 + 2^395 < 2^587 + 2^569 = 2^569 (1 + 2^18) < 3^359 (1 + L) = Lambda. $

#figure(
  table(
    columns: (auto, 1fr, auto),
    align: (left, left, right),
    inset: (x: 7pt, y: 6pt),
    stroke: (x, y) => (bottom: if y == 0 { 0.7pt } else { 0.35pt + luma(205) }),
    table.header([*Bound*], [*Logarithmic expression*], [*Offset from* $N_1$]),
    [$lg_2 B_1 =$], [$N_1 - lg_2(N_1 + 1)$], [$-31.929$],
    [$lg_2 B_3 =$], [$C + Q lg_2 3 - lg_2(C + 1) - lg_2(Q + 1)$], [$-26.869$],
    [$lg_2 U_1 <=$], [$N_1 lg_2(1 + t) - j_1 lg_2 t$], [$-102.462$],
    [$lg_2 U_2 <=$], [$C lg_2(alpha + beta) + Q lg_2(alpha(alpha + 2beta))$ \ $quad - s lg_2 alpha - (C + 2Q - s) lg_2 beta$], [$-104.193$],
    [$lg_2 U_3 <=$], [$C + lg_2 m + q + 18$ \ $quad + (m - 1)(q lg_2 3 + lg_2(1 + 2^(-18)))$], [$-150.087$],
  ),
  caption: [Logarithmic forms of the peak lower bounds $B_1, B_3$ and upper bounds for $U_1, U_2, U_3$, together with their offsets from $N_1$ rounded to three decimal places. Here $t = 2676/2675$ and $(alpha, beta) = (2374, 2375)$.],
) <tab-margins>

To certify the numerical comparisons in @tab-margins without relying on floating-point rounding, write any positive rational $u$ as $u = 2^a y$ with $a in ZZ$ and $1 <= y < 2$, and set $z = (y-1)/(y+1) in [0, 1/3)$. From the identity $ln y = ln((1+z)/(1-z)) = 2 sum_(j=0)^infinity z^(2j+1)/(2j+1)$, truncating after $j = 23$ and bounding the tail by a geometric series gives $S(z) <= ln y <= S(z) + R(z)$, where
$ S(z) = 2 sum_(j=0)^23 z^(2j+1)/(2j+1), quad R(z) = (2 z^49)/(49(1 - z^2)). $
#block(breakable: false)[
  Evaluating the same bounds for $ln 2$ at $z = 1/3$ yields the two-sided rational enclosure
  $ a + S(z)/(S(1/3) + R(1/3)) <= lg_2 u <= a + (S(z) + R(z))/S(1/3). $
]
The script `verify_rational.py` substitutes these enclosures into @tab-margins using exact rational arithmetic. It reverses the inequalities when multiplying by a negative number and certifies lower offsets strictly above $-31.930$ for both $lg_2 B_1$ and $lg_2 B_3$, and upper offsets strictly below $-102.461$, $-104.192$, and $-150.086$ for $lg_2 U_1$, $lg_2 U_2$, and $lg_2 U_3$, respectively. Every $U_r$ therefore satisfies $U_r < 2^(-70.5) min(B_1, B_3)$. Since $3 dot 2^(-70.5) < 2^(-68)$ (as $9 < 2^5$), we conclude that
$ d_t (G, k_2) <= U_1 + U_2 + U_3 < 2^(-68) min(B_1, B_3) <= 2^(-68) min(d_t (G, k_1), d_t (G, k_3)). $
Combining this with @lem-graph proves Theorem A. #qed

Lean verifies the same margin at these indices by a separate integer argument (Section 7).

== Intuition: why two competing phases produce a valley

Families $fam(I)$ and $fam(I I)$ have total masses $2^C 2^(P+Q)$ and $2^C 3^Q$, with per-block growth-rate ratio $3^q slash 2^(p+q) = 2^(q(lg_2(3/2) - p/q))$. Choosing the rational approximation $p/q = 210/359$ leaves an imbalance of only $q lg_2 3 - (p+q) approx 0.001538$ bits per block, or about $27.7$ bits across the entire ring.

Conditioned on its variable subset lying in $fam(I)$ or $fam(I I)$, the cardinality of a uniformly random total dominating set is distributed as
$ 1 + Q + "Bin"(N_1, 1/2)
  quad "and" quad
  1 + P + Q + "Bin"(C, 1/2) + "Bin"(Q, 1/3), $
respectively, where the two binomial summands in the second law are independent. Their means are separated by $P/2 - Q/6 = m(3p - q)/6 = 813 thin 000$, while their standard deviations are approximately $31 thin 968$ and $31 thin 950$, so the means lie roughly $25.4$ standard deviations apart. Meanwhile, each $(0,1)$ transition in a mixed word forces a block of $A$ vertices to be full without unlocking its $B$ vertices, incurring a domain-wall penalty of $2^(-p)$ (comparable to $(2/3)^q$). The coarse bounds in @tab-margins spend most of the vertex budget overcoming the smoothing factor $(1+x)^C$ analytically; exact transfer-matrix calculations shrink the required order by nearly six orders of magnitude.

= Smaller counterexamples via exact transfer matrices

== Hub-ring counterexamples $G_1$ and $G_2$ <sec-small-ring>

To construct smaller counterexamples within the hub-ring family, we allow non-uniform block sizes $q_i$ distributed as evenly as possible around $Q/m$:
$ q_i = floor((i+1)Q/m) - floor(i Q/m), quad 0 <= i < m. $
We take $G_1 = G_(9,2)(156, 2; bold(q))$ with $Q = 969$ (so $q_i in {6,7}$) and $G_2 = G_(6,2)(117, 3; bold(q))$ with $Q = 1090$ (so $q_i in {9,10}$).

#env("Lemma", title: [Exact transfer-matrix representation])[
  Let $g(x) = x(1+x)^d$. For each $0 <= i < m$, define the $(w+1) times (w+1)$ matrix $M_i$ over $ZZ[x]$, indexed by $0, 1, dots, w$, whose only possibly nonzero entries are
  $ (M_i)_(r, 0) &= ((1+x)^p - x^p) g^(q_i) && quad (0 <= r <= w), \
    (M_i)_(r, r+1) &= x^p g^(q_i) && quad (0 <= r < w - 1), \
    (M_i)_(r, w) &= x^p (g + x^d)^(q_i) && quad (r in {w-1, w}). $
  Then $H(x) = tr(M_0 M_1 dots.c M_(m-1))$.
] <lem-transfer>

#proof Call block $A_i$ *full* in a subset $X subset.eq Vvar$ if all $p$ of its vertices lie in $X$. Scanning around the ring, let the state $r in {0, 1, dots, w}$ record the number of consecutive full $A$-blocks ending at block $i-1$, capped at $w$. At step $i$, choosing a non-full block $A_i$ carries weight $(1+x)^p - x^p$ and resets the run length to $0$; choosing a full block $A_i$ carries weight $x^p$ and advances the state to $min(r+1, w)$.

If the updated run length is strictly less than $w$, then at least one $A$ vertex among blocks $i-w+1, dots, i$ is absent from $X$, so every $B_(i,b)$ in block $i$ is forced into $X$ and its $d$ private $Z$ vertices are unconstrained, contributing $g^(q_i)$. If the updated run length equals $w$, then all $w$ blocks $A_(i-w+1), dots, A_i$ are full, so each $B_(i,b)$ may also be omitted at the cost of forcing all $d$ of its private $Z$ vertices into $X$, contributing $(g + x^d)^(q_i)$.

Taking the trace sums over all cyclic state sequences whose ending state equals their starting state. If at least one block $A_i$ is non-full, the reset to state $0$ at that block uniquely determines the state at every index around the cycle. If all $m$ blocks are full, then because $m >= w$ the only consistent fixed state is $w$. Hence every valid variable subset $X$ is counted exactly once with weight $x^(|X|)$. #qed

#figure(
  placement: auto,
  table(
    columns: (1.1fr, 1fr, 1fr),
    align: (left, center, center),
    inset: (x: 8pt, y: 4pt),
    stroke: (x, y) => (bottom: if y == 0 { 0.7pt } else { 0.35pt + luma(205) }),
    table.header([*Quantity*], [*$G_1$*], [*$G_2$*]),
    [Parameters $(m,p,w,d,Q)$], [$(156, 2, 9, 2, 969)$], [$(117, 3, 6, 2, 1090)$],
    [Block sizes $q_i$], [$6, 7$], [$9, 10$],
    [Vertices $n$], [22,601], [25,423],
    [Edges], [41,980], [47,222],
    [Variable vertices $|Vvar|$], [3,219], [3,621],
    [Clause vertices], [19,380], [21,800],
    [Support $[Q+1, n]$], [$[970, 22 thin 601]$], [$[1 thin 091, 25 thin 423]$],
    [Turning points $(k_1, k_2, k_3)$], [$(11 thin 843, 11 thin 858, 11 thin 888)$], [$(13 thin 299, 13 thin 356, 13 thin 380)$],
    [$d_t (G, k_1) slash d_t (G, k_2)$], [1.000236], [1.014411],
    [$d_t (G, k_3) slash d_t (G, k_2)$], [1.001533], [1.001448],
    [Decimal digits at turning points], [6,510], [7,323],
  ),
  caption: [Parameters and exact valley statistics for the hub-ring graphs $G_1$ and $G_2$ of Theorem B(i). Ratios are rounded to six decimal places.],
) <tab-small>

#figure(
  placement: auto,
  image("valley_plot.svg", width: 100%),
  caption: [Exact total domination coefficients near the valleys of $G_1$ (left) and $G_2$ (right), normalized by the valley value $d_t (G, k_2)$. Note the different vertical scales.],
) <fig-valleys>

The two FLINT recurrences in `graph_exact.py` compute the full polynomials, and Lean verifies the six displayed coefficients and all $21 thin 631$ and $24 thin 332$ adjacent comparisons on the respective supports (Section 7). The script `audit_ntt.py` checks the six coefficients modulo two primes. The independent script `independent_check.py` reconstructs those integers using the Chinese remainder theorem.

== Hub-free layered counterexamples with private leaves <sec-layered>

Eliminating the global hub $h$ reduces the order by more than a factor of three while keeping the maximum degree small. We arrange $7$ cyclic layers (indexed by $ZZ_7$) of $5$ cyclic cells (indexed by $ZZ_5$), placing $3$ roots of type $A$ and $8$ roots of type $B$ in each cell. Each $B$ root is assigned a *profile* specifying:
- a nonempty set of *cell offsets* in $ZZ_5$ within the current layer and within the previous layer; for every listed offset $delta$ and every $A$ root in the corresponding cell, we insert a distinct degree-two *bridge* vertex adjacent to that $B$ root and that $A$ root;
- a count $g in {4, 5}$ of *guard* vertices adjacent to the $B$ root, with two private degree-one *leaves* attached to each guard.

@tab-profiles gives the eight $B$-root profiles per cell for each graph.

#figure(
  placement: auto,
  table(
    columns: (0.65fr, 0.95fr, 1.3fr, 1.3fr, 0.8fr),
    align: (center, center, center, center, center),
    inset: (x: 6pt, y: 3.5pt),
    stroke: (x, y) => (bottom: if y in (0, 5, 8) { 0.7pt } else { 0.35pt + luma(205) }),
    table.header([*Graph*], [*$B$ roots / cell*], [*Current-layer \ offsets*], [*Previous-layer \ offsets*], [*Guards $g$*]),
    [$L_1$], [2], [$0, 2$], [$0, 1$], [5],
    [$L_1$], [1], [$0$], [$0, 1$], [4],
    [$L_1$], [1], [$2$], [$0$], [4],
    [$L_1$], [1], [$0, 2$], [$0$], [4],
    [$L_1$], [3], [$0, 2$], [$1$], [4],
    [$L_2$], [2], [$0, 2$], [$0, 1$], [5],
    [$L_2$], [5], [$0, 2$], [$1$], [4],
    [$L_2$], [1], [$0, 2$], [$0$], [4],
    [$L_3$], [2], [$0, 2$], [$1$], [5],
    [$L_3$], [3], [$0, 2$], [$0$], [4],
    [$L_3$], [3], [$0, 2$], [$0, 1$], [4],
  ),
  caption: [Profiles assigned to the eight $B$ roots per cell for the three hub-free layered graphs $L_1$ ($n=6 thin 580$), $L_2$ ($n=6 thin 685$), and $L_3$ ($n=6 thin 790$). Offsets are added modulo $5$ to the cell index of the $B$ root.],
) <tab-profiles>

Each $L_r$ is simple by construction. Every edge joins a vertex in $U = {"bridges"} union {"guards"}$ to one in $W = {"roots"} union {"leaves"}$, so the graph is bipartite. In each cell, one $B$ root links the $A$ roots at offsets $0$ and $2$ in the current layer and at offset $0$ in the previous layer. Steps of size $2$ reach every cell of a layer modulo $5$, and the links to the previous layer connect all seven layers. Every other vertex attaches to these roots, so the graph is connected. The leaves give minimum degree $1$.

In a total dominating set $S$, the choices in $S inter U$ must dominate $W$, and those in $S inter W$ must dominate $U$. These choices are independent, so the polynomial factors as
$ D_t (L_r, x) = F_U (x) dot F_W (x). $

On the $U$-side, every private leaf has a unique neighbor (its guard), forcing all $35 dot 34 = 1 thin 190$ guards into $S inter U$; these guards already dominate all $B$ roots and leaves. Each of the $105$ $A$-roots is dominated only by its incident bridges, which form $105$ pairwise disjoint sets of size $beta_r$ ($beta_1 = 25$, $beta_2 = 26$, $beta_3 = 27$). Thus
$ F_U (x) = x^(1190) ((1+x)^(beta_r) - 1)^(105). $

On the $W$-side, call the $3$-element $A$-bundle in a cell *full* if all three of its $A$ roots lie in $S$, and record the incomplete bundles of layer $ell in ZZ_7$ by a $5$-bit mask $sigma_ell in {0,1}^5$. Each full $A$-bundle contributes $x^3$ and each incomplete bundle contributes $(1+x)^3 - x^3$. A $B$ root is forced into $S$ whenever any of its coupled $A$-bundles (in layer $ell$ or $ell - 1$) is incomplete (so that the bridges connecting it to missing $A$ roots remain dominated). A selected $B$ root with $g$ guards leaves all $2g$ leaves unconstrained, contributing $x(1+x)^(2g)$; an omitted $B$ root forces at least one of each guard's two leaves into $S$, contributing $((1+x)^2 - 1)^g$. The $32 times 32$ matrix $T_r(x)$ has the previous layer’s mask as its row and the current layer’s mask as its column. The entry multiplies the current layer’s $A$-bundle weights by the weights for its $B$ roots and their leaves. An optional $B$ root contributes the sum of its selected and omitted weights. The trace closes the transition from layer $6$ to layer $0$, giving
$ F_W (x) = tr(T_r (x)^7). $

#figure(
  placement: auto,
  table(
    columns: (auto, auto, auto, auto, auto, auto, auto),
    align: (center, right, right, center, center, center, center),
    inset: (x: 6pt, y: 4pt),
    stroke: (x, y) => (bottom: if y == 0 { 0.7pt } else { 0.35pt + luma(205) }),
    table.header([*Graph*], [*$n$*], [*$|E|$*], [*$Delta$*], [*Valley $(i, j, k)$*], [*$d_t(i)/d_t(j)$, $d_t(k)/d_t(j)$*], [*Digits*]),
    [$L_1$], [6,580], [8,820], [25], [$(4 thin 054, 4 thin 064, 4 thin 072)$], [1.000481, 1.000297], [1,537],
    [$L_2$], [6,685], [9,030], [26], [$(4 thin 105, 4 thin 115, 4 thin 128)$], [1.000488, 1.001244], [1,569],
    [$L_3$], [6,790], [9,240], [27], [$(4 thin 149, 4 thin 175, 4 thin 183)$], [1.013077, 1.000557], [1,600],
  ),
  caption: [Parameters and exact strict-valley statistics for the three hub-free layered counterexamples of Theorem B(ii). All three have support $[1 thin 575, n]$ and minimum degree $1$. Ratios are rounded to six decimal places.],
) <tab-layered>

#figure(
  placement: auto,
  image("layered_valleys.svg", width: 100%),
  caption: [Exact total domination coefficients near the strict valleys of $L_1$, $L_2$, and $L_3$, normalized by each graph's valley value $d_t (L_r, j)$. Green markers indicate the surrounding peaks and red markers indicate the valleys.],
) <fig-layered-valleys>

An independent backward recurrence starting from the $B$-root omission masks matches $tr(T_r (x)^7)$ identically across every degree in `verification/layered/certify_mixed_trim.py`, and Lean 4 kernel-verifies the exact polynomial factorization, graph structure, and all nine displayed coefficients in `LayeredCounterexamples.lean` (Section 7).

All six counterexamples in Theorems A and B also fail to be log-concave (and hence fail to be real-rooted by Newton’s inequalities): every superset of a total dominating set is again a total dominating set, so the nonzero coefficients of $D_t (G,x)$ have contiguous support, and any nonnegative log-concave sequence with contiguous support is unimodal.

= Minimum-degree threshold for a central mode <sec-degree>

We now prove Theorem C by adapting the one-vertex repair identity and sparse-neighborhood lower bound of @EP from closed neighborhoods (ordinary domination) to open neighborhoods (total domination). Throughout this section all logarithms are base two.

#proof *Sufficiency.* Write $d_k = d_t (G,k)$ and $b_v = deg(v)$. Let $R_k$ count pairs $(S, x)$ with $|S| = k$ and $x in V(G) without S$ such that $S$ misses at least one open neighborhood $N(v)$ while $S union {x}$ meets every open neighborhood. Double-counting pairs $(T, x)$ with $T$ a total dominating set of size $k+1$ and $x in T$ (distinguishing whether $T without {x}$ is already total dominating) yields
#block(breakable: false, above: 0.4em, below: 0.4em)[
  #set math.equation(numbering: "(1)")
  $ (k+1) d_(k+1) = (n-k) d_k + R_k. $ <eq-repair>
]
Since $R_k >= 0$, we immediately recover $d_k <= d_(k+1)$ for all $0 <= k < ceil(n/2)$.

Now suppose $k >= ceil(n/2)$. For any vertex $v$, the probability that a uniformly random $k$-subset $S subset.eq V(G)$ misses $N(v)$ is $0$ if $k > n - b_v$, and otherwise equals
$ binom(n - b_v, k) / binom(n, k) = product_(j=0)^(b_v - 1) (n - k - j)/(n - j) <= 2^(-b_v), $
because $(n - k - j)/(n - j) <= (n - k)/n <= 1/2$ for every $0 <= j < b_v$. Each $k$-set missing $N(v)$ can be repaired only by adding a vertex $x in N(v)$, giving at most $b_v$ repairs. Summing over all $v in V(G)$ yields
$ R_k <= binom(n,k) sum_(v in V(G)) b_v 2^(-b_v), quad d_k >= binom(n,k) (1 - sum_(v in V(G)) 2^(-b_v)). $
Whenever the weighted degree budget satisfies
$ sum_(v in V(G)) (b_v + 1) 2^(-b_v) <= 1, $
we obtain $R_k <= d_k$, and @eq-repair gives $(k+1) d_(k+1) <= (n - k + 1) d_k <= (k + 1) d_k$ for every $k >= ceil(n/2)$, proving that $D_t (G,x)$ is unimodal with a mode at $ceil(n/2)$.

Under the hypothesis $delta >= L + log_2 L + 1$, let $a = L + log_2 L + 1$. Since $(x+1)2^(-x)$ is decreasing on $[1, infinity)$, for $L >= 4$ ($n >= 16$) we have
$ sum_(v in V(G)) (b_v + 1) 2^(-b_v) <= n (a + 1) 2^(-a) = (L + log_2 L + 2)/(2L) <= 1. $
For $7 <= n <= 9$ the hypothesis forces $delta >= 6$, and for $10 <= n <= 15$ it forces $delta >= 7$; both ranges satisfy $n(delta + 1) 2^(-delta) <= 1$. For $n in {4, 5}$ the condition $delta >= L + log_2 L + 1$ exceeds $n-1$ and is vacuous, while for $n = 6$ it forces $G = K_6$, whose coefficients from size $2$ onward are binomial coefficients with mode at $3 = ceil(6/2)$.

*Sharpness.* Fix a sufficiently large integer $n$, set $b = floor(L + log_2 L - 3)$ and $k = ceil(n/2)$, and put $m = floor(n/2)$. Construct a bipartite graph on two copies of $ZZ_m$ by joining each left vertex $x in ZZ_m$ to the $b$ right vertices $x + s_j mod m$, where $s_j = 2 b^2 j + j^2$ for $0 <= j < b$. For $0 <= j < i < b$, Euclidean division of $s_i - s_j = 2 b^2 (i - j) + (i^2 - j^2)$ by $2 b^2$ uniquely recovers $i - j$ and $i^2 - j^2$, hence the pair $(i, j)$. Since $s_(b-1) = O(b^3) = o(m)$, positive and negative differences remain distinct modulo $m$, so any two distinct vertices on the same side share at most one common neighbor. When $n$ is odd, add one extra right vertex joined to the $b$ left vertices $0, M, dots, (b-1)M$ with $M = 2 s_(b-1) + 1$; because $b M = O(b^4) = o(m)$, these neighbors lie at pairwise cyclic distance exceeding $s_(b-1)$, so every original right vertex shares at most one neighbor with the new vertex. In both parities, every vertex has degree $b$ or $b+1$ (with minimum degree attained at $b$), and any two distinct open neighborhoods intersect in at most $2$ vertices.

Fix a vertex $u$ and sample a uniform $k$-subset $S subset.eq V(G) without N(u)$. For any other vertex $w != u$, the conditional probability that $S$ misses $N(w)$ is at most $2^(-|N(w) without N(u)|)$ by the same product bound on $n - b_u$ elements. At most $(b+1)^2$ vertices $w$ have $N(w) inter N(u) != emptyset$, each with $|N(w) without N(u)| >= b - 2$, while every remaining vertex has $|N(w) without N(u)| >= b$. Thus the conditional probability that $S$ misses any second neighborhood is at most $(n + 4(b+1)^2) 2^(-b) = o(1)$, uniformly in $u$.

Every $k$-set missing *only* $N(u)$ admits exactly $b_u >= b$ repairs. For $r in {b, b+1}$ and $k = ceil(n/2)$, each factor of $binom(n-r, k) / binom(n, k)$ is $(1 + O(b/n))/2$, so $binom(n-r, k) / binom(n, k) = 2^(-r) (1 + O(b^2/n))$. Summing over all $n$ vertices $u$ gives
$ R_k / binom(n, k) >= (1 - o(1)) n b 2^(-b-1) >= (1 - o(1)) (4 b)/L. $
This lower bound tends to $4$ because $b/L -> 1$. In particular, $R_k > 2 binom(n, k) >= 2 d_k$ for all sufficiently large $n$. Rewriting @eq-repair as
$ (k+1)(d_(k+1) - d_k) = R_k - (2k + 1 - n) d_k $
and noting that $2k + 1 - n in {1, 2}$ gives $d_(k+1) > d_k$, excluding a mode at $ceil(n/2)$. #qed

The sharpness construction rules out a mode at $ceil(n/2)$. Its total domination polynomial may still be unimodal with a later mode.

= Exclusion of small orders through 12 <sec-small>

We prove Theorem D by counting complements of total dominating sets. A subset $S subset.eq V(G)$ of size $n - r$ is total dominating if and only if its complement $T = V(G) without S$ of size $r$ contains no open neighborhood $N(v)$. Setting $F$ to be the set of *forced vertices* (vertices $u$ such that $N(w) = {u}$ for some leaf $w$), every valid complement must avoid $F$, so $d_t (G, n - r)$ equals the number $c_r$ of $r$-subsets of $U = V(G) without F$ avoiding the family $fam(B)$ of open neighborhoods disjoint from $F$. Each forced vertex accounts for a distinct singleton neighborhood discarded when forming $fam(B)$. Thus $|fam(B)| <= |U|$, and if $G$ has no isolated vertices, every remaining neighborhood has size at least $2$. The complement counts reverse the coefficient sequence, which preserves unimodality.

#proof *Proof of Theorem D.* If $G$ has an isolated vertex, $D_t (G,x) = 0$ is trivially unimodal; assume therefore that $delta(G) >= 1$. Write $c_r (fam(F))$ for the number of $r$-subsets of $U$ avoiding every set in a family $fam(F)$, and abbreviate $c_r = c_r (fam(B))$. Since the avoiding family is downward closed, double-counting inclusions between consecutive ranks gives $(r+1) c_(r+1) <= (|U| - r) c_r$, so $c_(r+1) <= c_r$ for all $r >= floor(abs(U)/2)$. A failure of unimodality requires a strict decrease followed by a later strict increase. Both comparisons must precede the weakly decreasing tail.

Two elementary bounds govern these low-rank differences:
+ *Kruskal–Katona rank ceiling.* Because the avoiding family is downward closed, if $c_r <= binom(2r + 1, r)$, then the Kruskal–Katona shadow bound forces $c_(r+1) <= c_r$ (comparing with an initial segment of colex order, since $binom(t, r+1) <= binom(t, r)$ for all $t <= 2r + 1$). In particular, at $r = 4$ any avoiding family with $c_4 <= binom(9, 4) = 126$ satisfies $c_5 <= c_4$ and cannot form a valley at rank $4$.
+ *Incremental forbidden-set loss.* Suppose a single forbidden set $A subset.eq U$ of size $s$ is adjoined to a family $fam(F)$. Partitioning the $r$-subsets of $U$ that contain $A$ into those avoiding $fam(F)$ (count $R_r$) and those already containing some member of $fam(F)$ (count $B_r$), the family of sets counted by $B_r$ (viewed inside $U without A$) is upward closed. Whenever $r + 1 - s <= |U| - r$, double-counting inclusions gives $B_(r+1) >= B_r$, whence
  $ R_(r+1) - R_r = (binom(|U|-s, r+1-s) - B_(r+1)) - (binom(|U|-s, r-s) - B_r) <= binom(|U|-s, r+1-s) - binom(|U|-s, r-s). $
  Thus adjoining $A$ lowers $c_(r+1) - c_r$ by at most $binom(|U|-s, r+1-s) - binom(|U|-s, r-s)$.

Combining these two bounds eliminates every case with $|U| <= 11$ directly (formalized in `SmallOrderReduction.lean` as `totalDomPoly_unimodal_of_order_le_eleven`), proving unimodality for all graphs of order at most $11$.

At $n = 12$, a counterexample must have $F = emptyset$ and $|U| = 12$. With no isolated vertices and no forced vertices, its minimum degree is at least $2$. The incremental bound gives $c_0 <= c_1 <= c_2 <= c_3$, and the counts are weakly decreasing from $c_6$ onward. We show that $c_5 <= c_4$ implies $c_6 <= c_5$.

If a forbidden pair is present, it excludes $binom(10,2) = 45$ four-sets, so $c_4 <= 450$. Otherwise, let $t$ be the number of forbidden triples. At rank $4$, the incremental bound gives $c_5 - c_4 >= 297 - 7 |fam(B)| - 20t$. Since $|fam(B)| <= 12$ and $c_5 <= c_4$, there are at least five forbidden triples. Each lies in nine four-sets, and two distinct triples lie together in at most one four-set. Five triples therefore exclude at least $45 - 10 = 35$ four-sets, so $c_4 <= 460$. In both cases $c_5 <= c_4 <= binom(11,5) = 462$, and the Kruskal–Katona bound gives $c_6 <= c_5$.

Thus if $c_5 <= c_4$, the counts cannot rise after a drop at rank $4$ or $5$. If $c_5 > c_4$, a previous drop can only be $c_3 > c_4$. A counterexample therefore requires $c_3 > c_4 < c_5$. Let $fam(D) = {A in fam(B) : |A| = 2}$ be the forbidden pairs arising from degree-two vertices. By the incremental bound at $|U| = 12$ and $r = 3$, each larger neighborhood $A in fam(B) without fam(D)$ (having $s >= 3$) lowers $c_4 - c_3$ by at most $binom(9, 1) - binom(9, 0) = 8$ (at $s = 3$; at most $1$ for $s = 4$ and $0$ for $s >= 5$). Furthermore, if $c_3 (fam(D)) <= 127$, then $c_3 <= c_3 (fam(D)) <= 127$, so a drop $c_4 < c_3$ forces $c_4 <= 126$ and hence $c_5 <= c_4$ by the Kruskal–Katona ceiling above. Consequently, it suffices to verify
$ c_3 (fam(D)) <= 127 quad "or" quad c_3 (fam(D)) + 8 |fam(B) without fam(D)| <= c_4 (fam(D)). $

When at most $8$ vertices have degree $2$, we have $|fam(D)| <= 8$. Each single forbidden pair ($s = 2$) lowers $c_4 - c_3$ by at most $binom(10, 2) - binom(10, 1) = 35$, and tracking overlaps with previously added pairs gives
$ c_4 (fam(D)) - c_3 (fam(D)) >= binom(12, 4) - binom(12, 3) - 35 |fam(D)| + binom(|fam(D)|, 2) = 275 - 35 |fam(D)| + binom(|fam(D)|, 2). $
For $|fam(D)| <= 7$, this already exceeds $8(12 - |fam(D)|)$ (at $|fam(D)| = 7$, $51 > 40$). For $|fam(D)| = 8$, the baseline is $23$. If a newly added pair meets an earlier pair, the vertex of the earlier pair outside the new one accounts for nine already excluded four-sets and one already excluded three-set containing the new pair. Among extensions omitting that vertex, upward closure gives at least as many excluded four-sets as three-sets. Thus after $j$ pairs have been added, an intersection improves the baseline increment by at least $8-j$.

Eight pairs on twelve vertices cannot be disjoint. Insert two intersecting pairs first, gaining $7$. The other six cannot be pairwise disjoint and avoid the first two, since six disjoint pairs occupy all twelve vertices. Hence a third pair meets one of the first two, or two of the remaining pairs meet each other. Insert the relevant pair or pairs next to gain at least $5$ by the fourth insertion. The resulting bound is $23+7+5=35>32$.

Hence any remaining order-12 counterexample has $j in {0, 1, 2, 3}$ *junction* vertices of degree at least $3$ (so $|fam(B) without fam(D)| <= j$) and $12 - j$ vertices of degree $2$. The subgraph induced by the degree-two vertices splits into cycles of length at least $3$ and paths, including single vertices. Extend each path at both ends along its incident edges in the original graph to reach junctions. If both ends reach the same junction, the path contains at least two degree-two vertices. Orienting each path and relabeling the junctions as $0, dots, j-1$ preserves every rank count $c_r (fam(D))$. There are exactly $9$, $50$, $738$, and $7 thin 355$ valid multisets of path and cycle shapes for $j = 0, 1, 2, 3$, respectively ($8 thin 152$ in total). Packing the rank counts in base $8192$ via precomputed path and cycle tables allows Lean’s kernel to verify $c_3 (fam(D)) <= 127$ or $c_3 (fam(D)) + 8 j <= c_4 (fam(D))$ across all $8 thin 152$ cases (`SmallOrderCertificate/Enum.lean` and `SmallOrderUnimodality.lean`), completing the proof. #qed

As an independent computational cross-check, `verification/small/` also runs an exhaustive `nauty`/`geng` scan through order $11$, including all $1 thin 006 thin 992 thin 696$ isomorphism classes of order $11$ without isolated vertices. A direct order-12 skeleton enumeration checks $43 thin 428 thin 740$ cases. Neither check finds a non-unimodal graph.

= Formal verification in Lean 4 <sec-lean>

Lean 4.19.0 @Lean with Mathlib revision `c44e0c8` verifies Theorems A through D. The axiom audit of the exported theorems reports only `propext`, `Classical.choice`, and `Quot.sound`. The non-unimodality proof for $G(18000, 210, 359)$ also builds in standalone Lean. @tab-lean gives the main Lean theorem for each result; `mathlib/README.md` in the companion repository lists the supporting lemmas and build commands.

#figure(
  placement: auto,
  {
    set text(size: 9.2pt)
    set par(justify: false)
    show raw: set text(size: 7.6pt)
    table(
      columns: (0.5fr, 1.45fr, 1.65fr, 1.9fr),
      align: left,
      inset: (x: 5pt, y: 3pt),
      stroke: (x, y) => (bottom: if y == 0 { 0.7pt } else { 0.35pt + luma(205) }),
      table.header([*Result*], [*Lean module*], [*Main theorem*], [*What Lean verifies*]),
      [A], [`AnalyticCounterexample`], [`analytic_counterexample`],
      [Integer bounds for the $2^(-68)$ valley margin at the stated indices.],
      [B(i)], [`RingCounterexampleG1`, `RingCounterexampleG2`], [`ringG1_strict_bimodal`, `ringG2_strict_bimodal`],
      [Exact coefficients and strict bimodality for $G_1$ and $G_2$, with $21 thin 631$ and $24 thin 332$ adjacent comparisons.],
      [B(ii)], [`LayeredCounterexamples`], [`layered_counterexample`],
      [Graph structure, edge counts, the cyclic $32 times 32$ transfer formula, and the nine coefficients that certify the three valleys.],
      [C], [`CentralMode`, `CentralModeSharpness`], [`central_mode_of_min_degree`, `least_degree_for_central_mode`],
      [The degree bound and sharpness for all large orders, even and odd.],
      [D], [`SmallOrderUnimodality`], [`unimodal_up_to_order_twelve`],
      [Unimodality through order $12$, including a check of all $8 thin 152$ multisets of path and cycle shapes at order $12$.],
      [@sec-concluding], [`ManyPeaks`], [`exists_many_deep_valleys`],
      [$k - 1$ valleys of relative depth $rho$ for every $k >= 2$ and $rho >= 1$, at maximum degree $10 thin 887$.],
    )
  },
  caption: [Lean verification. Theorem names are in namespace `TotalDomination`; the ring, layered, and many-valley theorems are in its sub-namespaces `RingTransfer`, `LayeredCertificate`, and `ManyPeaks`.],
) <tab-lean>

For the finite certificates in Theorem B, set $B=2^(n+1)$. Every coefficient is smaller than $B$, so evaluating at $B$ encodes the coefficients as base-$B$ digits without carries. Lean proves that the packed transfer computation gives this evaluation (computing the transfer trace first at a smaller base, then widening digits via divide-and-conquer before multiplying by the free-vertex or bridge-guard factor). The final equality or guarded-difference Boolean check is submitted directly to Lean’s kernel via reflexivity (`RingKernel.lean` and `LayeredCertificate/Kernel.lean`), avoiding slow elaborator unification while keeping the kernel as the sole trusted checker.

= Concluding remarks and open questions <sec-concluding>

*Bounded degree and arbitrarily many valleys via prisms.* For bipartite $H$, Latheeshkumar (@Latheesh17, Theorem 5.2.1) proved $D_t (K_2 square H, x) = D(H, x)^2$, where $D(H,x)$ is the ordinary domination polynomial. Chalmers (@Chalmers26, Proposition 3.2) constructs connected bipartite graphs $H_T$ of maximum degree at most $10 thin 884$ with two well-separated, equal-mass phases and negligible error. Their prisms give bounded-degree counterexamples to Alikhani–Jafari. Chaining $r$ copies of $H_T$ at their protected roots and taking a single prism gives a connected bipartite graph of maximum degree at most $10 thin 887$ with total domination polynomial $D(H_T, x)^(2r)$. Chebyshev concentration gives $2r$ strict valleys for large $T$. For each integer $k >= 2$ and real $rho >= 1$, Lean verifies in `ManyPeaks.lean` that the construction gives $k - 1$ valleys between $k$ ordered coefficients. Each valley coefficient is less than $1/rho$ times both surrounding coefficients. The proof gives no explicit bound on graph order.

*Minimum counterexample order.* The $6 thin 580$-vertex graph in Theorem B(ii) and the exclusion through order $12$ in Theorem D put the minimum counterexample order in $[13, 6 thin 580]$. Finding this minimum remains open.

*Trees.* Are total domination polynomials of trees always unimodal, or even log-concave? Sharp coefficient bounds for trees were established by Hu, Shan, Wang, Wang, and Wei @HSWW16 and special tree families were studied in @Latheesh17, yet unimodality and log-concavity of $D_t (T, x)$ for general trees remain open. (For independence polynomials of trees, log-concavity fails starting at order $26$ @KL; for ordinary domination polynomials of trees, log-concavity fails as shown in @BS24 and @DHP26.) All of our explicit counterexamples contain cycles.

*Prescribed coefficient orderings.* While the prism construction above yields arbitrarily many valleys, it remains open whether total domination polynomials can realize arbitrary relative orderings of selected coefficients in the spirit of Alavi, Malde, Schwenk, and Erdős for independence sequences @AMSE.

*Code and data availability.* The standalone Lean 4 proof (`lean/`), the formalization of Theorems A–D in Lean 4.19.0 with Mathlib revision `c44e0c8` (`mathlib/`), and all independent Python, FLINT, NTT, CRT, and `nauty` verification scripts and exact certificates (`verification/`) are included in the companion release repository at #link("https://github.com/xyzzyy/total-domination-unimodality")[`https://github.com/xyzzyy/total-domination-unimodality`]. The build for `ManyPeaks.lean` requires Chalmers’s archived Lean library @ChalmersLean. Theorems A–D build independently of this archive.

*Use of AI tools.* Large language model assistants were used during this work to explore candidate graph constructions, write verification scripts, assist with the Lean 4 formalization, and edit the exposition. Lean 4 formally verifies Theorems A–D using only its standard axioms, and independent exact-arithmetic scripts cross-check the finite computations; the author takes full responsibility for the contents of this paper.

#pagebreak(weak: true)
#show bibliography: set text(size: 9.8pt)
#bibliography("refs.bib", style: "ieee")
