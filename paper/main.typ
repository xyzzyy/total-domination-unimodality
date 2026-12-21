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
  #text(9pt)[December 2026]
]
#v(1.0em)
#block(inset: (x: 2.2em))[
  #align(center)[*Abstract*]
  #v(0.35em)
  #set par(first-line-indent: (amount: 1.5em, all: true))
  We construct connected graphs whose total domination polynomials are not unimodal, disproving a conjecture of Alikhani and Jafari. Our analytic example has a valley coefficient less than $2^(-68)$ times each of two surrounding coefficients. Exact transfer-matrix counts give a non-bipartite counterexample on $2 thin 966$ vertices and a bipartite one on $6 thin 580$ vertices with maximum degree $25$. We prove unimodality for every graph on at most $14$ vertices. Thus the smallest counterexample has between $15$ and $2 thin 966$ vertices. For $n >= 4$, minimum degree at least $log_2 n + log_2 log_2 n + 1$ guarantees unimodality with a mode at $ceil(n/2)$. This bound is sharp up to an additive constant for a mode at that index. Lean 4 verifies the six explicit bipartite counterexamples, the degree bound and its sharpness, and unimodality through order $12$.
]

#v(1.5em)
= Introduction

Let $G$ be a finite simple graph with $n$ vertices. A subset $S subset.eq V(G)$ is a *total dominating set* if every vertex of $G$ has at least one neighbor in $S$ @HY (so a graph with an isolated vertex has no total dominating sets and its total domination polynomial is identically zero). Writing $d_t (G,k)$ for the number of total dominating sets of cardinality $k$, the *total domination polynomial* of $G$ is
$ D_t (G,x) = sum_(k=0)^n d_t (G,k) x^k. $
A sequence $(a_0, dots, a_n)$ of real numbers is *unimodal* if it is weakly increasing up to some index $m$ (called a *mode*) and weakly decreasing thereafter. Equivalently, the sequence contains no *strict valley*, meaning no triple $i < j < k$ with $a_j < min(a_i, a_k)$.

Jafari and Alikhani conjectured that the total domination polynomial of every graph is unimodal (@AJ16, Conjecture 2.9 in the 2016 arXiv version; published in 2020). In the same work they proved unimodality for complete graphs and friendship graphs and used Hall’s marriage theorem to show that $d_t (G,i) <= d_t (G,i+1)$ for all $0 <= i < n/2$ (@AJ16, Theorem 2.8 in the arXiv version). Subsequent work established unimodality for certain lollipops and firecrackers, iterated coronas, book graphs, and helms, verified unimodality computationally for all graphs of order at most $6$, and adapted a method of Beaton and Brown @BB to show that minimum degree $delta >= 2 log_2 n + 1$ guarantees unimodality with a mode at $ceil(n/2)$ (@AJ21, Theorem 3.11).

The corresponding unimodality question for ordinary (closed-neighborhood) domination polynomials, posed earlier by Alikhani and Peng @AP, has been studied extensively. Beaton and Brown proved unimodality for paths, cycles, complete multipartite graphs, and graphs with minimum degree at least $2 log_2 n$ (hence asymptotically almost all graphs), while showing that ordinary domination polynomials need not be log-concave @BB. Further unimodal families, root bounds, and partial monotonicity results were obtained by Bencs, Csikvári, and Regts @BCR, Zhang @Z, Burcroff and O’Brien @BO, and Omar @O, while Beaton and Schoonhoven @BS24 and Du, Heilman, and Panova @DHP26 constructed trees whose ordinary domination polynomials fail log-concavity (without necessarily failing unimodality). Silverman @Silverman26 refuted the Alikhani–Peng conjecture in July 2026. Chalmers @Chalmers26 and an Evidence Press preprint @EP then gave further counterexamples, with Chalmers constructing connected bounded-degree bipartite graphs having arbitrarily many deep peaks and @EP also identifying the sharp minimum-degree scale $log_2 n + log_2 log_2 n + O(1)$ for a central mode in ordinary domination.

Although total domination differs from ordinary domination because selected vertices must themselves be dominated by other selected vertices, combining the two-phase concentration estimates in Chalmers’s Proposition 3.2 @Chalmers26 with Latheeshkumar’s prism identity $D_t (K_2 square H, x) = D(H, x)^2$ for bipartite $H$ (@Latheesh17, Theorem 5.2.1) already yields an indirect existence proof of connected bounded-degree counterexamples to Alikhani–Jafari with arbitrarily many strict valleys (see @sec-concluding). In concurrent work, Schubr @Schubr26 constructed direct counterexamples: connected bipartite graphs of minimum degree $2$ on $O(p^5)$ vertices whose total and connected domination polynomials coincide and have at least $p + 1$ peak regions. The first version of this paper and @Schubr26 were posted on 25 and 29 November 2026, respectively. Here we give explicit counterexamples down to $2 thin 966$ vertices, show that the prism construction gives any number of valleys of any prescribed relative depth with maximum degree at most $10 thin 887$, determine the sharp minimum-degree scale for a central mode, and exclude counterexamples through order $14$. Lean 4 verifies Theorems A, B(i)–(ii), C, and D through order $12$; the $2 thin 966$-vertex graph and orders $13$–$14$ are checked by independent exact computations (@sec-lean).

#result("A", "Analytic counterexample")[
  The graph $G = G(18000,210,359)$ defined in @sec-construction is simple, connected, and bipartite, has no isolated vertices, and has $4 thin 094 thin 226 thin 002$ vertices. At indices $k_1 = 2 thin 050 thin 344 thin 001$, $k_2 = 2 thin 050 thin 725 thin 001$, and $k_3 = 2 thin 051 thin 157 thin 001$,
  $ d_t (G,k_2) < 2^(-68) min(d_t (G,k_1), d_t (G,k_3)). $
]

#result("B", "Smaller explicit counterexamples")[
  #set enum(numbering: "(i)")
  There exist connected graphs without isolated vertices whose total domination polynomials fail to be unimodal at much smaller orders. The graphs in (i) and (ii) are bipartite.
  + *(Hub-ring graphs, strictly bimodal.)* The graphs $G_1$ and $G_2$ on $22 thin 601$ and $25 thin 423$ vertices defined in @sec-small-ring satisfy
    $ d_t (G_1, 11 thin 843) > d_t (G_1, 11 thin 858) < d_t (G_1, 11 thin 888),
      quad d_t (G_2, 13 thin 299) > d_t (G_2, 13 thin 356) < d_t (G_2, 13 thin 380). $
    Each coefficient sequence has support $[Q+1, n]$ ($Q=969$ for $G_1$ and $Q=1090$ for $G_2$), has no equal adjacent nonzero entries, and is strictly bimodal with its only local maxima at the outer indices above.
  + *(Hub-free layered graphs, low maximum degree.)* The graphs $L_1$, $L_2$, and $L_3$ on $6 thin 580$, $6 thin 685$, and $6 thin 790$ vertices (with maximum degrees $25$, $26$, and $27$, respectively) defined in @sec-layered satisfy
    $ d_t (L_1, 4 thin 054) > d_t (L_1, 4 thin 064) < d_t (L_1, 4 thin 072), $
    $ d_t (L_2, 4 thin 105) > d_t (L_2, 4 thin 115) < d_t (L_2, 4 thin 128), $
    $ d_t (L_3, 4 thin 149) > d_t (L_3, 4 thin 175) < d_t (L_3, 4 thin 183). $
  + *(Shared-gate graph on $2 thin 966$ vertices.)* The graph $S$ defined in @sec-shared is non-bipartite, has $5 thin 629$ edges, and satisfies
    $ d_t (S, 1 thin 612) > d_t (S, 1 thin 617) < d_t (S, 1 thin 620). $
    Its coefficient sequence has support $[211, 2 thin 966]$, has no equal adjacent nonzero entries, and has its only local maxima at $1 thin 612$ and $1 thin 620$.
]

#result("C", "Minimum-degree threshold for a central mode")[
  Let $n >= 4$, $L = log_2 n$, and let $delta$ be the minimum degree of an $n$-vertex graph $G$. If $delta >= L + log_2 L + 1$, then $D_t (G,x)$ is unimodal with a mode at $ceil(n/2)$. Conversely, for every sufficiently large $n$ there exists a bipartite graph of order $n$ with minimum degree $floor(L + log_2 L - 3)$ satisfying $d_t (G, ceil(n/2) + 1) > d_t (G, ceil(n/2))$. Hence the least minimum degree guaranteeing a mode at $ceil(n/2)$ for all $n$-vertex graphs is $L + log_2 L + O(1)$.
]

Theorem C gives the minimum-degree threshold for a *central* mode up to an additive constant. Allowing a later mode halves the leading term. For both total and ordinary domination, the minimum-degree threshold for unimodality is $1/2 log_2 n + log_2 log_2 n + O(1)$ (@MacKenzie26b, Theorem 1). We apply this result in @sec-degree-unimodality.

#result("D", "Exclusion of small orders")[
  For every finite simple graph $G$ of order $n <= 14$ (including disconnected graphs and graphs with isolated vertices), the total domination polynomial $D_t (G,x)$ is unimodal. Together with Theorem B, the minimum order of a non-unimodal total domination polynomial lies in $[15, 2 thin 966]$, and the minimum order of a bipartite counterexample lies in $[15, 6 thin 580]$.
]

= Hub-ring construction <sec-construction>

Let $m,p >= 1$, $1 <= w <= m$, $d >= 0$, and $q_0, dots, q_(m-1) >= 0$ be integers with $Q = sum_(i=0)^(m-1) q_i >= 1$, and set $bold(q) = (q_0, dots, q_(m-1))$ and $P = m p$. We define a graph $G = G_(w,d)(m,p; bold(q))$, with block indices taken modulo $m$, on the following disjoint vertex sets:

- a *hub* $h$ and a pendant *leaf* $ell$ adjacent only to $h$;
- *variable vertices* $A_(i,a)$, $B_(i,b)$, and $Z_(i,b,e)$ for $i in ZZ_m$, $0 <= a < p$, $0 <= b < q_i$, and $0 <= e < d$, each adjacent to $h$;
- *private clause vertices* $z_(i,b,e)$ adjacent to $B_(i,b)$ and $Z_(i,b,e)$ for each $(i,b,e)$;
- *coupling clause vertices* $c_(i,b,s,a)$ adjacent to $B_(i,b)$ and $A_(i-s,a)$ for each $(i,b,a)$ and $0 <= s < w$.

No other vertices or edges are present. Denote the set of variable vertices by #Vvar, and call the leaf together with all clause vertices the *free vertices*. There are $|Vvar| = P + (1+d)Q$ variable vertices and $Q(d + w p)$ clause vertices, so setting $C = 1 + Q(d + w p)$ for the number of free vertices gives
$ |V(G)| = 1 + C + P + (1+d)Q, quad |E(G)| = 1 + P + (1+d)Q + 2Q(d + w p). $

#figure(
  image("construction.svg", width: 91%),
  caption: [Clause vertices incident to a single variable vertex $B_(i,b)$ in $G(m,2,q)$. The variable vertices $A_(i-s,a)$ belong to blocks $i-2$, $i-1$, and $i$.],
) <fig-construction>

For the analytic proof in Section 3 we specialize to the uniform case $w=3$, $d=1$, and $q_i = q >= 1$ for all $i$, writing $G(m,p,q) = G_(3,1)(m,p;(q,dots,q))$ for $m >= 3$. In this case we abbreviate $Z_(i,b,0)$ and $z_(i,b,0)$ to $Z_(i,b)$ and $z_(i,b)$, so that $Q = m q$ and $C = 1 + m q + 3 m p q$.

When $w = m$ (full coupling across all blocks) and $d = 1$, the bipartite constraint graph whose edges are the neighborhoods of clause vertices is the two-phase construction of Bhattacharyya and Kahn (@BK13, Section 2), where valid variable subsets correspond to vertex covers (complements of independent sets). The hub and leaf translate vertex-cover constraints into total domination. With fixed block sizes and window width $w$, the number of clause vertices grows linearly in $m$. Section 3 shows that the valley survives the free-vertex factor $(1+x)^C$ at the chosen parameters.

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

For the left coefficient, set $k_1 = 1 + Q + floor(N_1 / 2)$. Because the central binomial coefficient is a maximum among the $N_1 + 1$ terms summing to $2^(N_1)$, restricting to $fam(I)$ gives
$ d_t (G,k_1) >= binom(N_1, floor(N_1/2)) >= B_1 := 2^(N_1)/(N_1 + 1). $

For the right coefficient, set $k_3 = 1 + P + Q + floor(C/2) + Q/3$. Let $a_j = binom(Q,j) 2^(Q-j)$ for $0 <= j <= Q$. Since $a_(j+1)/a_j = (Q-j)/(2(j+1))$, the sequence $(a_j)$ increases up to $j = Q/3$ and decreases thereafter, so $a_(Q/3)$ is a maximum among the $Q+1$ terms summing to $3^Q$. Retaining only the single convolution term $(floor(C/2), Q/3)$ from $fam(I I)$ gives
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
  caption: [Logarithmic forms of the lower bounds $B_1, B_3$ and upper bounds for $U_1, U_2, U_3$, together with their offsets from $N_1$ rounded to three decimal places. Here $t = 2676/2675$ and $(alpha, beta) = (2374, 2375)$.],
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

Lean verifies the same margin at these indices by a separate integer argument (@sec-lean).

== Intuition: why two competing phases produce a valley

Families $fam(I)$ and $fam(I I)$ have total masses $2^C 2^(P+Q)$ and $2^C 3^Q$; choosing $p/q = 210/359 approx lg_2(3/2)$ balances them to within $0.001538$ bits per block (about $27.7$ bits across the ring). Conditioned on $fam(I)$ or $fam(I I)$, the cardinality of a random total dominating set is distributed as $1 + Q + "Bin"(N_1, 1/2)$ or $1 + P + Q + "Bin"(C, 1/2) + "Bin"(Q, 1/3)$ (independent summands). Their means lie $P/2 - Q/6 = 813 thin 000$ apart—about $25.4$ standard deviations ($approx 31 thin 960$)—while mixed words are suppressed. In the relaxed transfer matrix $W$ of @lem-mixed, which drops the constraint from $tau_(j+2)$ to give an upper bound, each $(0,1)$ domain wall has weight $W_(0,1) = 2^(-p) W_(0,0)$. The coarse bounds in @tab-margins spend most of the vertex budget overcoming the smoothing factor $(1+x)^C$ analytically; exact transfer matrices shrink the required order by nearly six orders of magnitude.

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
  image("valley_plot.svg", width: 100%),
  caption: [Exact total domination coefficients near the valleys of $G_1$ (left) and $G_2$ (right), normalized by the valley value $d_t (G, k_2)$. Note the different vertical scales.],
) <fig-valleys>

The two FLINT recurrences in `graph_exact.py` compute the full polynomials, and Lean verifies the six displayed coefficients and all $21 thin 631$ and $24 thin 332$ adjacent comparisons on the respective supports (@sec-lean). The script `audit_ntt.py` checks the six coefficients modulo two primes. The independent script `independent_check.py` reconstructs those integers using the Chinese remainder theorem.

== Hub-free layered counterexamples with private leaves <sec-layered>

Eliminating the global hub $h$ reduces the order by more than a factor of three while keeping the maximum degree small. We arrange $7$ cyclic layers (indexed by $ZZ_7$) of $5$ cyclic cells (indexed by $ZZ_5$), placing $3$ roots of type $A$ and $8$ roots of type $B$ in each cell. Each $B$ root is assigned a *profile* specifying:
- a nonempty set of *cell offsets* in $ZZ_5$ within the current layer and within the previous layer; for every listed offset $delta$ and every $A$ root in the corresponding cell, we insert a distinct degree-two *bridge* vertex adjacent to that $B$ root and that $A$ root;
- a count $g in {4, 5}$ of *guard* vertices adjacent to the $B$ root, with two private degree-one *leaves* attached to each guard.

@tab-profiles gives the eight $B$-root profiles per cell for each graph.

#figure(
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

On the $W$-side, call the $3$-element $A$-bundle in a cell *full* if all three of its $A$ roots lie in $S$, and record the incomplete bundles of layer $ell in ZZ_7$ by a $5$-bit mask $sigma_ell in {0,1}^5$. Each full $A$-bundle contributes $x^3$ and each incomplete bundle contributes $(1+x)^3 - x^3$. A $B$ root is forced into $S$ whenever any of its coupled $A$-bundles (in layer $ell$ or $ell - 1$) is incomplete (so that the bridges connecting it to missing $A$ roots remain dominated). A selected $B$ root with $g$ guards leaves all $2g$ leaves unconstrained, contributing $x(1+x)^(2g)$; an omitted $B$ root forces at least one of each guard's two leaves into $S$, contributing $((1+x)^2 - 1)^g$. The $32 times 32$ matrix $T_r (x)$ has the previous layer’s mask as its row and the current layer’s mask as its column. The entry multiplies the current layer’s $A$-bundle weights by the weights for its $B$ roots and their leaves. An optional $B$ root contributes the sum of its selected and omitted weights. The trace closes the transition from layer $6$ to layer $0$, giving
$ F_W (x) = tr(T_r (x)^7). $

#figure(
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
  image("layered_valleys.svg", width: 100%),
  caption: [Exact total domination coefficients near the strict valleys of $L_1$, $L_2$, and $L_3$, normalized by each graph's valley value $d_t (L_r, j)$. Green markers indicate the surrounding peaks and red markers indicate the valleys.],
) <fig-layered-valleys>

An independent backward recurrence starting from the $B$-root omission masks matches $tr(T_r (x)^7)$ identically across every degree in `verification/layered/certify_mixed_trim.py`, and Lean 4 kernel-verifies the exact polynomial factorization, graph structure, and all nine displayed coefficients in `LayeredCounterexamples.lean` (@sec-lean).

== A smaller non-bipartite counterexample <sec-shared>

The graph $S$ of Theorem B(iii) combines the hub of @sec-construction with the bridges of @sec-layered. It replaces the guards and their leaves by four-cycles whose requirements are shared by two $B$ roots. There are $6$ cyclic layers (indexed by $ZZ_6$) of $5$ cyclic cells (indexed by $ZZ_5$). Each cell contains $3$ roots of type $A$, $7$ roots of type $B$ (labeled $0, dots, 6$), and $8$ four-cycles. The graph has the following vertices and edges:
- a hub $h$ adjacent to a leaf $ell$ and to all $90$ $A$ roots and $210$ $B$ roots;
- *bridges*: as in @sec-layered, each $B$ root has a set of cell offsets in its own layer and in the previous layer, and for every listed offset and every $A$ root in the corresponding cell there is a degree-two bridge vertex adjacent to that $B$ root and that $A$ root;
- *four-cycles*: each four-cycle has two *sides*, $P = {p_1, p_2}$ and $R = {r_1, r_2}$, with the four edges $p_i r_k$. Each of its vertices has one further neighbor, a $B$ root of the same cell. For a side $P$, write $beta(P)$ for the set of $B$ roots adjacent to the opposite side $R$.

@tab-shared lists the offsets. The two gates $(beta(P), beta(R))$ of the eight four-cycles in every cell are
$ ({0,1},{0,3}), quad ({0,3},{2,3}), quad ({4},{0,4}), quad ({1,5},{2,5}), \
  ({2,5},{3,5}), quad ({4,5},{4,5}), quad ({0,6},{0,6}), quad ({2,6},{4,6}). $
When a gate has two roots, the two vertices of the opposite side are joined to different roots. When it has one root, both are joined to that root. All cells use the offsets in the second column of @tab-shared except cells $1$, $2$, and $3$ of layer $0$. In these cells, the changes in the third column remove two bundles of three bridges in total. Without these changes, the same construction gives a graph on $2 thin 972$ vertices whose coefficient sequence has a strict valley at $(1 thin 614, 1 thin 619, 1 thin 624)$.

#figure(
  table(
    columns: (auto, auto, auto),
    align: (center, center, left),
    inset: (x: 7pt, y: 3.5pt),
    stroke: (x, y) => (bottom: if y == 0 { 0.7pt } else { 0.35pt + luma(205) }),
    table.header([*$B$ root*], [*Offsets (current; previous)*], [*Changes in layer $0$*]),
    [$0$], [$1$; $1$], [],
    [$1$], [$3, 4$; $0, 3$], [],
    [$2$], [$1, 3$; $0$], [cell $3$: $1, 3$; $4$],
    [$3$], [$0, 3$; $3$], [cell $3$: $0$; $3$],
    [$4$], [$1, 2$; none], [cell $2$: $1, 4$; none \ cell $3$: $2$; $1$],
    [$5$], [$4$; $1$], [],
    [$6$], [$4$; $2, 3$], [cell $1$: $4$; $3$],
  ),
  caption: [Cell offsets of the bridges at the seven $B$ roots of each cell of $S$, in the current layer and the previous layer. Offsets are added modulo $5$ to the cell index of the $B$ root.],
) <tab-shared>

The graph $S$ has $2 + 90 + 210 + 1 thin 704 + 960 = 2 thin 966$ vertices, counting the hub and leaf, the roots, the bridges, and the four-cycle vertices. It has $301 + 3 thin 408 + 1 thin 920 = 5 thin 629$ edges, counting the edges at the hub, at the bridges, and at the four-cycles. The hub has maximum degree $301$. The graph is connected because the hub is adjacent to every root and every other vertex is adjacent to a root or to the hub. It is not bipartite: in the first four-cycle of a cell, $B$ root $0$ is adjacent to a vertex of each side, and these two vertices are adjacent.

#env("Lemma", title: [Total dominating sets of $S$])[
  A set $T subset.eq V(S)$ is a total dominating set if and only if $h in T$, each bridge has a neighbor in $T$, and $T inter P != emptyset$ for every side $P$ of a four-cycle with $beta(P) subset.eq.not T$. The leaf and the bridges may be chosen freely.
] <lem-shared>

#proof The leaf forces $h$ into $T$, and $h$ dominates $ell$ and every root. A bridge is dominated exactly when one of its two roots lies in $T$, and since there are bridges, such a root dominates $h$. A vertex $r_k$ of side $R$ is dominated by its $B$ root or by a vertex of $P$. Taking both vertices of $R$, the condition is that $P$ meets $T$ unless every root in $beta(P)$ lies in $T$. No vertex needs the leaf or a bridge as its only selected neighbor. #qed

By @lem-shared, each side $P$ contributes $(1+x)^2$ when $beta(P) subset.eq T$ and $(1+x)^2 - 1$ otherwise. The constraint on $P$ depends only on the selected roots. A side therefore charges the factor $(1+x)^2 - 1$ as soon as one root of $beta(P)$ is omitted. When $beta(P)$ has two roots, omitting the second costs nothing more at that side. This sharing is the difference from @sec-layered, where each omitted $B$ root pays for its own guards.

As in @sec-layered, record the incomplete $A$-bundles of layer $ell$ by a mask $sigma_ell in {0,1}^5$. A $B$ root is forced into $T$ when one of its bundles is incomplete. Given the masks of layers $ell - 1$ and $ell$, the entry of the $32 times 32$ matrix $M_ell (x)$ sums $x^(|Y|)$ times the four-cycle factors over the sets $Y$ of $B$ roots of layer $ell$ that contain every forced root, and multiplies by the $A$-bundle weights of layer $ell$. All layers except layer $0$ have the same matrix $M(x)$, and $M_0 (x)$ differs from it. The $1 thin 704$ bridges and the leaf are free, so
$ D_t (S, x) = x (1+x)^(1705) tr(M_0 (x) M(x)^5). $

Two exact FLINT @FLINT transfer computations—one from the parameters and one recovering the hub, bridges, and four-cycles directly from the edge list—agree in every degree and match direct subset counts on four smaller instances of orders $18$–$22$. An independent edge-list audit (`verification/shared/audit_independent.py`) removes the forced hub and uses variable elimination to evaluate $D_t (S, x)$ at three random points modulo each of four primes. All $12$ evaluations agree with the transfer polynomial. The turning-point coefficients at $(1 thin 612, 1 thin 617, 1 thin 620)$ have $828$ decimal digits, with peak-to-valley ratios $d_t (S, 1 thin 612) / d_t (S, 1 thin 617) approx 1.000099$ and $d_t (S, 1 thin 620) / d_t (S, 1 thin 617) approx 1.000033$.

All counterexamples in Theorems A and B also fail to be log-concave (and hence fail to be real-rooted by Newton’s inequalities): every superset of a total dominating set is again a total dominating set, so the nonzero coefficients of $D_t (G,x)$ have contiguous support, and any nonnegative log-concave sequence with contiguous support is unimodal.

= Minimum-degree threshold for a central mode <sec-degree>

Alikhani and Jafari showed that $delta >= 2 log_2 n + 1$ gives unimodality with a mode at $ceil(n/2)$ (@AJ21, Theorem 3.11). Theorem C lowers this sufficient condition to $delta >= log_2 n + log_2 log_2 n + 1$, and its sharpness part shows that the new bound is optimal up to an additive constant for a mode at $ceil(n/2)$. If a later mode is allowed, the threshold for unimodality drops further to $1/2 log_2 n + log_2 log_2 n + O(1)$ (@MacKenzie26b, Theorem 1; see @sec-degree-unimodality).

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

== Central mode versus unimodality <sec-degree-unimodality>

For all sufficiently large $n$, the graphs in the sharpness construction of Theorem C have unimodal total domination polynomials. Every mode lies strictly to the right of $ceil(n/2)$. Indeed, their minimum degree satisfies
$ floor(L + log_2 L - 3) >= ceil(L/2 + log_2 L + 12), $
where $L = log_2 n$. The right-hand side suffices for unimodality (@MacKenzie26b, Theorem 1). Theorem C gives a strict increase from $ceil(n/2)$ to the next rank.

To see how the upper bound allows a later mode, choose a total dominating $k$-set uniformly at random. Let $B$ count its vertices whose deletion destroys total domination, and let $b_k = bb(E)_k [B]$. Under the degree bound above, for all sufficiently large $n$ and $ceil(n/2) <= k <= ceil(3n/4)$, we have $bb(E)_k [B^2] <= n/8$. This bound implies $b_(k+1) - b_k < 1$ for consecutive ranks in this range (@MacKenzie26b, Lemma 4.3 and proof of Theorem 4). Counting one-vertex extensions gives
$ (k+1-b_(k+1)) d_(k+1) = (n-k) d_k. $
Thus $d_(k+1) - d_k$ has the sign of $b_(k+1) - (2k+1-n)$. This expression strictly decreases with $k$, so a decrease cannot precede an increase. Below this range the coefficients are nondecreasing by inclusion, and above it the repair bound gives a nonincreasing tail.

For both polynomials, connected split and connected bipartite graphs give matching lower bounds up to an additive constant for every sufficiently large order. Both classes also contain explicit counterexamples of minimum degrees $3$, $5$, $10$, and $12$ (@MacKenzie26b, Theorems 2 and 5).

= Exclusion of small orders <sec-small>

We prove Theorem D by counting complements of total dominating sets. A subset $S subset.eq V(G)$ of size $n - r$ is total dominating if and only if its complement $T = V(G) without S$ of size $r$ contains no open neighborhood $N(v)$. Setting $F$ to be the set of *forced vertices* (vertices $u$ such that $N(w) = {u}$ for some leaf $w$), every valid complement must avoid $F$, so $d_t (G, n - r)$ equals the number $c_r$ of $r$-subsets of $U = V(G) without F$ avoiding the family $fam(B)$ of open neighborhoods disjoint from $F$. Each forced vertex accounts for a distinct singleton neighborhood discarded when forming $fam(B)$. Thus $|fam(B)| <= |U|$, and if $G$ has no isolated vertices, every remaining neighborhood has size at least $2$. The complement counts reverse the coefficient sequence, which preserves unimodality.

== Orders at most 12

#proof If $G$ has an isolated vertex, $D_t (G,x) = 0$ is trivially unimodal; assume therefore that $delta(G) >= 1$. Write $c_r (fam(F))$ for the number of $r$-subsets of $U$ avoiding every set in a family $fam(F)$, and abbreviate $c_r = c_r (fam(B))$. Since the avoiding family is downward closed, double-counting inclusions between consecutive ranks gives $(r+1) c_(r+1) <= (|U| - r) c_r$, so $c_(r+1) <= c_r$ for all $r >= floor(abs(U)/2)$. A failure of unimodality requires a strict decrease followed by a later strict increase. Both comparisons must precede the weakly decreasing tail.

Two elementary bounds govern these low-rank differences:
+ *Kruskal–Katona rank ceiling.* Because the avoiding family is downward closed, if $c_r <= binom(2r + 1, r)$, then the Kruskal–Katona shadow bound forces $c_(r+1) <= c_r$ (comparing with an initial segment of colex order, since $binom(t, r+1) <= binom(t, r)$ for all $t <= 2r + 1$). In particular, at $r = 4$ any avoiding family with $c_4 <= binom(9, 4) = 126$ satisfies $c_5 <= c_4$ and cannot form a valley at rank $4$.
+ *Incremental forbidden-set loss.* Suppose a single forbidden set $A subset.eq U$ of size $s$ is adjoined to a family $fam(F)$. Partitioning the $r$-subsets of $U$ that contain $A$ into those avoiding $fam(F)$ (count $R_r$) and those already containing some member of $fam(F)$ (count $B_r$), the family of sets counted by $B_r$ (viewed inside $U without A$) is upward closed. Whenever $r + 1 - s <= |U| - r$, double-counting inclusions gives $B_(r+1) >= B_r$, whence
  $ R_(r+1) - R_r = (binom(|U|-s, r+1-s) - B_(r+1)) - (binom(|U|-s, r-s) - B_r) <= binom(|U|-s, r+1-s) - binom(|U|-s, r-s). $
  Thus adjoining $A$ lowers $c_(r+1) - c_r$ by at most $binom(|U|-s, r+1-s) - binom(|U|-s, r-s)$.

Let $q = |U| <= 11$. Once a count reaches or falls below its Kruskal–Katona ceiling, all later counts are nonincreasing, since the ceilings increase with rank. A drop from $c_1$ to $c_2$ gives $c_2 < q <= 11$. For $q <= 9$, a drop from $c_2$ to $c_3$ gives $c_3 < binom(9, 2) = 36$. Both drops therefore rule out a later rise. For $q in {10, 11}$, the incremental bound gives $c_3 - c_2 >= binom(q, 3) - binom(q, 2) - q(q-3) >= 0$. If $q = 10$, then $c_4 < c_3$ implies $c_4 < binom(10, 3) = 120$, below the ceiling $126$.

It remains to consider $q = 11$ and $c_4 < c_3$. Keep only the inclusion-minimal forbidden sets. Let $p$ and $t$ count the pairs and triples among them. The incremental bound gives
$ 165 < 27p + 7t + (11 - p - t), $
so either $p >= 6$ or $p = 5$ and $t >= 5$. Each pair excludes nine three-sets, and two distinct pairs exclude at most one in common. Six pairs therefore exclude at least $6 dot 9 - binom(6, 2) = 39$ three-sets. Five pairs and five minimal triples exclude at least $5 dot 9 - binom(5, 2) + 5 = 40$. In either case $c_4 < c_3 <= 165 - 39 = 126$, so $c_5 <= c_4$. Since the nonincreasing tail begins at rank $5$ or earlier, this proves unimodality for $q <= 11$.

At $n = 12$, a counterexample must have $F = emptyset$ and $|U| = 12$. With no isolated vertices and no forced vertices, its minimum degree is at least $2$. The incremental bound gives $c_0 <= c_1 <= c_2 <= c_3$, and the counts are weakly decreasing from $c_6$ onward. We show that $c_5 <= c_4$ implies $c_6 <= c_5$.

If a forbidden pair is present, it excludes $binom(10,2) = 45$ four-sets, so $c_4 <= 450$. Otherwise, let $t$ be the number of forbidden triples. At rank $4$, the incremental bound gives $c_5 - c_4 >= 297 - 7 |fam(B)| - 20t$. Since $|fam(B)| <= 12$ and $c_5 <= c_4$, there are at least five forbidden triples. Each lies in nine four-sets, and two distinct triples lie together in at most one four-set. Five triples therefore exclude at least $45 - 10 = 35$ four-sets, so $c_4 <= 460$. In both cases $c_5 <= c_4 <= binom(11,5) = 462$, and the Kruskal–Katona bound gives $c_6 <= c_5$.

Thus if $c_5 <= c_4$, the counts cannot rise after a drop at rank $4$ or $5$. If $c_5 > c_4$, a previous drop can only be $c_3 > c_4$. A counterexample therefore requires $c_3 > c_4 < c_5$. Let $fam(D) = {A in fam(B) : |A| = 2}$ be the forbidden pairs arising from degree-two vertices. By the incremental bound at $|U| = 12$ and $r = 3$, each larger neighborhood $A in fam(B) without fam(D)$ (having $s >= 3$) lowers $c_4 - c_3$ by at most $binom(9, 1) - binom(9, 0) = 8$ (at $s = 3$; at most $1$ for $s = 4$ and $0$ for $s >= 5$). Furthermore, if $c_3 (fam(D)) <= 127$, then $c_3 <= c_3 (fam(D)) <= 127$, so a drop $c_4 < c_3$ forces $c_4 <= 126$ and hence $c_5 <= c_4$ by the Kruskal–Katona ceiling above. Consequently, it suffices to verify
$ c_3 (fam(D)) <= 127 quad "or" quad c_3 (fam(D)) + 8 |fam(B) without fam(D)| <= c_4 (fam(D)). $

When at most $8$ vertices have degree $2$, we have $|fam(D)| <= 8$. Each single forbidden pair ($s = 2$) lowers $c_4 - c_3$ by at most $binom(10, 2) - binom(10, 1) = 35$, and tracking overlaps with previously added pairs gives
$ c_4 (fam(D)) - c_3 (fam(D)) >= binom(12, 4) - binom(12, 3) - 35 |fam(D)| + binom(|fam(D)|, 2) = 275 - 35 |fam(D)| + binom(|fam(D)|, 2). $
For $|fam(D)| <= 7$, this already exceeds $8(12 - |fam(D)|)$ (at $|fam(D)| = 7$, $51 > 40$). For $|fam(D)| = 8$, the baseline is $23$. If a newly added pair meets an earlier pair, the vertex of the earlier pair outside the new one accounts for nine already excluded four-sets and one already excluded three-set containing the new pair. Among extensions omitting that vertex, upward closure gives at least as many excluded four-sets as three-sets. Thus after $j$ pairs have been added, an intersection improves the baseline increment by at least $8-j$.

Eight pairs on twelve vertices cannot be disjoint. Insert two intersecting pairs first, gaining $7$. The other six cannot be pairwise disjoint and avoid the first two, since six disjoint pairs occupy all twelve vertices. Hence a third pair meets one of the first two, or two of the remaining pairs meet each other. Insert the relevant pair or pairs next to gain at least $5$ by the fourth insertion. The resulting bound is $23+7+5=35>32$.

Hence any remaining order-12 counterexample has $j in {0, 1, 2, 3}$ *junction* vertices of degree at least $3$ (so $|fam(B) without fam(D)| <= j$) and $12 - j$ vertices of degree $2$. The subgraph induced by the degree-two vertices splits into cycles of length at least $3$ and paths, including single vertices. Extend each path at both ends along its incident edges in the original graph to reach junctions. If both ends reach the same junction, the path contains at least two degree-two vertices. Orienting each path and relabeling the junctions as $0, dots, j-1$ preserves every rank count $c_r (fam(D))$. There are exactly $9$, $50$, $738$, and $7 thin 355$ valid multisets of path and cycle shapes for $j = 0, 1, 2, 3$, respectively ($8 thin 152$ in total). Packing the rank counts in base $8192$ via precomputed path and cycle tables allows Lean’s kernel to verify $c_3 (fam(D)) <= 127$ or $c_3 (fam(D)) + 8 j <= c_4 (fam(D))$ across all $8 thin 152$ cases (`SmallOrderCertificate/Enum.lean` and `SmallOrderUnimodality.lean`). This completes the proof for orders at most $12$. #qed

As an independent computational cross-check, `verification/small/` also runs an exhaustive `nauty`/`geng` scan through order $11$, including all $1 thin 006 thin 992 thin 696$ isomorphism classes of order $11$ without isolated vertices. A direct order-12 skeleton enumeration checks $43 thin 428 thin 740$ cases. Neither check finds a non-unimodal graph.

== Orders 13 and 14 <sec-small-13>

Extending the complement reduction to orders $13$ and $14$ adds two bounds and an exact branch-and-bound search over edges between junctions (`verification/small/PROOF.md` and `verifier.c`). Write $q = |U|$ and $p = |fam(D)|$. Call $N(v)$ the *row* of $v$; a row is *retained* if it avoids $F$ (and *discarded* otherwise), and $v$ is *active* if its row is retained. Every vertex of $U$ that is not an active degree-two vertex is a *junction*, and $j$ counts the junctions. Set $w_s (q, r) = binom(q-s, r+1-s) - binom(q-s, r-s)$ for the incremental loss of one forbidden $s$-set at rank $r$. The prefix $c_0 <= dots.c <= c_3$ is always nondecreasing, and Kruskal–Katona gives a nonincreasing tail starting at $c_6$ for $q = 13$ and at $c_7$ for $q = 14$.

- *Overlapping pairs:* Inserting forbidden pairs sequentially, a new pair's rank-$3$ loss falls short of $w_2 (q, 3)$ by $k$ if it is disjoint from the $k$ earlier pairs and by at least $q - 4$ if it meets one, yielding
  $ c_4 - c_3 >= binom(q, 4) - binom(q, 3) - w_2 (q, 3) p + sum_(k=0)^(p-1) min(k, q - 4) - (q - 4)(q - p). $
- *Rank-four budget:* Since $c_5 <= binom(11, 5) = 462$ rules out a rise by Kruskal–Katona, a valley starting at rank $4$ requires $c_4 >= 464$. Each added forbidden set of size $s >= 3$ removing $R_4$ four-sets and $R_5$ five-sets satisfies $R_5 - R_4 <= (q - 10) R_4 + 5$ for $q in {13, 14}$. Summing from current counts $(a, b) = (c_4, c_5)$ with $h$ remaining rows gives a pruning budget: a completion with $c_4 >= 464$ and $c_5 < c_4$ requires $b - a < (q - 10)(a - 464) + 5 h$.

At $n = 13$ ($F = emptyset$, $q = 13$), the overlap bound is at least $7$ for $p <= 10$, but it equals $-19$ at $p = 11$. A better insertion order recovers this deficit. Let the *pair graph* be the graph on $U$ whose edges are the forbidden pairs. If a new pair meets one of the $k$ earlier pairs, its rank-$3$ loss falls short of $w_2 (13, 3)$ by at least $q - 4 = 9$ rather than $min(k, 9)$, so the bound improves by $9 - k$. If a component of the pair graph has at least four edges, insert four edges of a connected subgraph first, one edge at a time, to gain $8 + 7 + 6 = 21$. Otherwise every component has at most three edges. Eleven edges in components with at most two edges need at least $17$ vertices, and one three-edge component with eight single-edge components needs at least $19$. Hence some component has three edges and another has at least two. Inserting the three connected edges and then two adjacent edges of the other component gains $8 + 7 + 5 = 20$. Either way $c_4 - c_3 >= -19 + 20 = 1$. A drop at rank $3$ therefore needs $p >= 12$, so $j <= 1$. The $10$ shapes with $j = 0$ and the $76$ shapes with $j = 1$ all satisfy $c_4 (fam(D)) - c_3 (fam(D)) >= 9 j$ (verified independently in Lean's kernel in `SmallOrderRankThree.lean`), and each larger forbidden set lowers this difference by at most $w_3 (13, 3) = 9$. At rank $4$, row-cap and score bounds (`PROOF.md`, *Order 13, from rank four to rank five*) eliminate $p >= 4$ and $p <= 2$, leaving only $p = 3$, $j in {9, 10}$, which the junction-edge search eliminates in $2 thin 690$ nodes; thus any drop from rank $4$ to rank $5$ forces $c_5 <= 462$ and a nonincreasing tail. For forced vertices at order $13$, $|F| >= 2$ gives $q <= 11$, covered by the order-12 proof, while $|F| = 1$ ($q = 12$) reduces to the $8 thin 152$ ordinary order-12 shapes and $65 thin 042$ marked checks with one extra pair.

At $n = 14$ ($F = emptyset$, $q = 14$), the overlap bound plus $13$ cycle multisets rule out rank $3$; at rank $4$, the edge search ($54 thin 147$ nodes from $1 thin 925$ starting shapes) yields $1 thin 733$ completions with $c_5 > 462$, all confirmed to satisfy $c_5 >= c_6 >= c_7$ by direct counting.

A valley $c_5 > c_6 < c_7$ requires $c_6 > binom(13, 6) = 1 thin 716$ by Kruskal–Katona. Hence $c_5 >= 1 thin 718$, so the forbidden sets exclude at most $binom(14, 5) - 1 thin 718 = 284$ five-sets. Two distinct forbidden pairs would exclude at least $2 dot 220 - 55 = 385$.

Discard redundant forbidden sets and let $t$ count the remaining triples. Suppose there is exactly one forbidden pair. The drop $c_5 > c_6$ requires $275 + 110t + 35(13-t) > 1 thin 001$ by the incremental bound, so $t >= 4$. Each triple excludes at least $binom(11, 2) - 10 = 45$ five-sets that avoid the pair. Two triples share at most ten five-sets. The pair and any two triples therefore exclude at least $220 + 2 dot 45 - 10 = 300$, again too many.

With no forbidden pair, the drop requires $110t + 35(14-t) > 1 thin 001$, so there are at least seven forbidden triples. For each new triple, every newly excluded six-set contains three newly excluded five-sets that contain the triple. Each such five-set has at most nine extensions, so $3 R_6 <= 9 R_5$. Thus the triples reduce $c_6 - c_5$ by at most $2 dot 284$ in total. At most seven other forbidden sets remain, each with loss at most $35$. The combined loss is at most $813 < 1 thin 001 = binom(14, 6) - binom(14, 5)$, a contradiction.

At $n = 14$ with forced vertices, $|F| >= 3$ gives $q <= 11$. An isolated edge component multiplies the polynomial by $x^2$ and can be removed, so every forced vertex has degree at least two. Every neighbor of a forced vertex has a discarded row and is a junction. If $|F| = 2$, then $q = 12$ and the order-12 bounds cover $p <= 8$. If the two forced vertices are adjacent, their rows are also discarded and the ordinary shape check applies. Otherwise each contributes a pair or a larger row. The order-13 forced checks cover the cases in which at most one of them adds a new pair. If both add new pairs and $p >= 9$, at least seven active vertices have degree two, so $j <= 5$, and all $1 thin 253 thin 877$ double-marked cases pass.

If $F = {f}$, then $q = 13$ and $|fam(B)| <= 14 - deg(f) <= 12$. At rank $3$, the order-13 argument covers $p <= 11$. If $p = 12$, every row is a pair and $deg(f) = 2$, so the two neighbors of $f$ are junctions that form a marked pair; all $278$ such marks on $1 thin 258$ shapes give $c_4 >= c_3$. At rank $4$, there are at most $12 - p$ larger rows. The order-13 arguments cover $p >= 4$ and $p <= 1$. For $p = 2$, the pair gap $c_5 (fam(D)) - c_4 (fam(D))$ is $360$ for disjoint pairs and $387$ for intersecting pairs, and ten larger rows lower it by at most $10 dot 35 = 350 < 360$, so it stays positive in both cases. For $p = 3$, the pair gap is $266$ for disjoint pairs and at least $292$ otherwise. A triple lowers it by at most $32$, and a larger row by at most $8$. Since $8 dot 32 < 266$, $9 dot 32 < 292$, and $8 dot 32 + 8 < 266$, the only candidate has three disjoint pairs and nine forbidden triples. Then $|fam(B)| = 12$, so $deg(f) = 2$ and $N(f) = {ell, a}$ for a leaf $ell$. The other two pairs are the neighborhoods of two vertices $u, v$ of degree two, and the nine remaining active vertices have degree three.

Let $S_0$ be the six pair endpoints. A triple $T$ with $k = |T inter S_0|$ that contains no pair has $10 - k$ permissible one-vertex extensions, and $3 - k$ of their two-vertex extensions contain a pair. Its loss is therefore at most $binom(10-k, 2) - (3-k) - (10-k)$ if all these one-vertex extensions are valid, and at most $binom(9-k, 2) - (9-k)$ otherwise. For $k = 0, 1, 2, 3$ the larger bound is $32$, $25$, $19$, and $14$, respectively, which is at most $32 - 6k$. A triple that contains a pair has no effect, so every triple loses at most $32 - 6k$. If $u$ and $v$ are adjacent, their other neighbors $x != y$ have degree three and lie in $S_0$, and the rows of $x$ and $y$ contain $u$ and $v$, respectively. If $u$ and $v$ are nonadjacent, their four neighbors are distinct, have degree three, and lie in $S_0$. In both cases each of these neighbors of $u$ or $v$ has exactly one neighbor in ${u, v}$, none in ${f, ell}$, and at most one equal to $a$, so it lies in the row of some vertex of degree three. The nine triples therefore meet $S_0$ at least four times in total, and their combined loss is at most $9 dot 32 - 4 dot 6 = 264 < 266$. Hence $c_5 >= c_4$, and the order-13 tail argument applies.

The unforced C runs finish in $0.05$ s at order $13$ and $5$ s at order $14$, pass under AddressSanitizer and UndefinedBehaviorSanitizer, agree with direct subset counts on all graphs of order at most $8$, and match an independent Python shape count. This completes the proof of Theorem D. #qed

#pagebreak(weak: true)
= Formal verification in Lean 4 <sec-lean>

Lean 4.19.0 @Lean with Mathlib revision `c44e0c8` verifies Theorems A, B(i)–(ii), C, D through order $12$, and the bounded-degree construction of @sec-concluding, using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The non-unimodality proof for $G(18000, 210, 359)$ also builds in standalone Lean. @tab-lean summarizes the coverage, including the parts verified by exact computation outside Lean; `mathlib/README.md` lists all build commands.

#figure(
  {
    set text(size: 9.2pt)
    set par(justify: false)
    show raw: set text(size: 7.6pt)
    table(
      columns: (0.95fr, 1.4fr, 1.85fr, 1.6fr),
      align: left,
      inset: (x: 5pt, y: 3pt),
      stroke: (x, y) => (bottom: if y == 0 { 0.7pt } else { 0.35pt + luma(205) }),
      table.header([*Result*], [*Lean module*], [*Main theorem*], [*Verification scope*]),
      [A], [`AnalyticCounterexample`], [`analytic_counterexample`],
      [Integer bounds for the $2^(-68)$ valley margin at the stated indices.],
      [B(i)], [`RingCounterexampleG1`, `RingCounterexampleG2`], [`ringG1_certificate`, `ringG2_certificate`],
      [Exact coefficients and strict bimodality for $G_1$ and $G_2$ ($21 thin 631$ and $24 thin 332$ adjacent comparisons).],
      [B(ii)], [`LayeredCounterexamples`], [`layered_counterexample`],
      [Graph structure, edge counts, cyclic $32 times 32$ transfer formula, and the nine valley coefficients.],
      [B(iii)], [None], [None],
      [Not in Lean. Verified by two exact FLINT transfer counts and a modular edge-list audit.],
      [C], [`CentralMode`, `CentralModeSharpness`], [`central_mode_of_min_degree`, `least_degree_for_central_mode`],
      [Degree bound and sharpness for all large orders, even and odd.],
      [D ($n <= 12$)], [`SmallOrderUnimodality`], [`unimodal_up_to_order_twelve`],
      [Unimodality through order $12$, including kernel check of all $8 thin 152$ order-12 shape multisets.],
      [D ($n = 13, 14$)], [`SmallOrderRankThree`], [`rankThree0`, `rankThree1`],
      [Kernel evaluation of the $86$ order-13 rank-three shape checks; remaining cases use `verifier.c`.],
      [@sec-concluding], [`ManyPeaks`], [`exists_many_deep_valleys`],
      [$k - 1$ valleys of relative depth at least $rho$ for $k >= 2$ and $rho >= 1$, with maximum degree at most $10 thin 887$.],
    )
  },
  caption: [Lean verification map. Theorem names are in namespace `TotalDomination`; the ring, layered, order-13, and many-valley theorems live in sub-namespaces `RingTransfer`, `LayeredCertificate`, `OrderThirteen`, and `ManyPeaks`.],
) <tab-lean>

For the large finite certificates in Theorem B(i)–(ii), Lean encodes the coefficients of $D_t (G, x)$ as base-$2^(n+1)$ digits without carries, proves that a divide-and-conquer base-widening evaluator computes this packed integer, and submits the final Boolean equality or guarded-difference check directly to Lean’s kernel via reflexivity (`RingKernel.lean`, `LayeredCertificate/Kernel.lean`).

#pagebreak(weak: true)
= Concluding remarks and open questions <sec-concluding>

*Bounded degree and arbitrarily many valleys via prisms.* For bipartite $H$, Latheeshkumar (@Latheesh17, Theorem 5.2.1) proved $D_t (K_2 square H, x) = D(H, x)^2$, where $D(H,x)$ is the ordinary domination polynomial. Chalmers (@Chalmers26, Proposition 3.2) constructs connected bipartite graphs $H_T$ of maximum degree at most $10 thin 884$ with two well-separated, equal-mass phases and negligible error. Chaining $r$ copies of $H_T$ at their protected roots and taking a single prism gives a connected bipartite graph of maximum degree at most $10 thin 887$ with total domination polynomial $D(H_T, x)^(2r)$.

For fixed $r$, the binomial expansion of the two main phases gives $2r+1$ terms with equally spaced means. Each term retains a positive share of the total mass as $T$ grows. Its variance is negligible compared with the squared spacing. Take intervals of width one third of the spacing around the means and around the midpoints between them. By Chebyshev’s inequality, each interval around a mean captures almost all the mass of its term. The intervening intervals carry a vanishing share. Comparing the average coefficients in these intervals gives at least $2r$ strict valleys for large $T$.

For every integer $k >= 2$ and real $rho >= 1$, some graph in this family has $k$ coefficients in increasing order of index with a valley of relative depth at least $rho$ between each consecutive pair. For each such pair $a_i, a_ell$, some $j$ with $i < j < ell$ satisfies $rho a_j < min(a_i, a_ell)$. Lean verifies this statement in `ManyPeaks.lean`. The proof gives no explicit bound on graph order.

Schubr @Schubr26 gives explicit graphs with many peaks by a different route: connected bipartite graphs of minimum degree $2$ on $O(p^5)$ vertices with $D_t = D_c$, where $D_c$ is the connected domination polynomial, and at least $p + 1$ peak regions. Section 4 of @Schubr26 also observes that the certificate and proof of @EP transfer to total domination, giving a $317 thin 440$-vertex bipartite counterexample and, for $K$ peaks, connected bipartite graphs of order $O(K^2 log^2 K)$ and maximum degree $O(log K)$. The prism family above instead keeps the maximum degree at most $10 thin 887$ for every number of valleys and every prescribed relative depth $rho$. For ordinary domination, @BoundedDeg26 studies how many peaks a bounded-degree domination polynomial can have.

The prism identity also gives examples near the minimum-degree threshold for unimodality. For every sufficiently large even $n$, there is a connected bipartite prism of order $n$ and minimum degree $1/2 log_2 n + log_2 log_2 n + O(1)$ whose total domination polynomial has two separated strict valleys (@MacKenzie26b, Theorem 8).

*Minimum counterexample order.* Theorem B(iii) ($n = 2 thin 966$) and Theorem D ($n <= 14$) place the minimum counterexample order in $[15, 2 thin 966]$—and in $[15, 6 thin 580]$ for bipartite graphs. Finding either minimum remains open.

*Trees.* Is the total domination polynomial of every tree unimodal? All counterexamples in this paper contain cycles. Hu, Shan, Wang, Wang, and Wei @HSWW16 proved sharp coefficient bounds for trees, and Latheeshkumar @Latheesh17 studied several families of trees.

*Prescribed coefficient orderings.* While the prism construction yields arbitrarily many valleys, it remains open whether total domination polynomials can realize arbitrary relative orderings of selected coefficients in the spirit of Alavi, Malde, Schwenk, and Erdős @AMSE.

*Code and data availability.* The standalone Lean 4 proof (`lean/`), the Lean 4.19.0 / Mathlib `c44e0c8` development (`mathlib/`), and all independent Python, FLINT, NTT, CRT, C, and `nauty` verification programs and certificates (`verification/`) are available at #link("https://github.com/xyzzyy/total-domination-unimodality")[`https://github.com/xyzzyy/total-domination-unimodality`]. Building `ManyPeaks.lean` requires Chalmers’s archived Lean library @ChalmersLean; all other modules build independently.

*Use of AI tools.* Large language model assistants were used to explore candidate graph constructions, write verification scripts, assist with Lean formalization, and edit the exposition. Lean 4 and independent exact-arithmetic programs verify the results as summarized in @tab-lean; the author takes full responsibility for this paper.

#pagebreak(weak: true)
#show bibliography: set text(size: 9.2pt)
#bibliography("refs.bib", style: "ieee")
