# Alikhani–Jafari conjecture in Mathlib

This project proves that a connected bipartite graph with no isolated vertices
can have a non-unimodal total domination polynomial. This refutes
[Conjecture 2.9 of Alikhani and Jafari](https://arxiv.org/pdf/1605.02222#page=5).
It also formalizes the degree threshold for a central mode, unimodality through
order 12, explicit counterexamples of orders 6,580 to 25,423, and the
many-valley construction.

## Build

Use Lean `v4.19.0` and Mathlib revision
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. From this directory, fetch the pinned
dependencies and their compiled cache, then build the default targets.

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get
lake build
```

The cache command runs the Lean script directly and works on macOS.

## Final theorem

The declarations below are in namespace `TotalDomination`. The
coefficient counts size-`k` subsets that contain a neighbor of every vertex.
The polynomial sums these counts through the number of vertices.

```lean
noncomputable def totalDomCoeff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Finset V => (∀ v, ∃ u ∈ S, G.Adj v u) ∧ S.card = k).card

noncomputable def totalDomPoly {V : Type*} [Fintype V] (G : SimpleGraph V) : Polynomial ℕ :=
  ∑ k ∈ Finset.range (Fintype.card V + 1), Polynomial.C (totalDomCoeff G k) * Polynomial.X ^ k

theorem exists_nonunimodal_totalDomPoly :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.Colorable 2 ∧ (∀ v, ∃ u, G.Adj v u) ∧
        ¬ ∃ m : ℕ, MonotoneOn (totalDomPoly G).coeff (Set.Iic m) ∧
          AntitoneOn (totalDomPoly G).coeff (Set.Ici m)
```

The graph has 4,094,226,002 vertices. Its coefficient at index 2,050,722,001
is smaller than the coefficients at indices 2,050,344,001 and 2,051,157,001.
The proof transfers these inequalities through a bijection between finite
subsets and their Boolean membership functions. It keeps the counts symbolic.
The standalone proof in `../lean/` uses the valley index 2,050,722,001 because
the arithmetic is simplest when the offsets are exact multiples of m = 18,000.
Theorem A in the paper uses the index 2,050,725,001, which
`AnalyticCounterexample.lean` proves with the stronger 2⁻⁶⁸ margin.

The build prints the axiom dependencies of the final theorem.

```text
'TotalDomination.exists_nonunimodal_totalDomPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


## Proof coverage

The declarations below are in `TotalDomination` unless a different
namespace is given.

- Theorem A. `analytic_counterexample` gives the order,
  connectivity, bipartition, absence of isolated vertices, and the strict
  margin at indices 2,050,344,001, 2,050,725,001, and 2,051,157,001.
  It proves that multiplying the middle coefficient by `2 ^ 68` still
  gives a value below both outer coefficients. The core arithmetic proof
  is `AlikhaniJafariDisproof.manuscript_margin`. It uses exact integer
  bounds and keeps the full coefficients symbolic.
- Theorem C, sufficient degree. `central_mode_of_min_degree`
  gives the manuscript's degree condition at every order at least four.
  It proves weak increase up to `(n + 1) / 2` and weak decrease from that
  rank. `totalDomPoly_has_central_mode_of_weighted_degrees` proves the
  open-neighborhood budget, adapting the ordinary-domination degree
  criterion of Evidence Press (DOI 10.5281/zenodo.24511988) to open
  neighborhoods.
- Theorem C, sharpness. `exists_coeff_increase_after_middle` builds cyclic
  graphs for every order `n ≥ 2 ^ 640`, including odd orders. The minimum
  degree is attained and equals `floor(log₂ n + log₂ log₂ n - 3)`.
  The coefficient at the middle is strictly smaller than its successor.
  `least_degree_for_central_mode` proves that the least forcing degree is
  strictly between `log₂ n + log₂ log₂ n - 3` and
  `log₂ n + log₂ log₂ n + 2` at all sufficiently large orders.
- Small orders. `unimodal_up_to_order_twelve` (`SmallOrderUnimodality.lean`)
  excludes all graphs through order twelve, including disconnected graphs
  and graphs with isolated vertices. `SmallOrderReduction.lean` handles
  orders through eleven and order-twelve graphs with at most eight
  degree-two vertices, using the forced-vertex reduction
  (`coeff_eq_card_avoiding_neighborhoods`), Kruskal–Katona rank bounds
  (`avoidingLayer_next_le_of_small_rank`), and the incremental forbidden-set
  bound (`avoidingLayer_increment_bound`). `SmallOrderPieces.lean`,
  `SmallOrderCounts.lean`, and `SmallOrderCertificate/` decompose the
  remaining order-twelve cases (0–3 junctions, 8,152 shape multisets)
  and verify all of them in the kernel (`pairCheck_of_valid`).
- Theorem B (ring counterexamples, orders 22,601 and 25,423).
  `RingTransfer.graph_factor` (`GraphFactorizations.lean`) proves the
  hub-and-clause factorization, connectivity, bipartiteness, orders, and
  supports `[970, 22601]` and `[1091, 25423]`. `RingCounting.lean`,
  `RingStates.lean`, `RingProduct.lean`, `RingWiden.lean`, `RingDigits.lean`,
  and `RingCompare.lean` formalize the transfer-matrix trace and guarded
  adjacent-coefficient check. `RingCounterexampleG1.lean` and `RingCounterexampleG2.lean` certify
  all six turning-point coefficients, strict valleys, and strict bimodality
  across the entire support (`ringG1_certificate`,
  `ringG1_strict_bimodal`, `ringG1_strict_valley`, and the `25423`
  counterparts).
- Layered counterexamples (orders 6,580, 6,685, and 6,790).
  `LayeredTransfer.graph_factor` (`GraphFactorizations.lean`),
  `LayeredGraphs.lean`, `LayeredCertificate/Structure.lean`,
  `LayeredCounting.lean`, `LayeredMasks.lean`, and `LayeredCertificate/`
  prove the exact vertex and edge counts, connectivity, 2-colorability,
  absence of isolated vertices, and the cyclic transfer-matrix identity.
  `LayeredCertificate/Witness6580.lean`, `Witness6685.lean`,
  `Witness6790.lean`, and `LayeredCounterexamples.lean` kernel-check all nine
  exact turning-point coefficients, strict valleys, and non-unimodality
  (`coefficients_eq_certificate`, `has_strict_valley`, `graph_not_unimodal`,
  `layered_counterexample`).

- Theorem B(iii) (shared-gate counterexample, order 2,966). Not formalized.
  `../verification/shared/` checks it with two exact transfer-matrix counts
  and an independent modular audit of the edge list.
- Orders 13 and 14. `SmallOrderRankThree.lean` evaluates in the kernel the
  rank-three check `c₃(D) + 9j ≤ c₄(D)` for all 10 shape multisets with
  `j = 0` and all 76 with `j = 1` at order 13 (`rankThree0`, `rankThree1`).
  It does not prove that the packed shape counts equal the independent-set
  counts, and the rest of the order-13 and order-14 argument is in
  `../verification/small/PROOF.md` and the C verifier there.

- Many deep valleys. `ManyPeaks.exists_many_deep_valleys` gives connected bipartite
  graphs of maximum degree at most 10,887 with any prescribed number of
  high coefficients separated by valleys of any prescribed relative depth.
  The proof joins copies of Chalmers’s two-phase component, then applies
  `Prism.totalDomPoly_prism` and bounds the coefficients of the resulting
  polynomial power. `ManyPeaks.exists_bounded_degree_nonunimodal` gives the
  bounded-degree non-unimodality corollary.

Run `lake build` in this directory to compile the fast default Lake targets
(Theorems A and C, the order-11 reduction, the order-13 rank-three check,
and the transfer-matrix framework). The
heavy certificate tracks are registered as non-default Lake targets so `lake
build` stays fast:

```sh
lake build SmallOrderUnimodality   # Theorem D (all orders ≤ 12)
lake build RingCounterexampleG1          # Theorem B(i), n = 22,601
lake build RingCounterexampleG2          # Theorem B(i), n = 25,423
lake build LayeredCounterexamples   # Theorem B(ii), n = 6,580 / 6,685 / 6,790
lake build Prism              # Latheeshkumar’s prism identity (also a default target)
lake build SmallOrderRankThree   # order-13 rank-three shapes (also a default target)
```

## Certificate details

The finite certificates evaluate each graph polynomial at a large power of
two, so that its coefficients appear as base-`2^k` digits. Lean proves that
the packed computation equals this evaluation, and the kernel checks the
final Boolean comparison by reflexivity (`RingKernel.lean`,
`LayeredCertificate/Kernel.lean`, `SmallOrderCertificate/Enum.lean`). The
witness modules raise the stack limit with `-s 131072`, which the lakefile
sets.

- Ring graphs. `RingCounterexampleG1` and `RingCounterexampleG2` check the six
  turning-point coefficients and every adjacent pair on the supports
  `[970, 22601]` (21,631 pairs) and `[1091, 25423]` (24,332 pairs).
- Layered graphs. The witness modules check the nine turning-point
  coefficients; the transfer identity `totalDomPoly_eq_cyclicMaskCount` holds
  in every degree. Full-support bimodality is not claimed for these graphs.
- Order twelve. `SmallOrderCertificate/Enum.lean` checks all 8,152 multisets
  of path and cycle shapes with at most three junctions.

Build times with Lean v4.19.0 on Apple Silicon, cached Mathlib:

| Target | Time |
| --- | ---: |
| `RingCounterexampleG1` | ~270 s |
| `RingCounterexampleG2` | ~125 s |
| `LayeredCertificate.Witness6580` | ~750 s |
| `LayeredCertificate.Witness6685`, `Witness6790` | ~620 s each |
| `SmallOrderCertificate.Enum`, then `SmallOrderUnimodality` | ~80 s, ~25 s |
| `SmallOrderRankThree` | ~5 s |

The ring and layered data files are generated from the JSON certificates in
`../verification/`. Lean rechecks the generated data against the graph
definitions, so the Python generators are not trusted:

```sh
python3 RingCertificate/generate_data.py
python3 LayeredCertificate/generate_data.py
python3 LayeredCertificate/generate_groups.py
```

Every exported theorem depends only on `[propext, Classical.choice, Quot.sound]`,
with no `sorry`, no `admit`, no custom axioms, and no `native_decide`.

The standalone project checks the original non-unimodality proof. Run
`lake build` and `lean AlikhaniJafari.lean` in `../lean` to check it.

To build the many-peaks proof, fetch Logan R. Chalmers’s unmodified Lean sources from
[Zenodo](https://doi.org/10.5281/zenodo.23092986) under the
[CC BY 4.0 license](https://creativecommons.org/licenses/by/4.0/).
The fetch script verifies the pinned SHA-256 before extracting sources into
`.lake/chalmers`. You can also pass the archived ZIP as a local file.

```sh
python3 fetch_chalmers.py
lake build ManyPeaks
```

The build checks the original sources that `ManyPeaks` imports and prints
the axiom lists for the theorem and both corollaries.
