import Lake
open Lake DSL

package «alikhani-jafari-mathlib»

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "c44e0c8ee63ca166450922a373c7409c5d26b00b"

lean_lib AJ

@[default_target]
lean_lib TotalDomination

lean_lib CentralModeBudget

@[default_target]
lean_lib CentralMode

@[default_target]
lean_lib AnalyticCounterexample

@[default_target]
lean_lib SmallOrderReduction

lean_lib CentralModeShifts

@[default_target]
lean_lib CentralModeSharpness

@[default_target]
lean_lib GraphFactorizations

-- Latheeshkumar prism identity D_t(K₂ □ H) = D(H)² for bipartite H
@[default_target]
lean_lib Prism

-- Order 13, rank three: kernel evaluation of the 86 shape checks
@[default_target]
lean_lib SmallOrderRankThree

-- Theorem D (order-12 certificate track; run `lake build SmallOrderUnimodality`)
lean_lib SmallOrderPieces
lean_lib SmallOrderCounts
lean_lib SmallOrderCertificate where
  moreLeanArgs := #["-s", "131072"]
lean_lib SmallOrderUnimodality where
  moreLeanArgs := #["-s", "131072"]

-- Theorem B(i) (ring-graph certificate track; run `lake build RingCounterexampleG1 RingCounterexampleG2`)
lean_lib RingCounting
lean_lib RingStates
lean_lib RingProduct
lean_lib RingDigits
lean_lib RingBalanced
lean_lib RingData
lean_lib RingWitness
lean_lib RingTable
lean_lib RingWiden
lean_lib RingCompare
lean_lib RingKernel
lean_lib RingNatTrace
lean_lib RingCounterexampleG1 where
  moreLeanArgs := #["-s", "131072"]
lean_lib RingCounterexampleG2 where
  moreLeanArgs := #["-s", "131072"]

-- Theorem B(ii) (layered-graph certificate track; run `lake build LayeredCounterexamples`)
lean_lib LayeredGraphs
lean_lib LayeredCounting
lean_lib LayeredMasks
lean_lib LayeredCertificate where
  moreLeanArgs := #["-s", "131072"]
lean_lib LayeredCounterexamples where
  moreLeanArgs := #["-s", "131072"]

-- Optional archived dependency. See README.md for the source fetch command.
lean_lib Domination where
  srcDir := ".lake/chalmers"

lean_lib ManyPeaks
