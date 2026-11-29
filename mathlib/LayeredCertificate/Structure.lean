import LayeredGraphs
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.SetTheory.Cardinal.Finite

open scoped Sym2

namespace TotalDomination.LayeredCertificate

/-- A bridge has two incident edges. A guard has one edge to its root
and one to each of its two leaves. -/
abbrev EdgeLabel (w : Witness) := (Bridge w × Bool) ⊕ (Guard w × Option (Fin 2))

private def edgeOf (w : Witness) : EdgeLabel w → (graph w).edgeSet
  | .inl (e, false) =>
    ⟨s(bridgeVertex e, aVertex e.val.1), bridge_adj_a e⟩
  | .inl (e, true) =>
    ⟨s(bridgeVertex e, bVertex e.val.2), bridge_adj_b e⟩
  | .inr (g, none) =>
    ⟨s(guardVertex g, bVertex g.1), guard_adj_b g⟩
  | .inr (g, some i) =>
    ⟨s(guardVertex g, leafVertex ⟨g, i⟩), guard_adj_leaf ⟨g, i⟩⟩

private theorem edgeOf_injective (w : Witness) : Function.Injective (edgeOf w) := by
  rintro (⟨e, _ | _⟩ | ⟨g, _ | i⟩) (⟨e', _ | _⟩ | ⟨g', _ | i'⟩) h
  all_goals
    have hh := Sym2.eq_iff.mp (congrArg Subtype.val h)
    simp_all [edgeOf, bridgeVertex, guardVertex, aVertex, bVertex, leafVertex]

private theorem edgeOf_surjective (w : Witness) : Function.Surjective (edgeOf w) := by
  rintro ⟨p, hp⟩
  induction p using Sym2.inductionOn with
  | hf v u =>
    change (graph w).Adj v u at hp
    rcases v with ((e | g) | (a | b | l)) <;>
      rcases u with ((e' | g') | (a' | b' | l')) <;>
      simp only [graph, LayeredTransfer.graph, incidenceGraph, LayeredTransfer.incident] at hp
    · exact ⟨.inl (e, false), by rcases hp with rfl; rfl⟩
    · exact ⟨.inl (e, true), by rcases hp with rfl; rfl⟩
    · exact ⟨.inr (g, none), by rcases hp with rfl; rfl⟩
    · exact ⟨.inr (l'.1, some l'.2), by rcases hp with rfl; cases l'; rfl⟩
    · exact ⟨.inl (e', false), by rcases hp with rfl; apply Subtype.ext; exact Sym2.eq_swap⟩
    · exact ⟨.inl (e', true), by rcases hp with rfl; apply Subtype.ext; exact Sym2.eq_swap⟩
    · exact ⟨.inr (g', none), by rcases hp with rfl; apply Subtype.ext; exact Sym2.eq_swap⟩
    · exact ⟨.inr (l.1, some l.2), by
        rcases hp with rfl
        cases l
        apply Subtype.ext
        exact Sym2.eq_swap⟩

def edgeCount : Witness → ℕ
  | .n6580 => 8820
  | .n6685 => 9030
  | .n6790 => 9240

theorem graph_edge_count (w : Witness) : Nat.card (graph w).edgeSet = edgeCount w := by
  rw [← Nat.card_congr (Equiv.ofBijective (edgeOf w) ⟨edgeOf_injective w, edgeOf_surjective w⟩)]
  rw [Nat.card_eq_fintype_card]
  simp only [EdgeLabel, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_option, Fintype.card_fin, card_guard]
  rw [Fintype.card_congr (bridgeEquiv w), Fintype.card_prod, card_bridgeKind]
  simp only [Fintype.card_prod, Fintype.card_fin]
  cases w <;> decide

#print axioms graph_edge_count

end TotalDomination.LayeredCertificate
