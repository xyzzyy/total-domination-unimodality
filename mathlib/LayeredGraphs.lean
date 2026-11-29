import GraphFactorizations
import Mathlib.Algebra.BigOperators.Fin

open Finset Polynomial
open scoped BigOperators

namespace TotalDomination.LayeredCertificate

abbrev Layer := Fin 7
abbrev Position := Fin 5
abbrev Cell := Layer × Position
abbrev A := Cell × Fin 3
abbrev B := Cell × Fin 8
abbrev Direction := Bool × Position

/-- `true` specifies the previous layer. Offsets are cyclic within each layer. -/
def shift (c : Cell) (d : Direction) : Cell :=
  (c.1 - (if d.1 then 1 else 0), c.2 + d.2)

def unshift (c : Cell) (d : Direction) : Cell :=
  (c.1 + (if d.1 then 1 else 0), c.2 - d.2)

theorem unshift_shift (c : Cell) (d : Direction) : unshift (shift c d) d = c := by
  have h : ∀ (c : Cell) (d : Direction), unshift (shift c d) d = c := by decide
  exact h c d

theorem shift_unshift (c : Cell) (d : Direction) : shift (unshift c d) d = c := by
  have h : ∀ (c : Cell) (d : Direction), shift (unshift c d) d = c := by decide
  exact h c d

/-- Root profiles in the order used in each candidate file. -/
inductive Witness where
  | n6580 | n6685 | n6790
  deriving DecidableEq

instance : Fintype Witness where
  elems := {.n6580, .n6685, .n6790}
  complete w := by cases w <;> simp

structure Profile where
  previous : List Position
  current : List Position
  guards : ℕ

def profile (w : Witness) (r : Fin 8) : Profile :=
  match w with
  | .n6580 =>
    if r < 2 then ⟨[0, 1], [0, 2], 5⟩
    else if r = 2 then ⟨[0, 1], [0], 4⟩
    else if r = 3 then ⟨[0], [2], 4⟩
    else if r = 4 then ⟨[0], [0, 2], 4⟩
    else ⟨[1], [0, 2], 4⟩
  | .n6685 =>
    if r < 2 then ⟨[0, 1], [0, 2], 5⟩
    else if r = 7 then ⟨[0], [0, 2], 4⟩
    else ⟨[1], [0, 2], 4⟩
  | .n6790 =>
    if r < 2 then ⟨[1], [0, 2], 5⟩
    else if r < 5 then ⟨[0], [0, 2], 4⟩
    else ⟨[0, 1], [0, 2], 4⟩

def allowed (w : Witness) (r : Fin 8) (d : Direction) : Prop :=
  d.2 ∈ if d.1 then (profile w r).previous else (profile w r).current

instance (w : Witness) (r : Fin 8) (d : Direction) : Decidable (allowed w r d) :=
  inferInstanceAs (Decidable (_ ∈ _))

/-- The displacement of the A cell from the B cell, if they are in adjacent layers. -/
def direction (a b : Cell) : Direction := (a.1 != b.1, a.2 - b.2)

theorem direction_shift (b : Cell) (d : Direction) : direction (shift b d) b = d := by
  have h : ∀ (b : Cell) (d : Direction), direction (shift b d) b = d := by decide
  exact h b d

def coupled (w : Witness) (a : A) (b : B) : Prop :=
  shift b.1 (direction a.1 b.1) = a.1 ∧ allowed w b.2 (direction a.1 b.1)

instance (w : Witness) (a : A) (b : B) : Decidable (coupled w a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem coupled_shift (w : Witness) (b : B) (d : Direction) (r : Fin 3)
    (h : allowed w b.2 d) : coupled w (shift b.1 d, r) b := by
  simpa [coupled, direction_shift] using h

def guardCount (w : Witness) (b : B) : ℕ := (profile w b.2).guards

theorem guards_pos (w : Witness) (b : B) : 0 < guardCount w b := by
  have h : ∀ (w : Witness) (r : Fin 8), 0 < (profile w r).guards := by decide
  exact h w b.2

abbrev Guard (w : Witness) := LayeredTransfer.Guard (guardCount w)
abbrev Leaf (w : Witness) := LayeredTransfer.Leaf (fun _ : Guard w => 2)
abbrev Bridge (w : Witness) := LayeredTransfer.Bridge (coupled w)
abbrev Vertex (w : Witness) := (Bridge w ⊕ Guard w) ⊕ (A ⊕ B ⊕ Leaf w)

def graph (w : Witness) : SimpleGraph (Vertex w) :=
  LayeredTransfer.graph (coupled w) (fun _ : Guard w => 2)

theorem graph_colorable (w : Witness) : (graph w).Colorable 2 :=
  incidenceGraph_colorable _

abbrev BridgeKind (w : Witness) := {rd : Fin 8 × Direction // allowed w rd.1 rd.2}

/-- Each A root has one incident bridge for each root profile and allowed offset. -/
def bridgeEquiv (w : Witness) : Bridge w ≃ A × BridgeKind w where
  toFun e := (e.val.1, ⟨(e.val.2.2, direction e.val.1.1 e.val.2.1), e.property.2⟩)
  invFun := fun (a, ⟨(r, d), h⟩) =>
    ⟨(a, (unshift a.1 d, r)), by
      have hs := shift_unshift a.1 d
      have hc := coupled_shift w (unshift a.1 d, r) d a.2 h
      rwa [show (shift (unshift a.1 d, r).1 d, a.2) = a from Prod.ext hs rfl] at hc⟩
  left_inv e := by
    apply Subtype.ext
    change (e.val.1, (unshift e.val.1.1 (direction e.val.1.1 e.val.2.1), e.val.2.2)) = e.val
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact (congrArg (fun c => unshift c _) e.property.1).symm.trans (unshift_shift _ _)
  right_inv := by
    rintro ⟨a, ⟨⟨r, d⟩, h⟩⟩
    refine Prod.ext rfl ?_
    apply Subtype.ext
    change (r, direction a.1 (unshift a.1 d)) = (r, d)
    refine Prod.ext rfl ?_
    exact (congrArg (fun c => direction c (unshift a.1 d)) (shift_unshift a.1 d)).symm.trans
      (direction_shift (unshift a.1 d) d)

def bridgeKinds (w : Witness) : ℕ := match w with
  | .n6580 => 25 | .n6685 => 26 | .n6790 => 27

theorem card_bridgeKind (w : Witness) : Fintype.card (BridgeKind w) = bridgeKinds w := by
  cases w <;> decide

def guards (w : Witness) : ℕ := match w with
  | .n6580 | .n6685 | .n6790 => 1190

theorem card_guard (w : Witness) : Fintype.card (Guard w) = guards w := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  change (∑ b : Cell × Fin 8, (profile w b.2).guards) = _
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
  cases w <;> decide

def order (w : Witness) : ℕ := match w with
  | .n6580 => 6580 | .n6685 => 6685 | .n6790 => 6790

theorem graph_order (w : Witness) : Fintype.card (Vertex w) = order w := by
  have hLeaf : Fintype.card (Leaf w) = guards w * 2 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, sum_const, card_univ, card_guard, nsmul_eq_mul, Nat.cast_id]
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_congr (bridgeEquiv w), Fintype.card_prod, card_bridgeKind, card_guard, hLeaf]
  simp only [Fintype.card_prod, Fintype.card_fin]
  cases w <;> decide

def aVertex {w : Witness} (a : A) : Vertex w := .inr (.inl a)
def bVertex {w : Witness} (b : B) : Vertex w := .inr (.inr (.inl b))
def bridgeVertex {w : Witness} (e : Bridge w) : Vertex w := .inl (.inl e)
def guardVertex {w : Witness} (g : Guard w) : Vertex w := .inl (.inr g)
def leafVertex {w : Witness} (l : Leaf w) : Vertex w := .inr (.inr (.inr l))

theorem bridge_adj_a {w : Witness} (e : Bridge w) :
    (graph w).Adj (bridgeVertex e) (aVertex e.val.1) := rfl

theorem bridge_adj_b {w : Witness} (e : Bridge w) :
    (graph w).Adj (bridgeVertex e) (bVertex e.val.2) := rfl

theorem guard_adj_b {w : Witness} (g : Guard w) :
    (graph w).Adj (guardVertex g) (bVertex g.1) := rfl

theorem guard_adj_leaf {w : Witness} (l : Leaf w) :
    (graph w).Adj (guardVertex l.1) (leafVertex l) := rfl

theorem reachable_ab {w : Witness} {a : A} {b : B} (h : coupled w a b) :
    (graph w).Reachable (aVertex a) (bVertex b) :=
  (bridge_adj_a ⟨(a, b), h⟩).symm.reachable.trans (bridge_adj_b ⟨(a, b), h⟩).reachable

def connectingRoot : Witness → Fin 8
  | .n6580 | .n6685 => 0
  | .n6790 => 5

theorem root_now (w : Witness) : allowed w (connectingRoot w) (false, 0) := by cases w <;> decide
theorem root_next (w : Witness) : allowed w (connectingRoot w) (false, 2) := by cases w <;> decide
theorem root_prev (w : Witness) : allowed w (connectingRoot w) (true, 0) := by cases w <;> decide

@[simp] theorem shift_zero (c : Cell) : shift c (false, 0) = c := by
  have h : ∀ c : Cell, shift c (false, 0) = c := by decide
  exact h c

theorem aRoot_reachable (w : Witness) (c : Cell) (r : Fin 3) :
    (graph w).Reachable (aVertex (c, 0)) (aVertex (c, r)) := by
  simpa only [shift_zero] using
    (reachable_ab (coupled_shift w (c, connectingRoot w) (false, 0) 0 (root_now w))).trans
      (reachable_ab (coupled_shift w (c, connectingRoot w) (false, 0) r (root_now w))).symm

theorem aCell_step (w : Witness) (c : Cell) (d : Direction)
    (h : allowed w (connectingRoot w) d) :
    (graph w).Reachable (aVertex (c, 0)) (aVertex (shift c d, 0)) := by
  simpa only [shift_zero] using
    (reachable_ab (coupled_shift w (c, connectingRoot w) (false, 0) 0 (root_now w))).trans
      (reachable_ab (coupled_shift w (c, connectingRoot w) d 0 h)).symm

private def stepCell (c : Cell) (d : Direction) : ℕ → Cell
  | 0 => c
  | n + 1 => shift (stepCell c d n) d

private theorem stepCell_reachable (w : Witness) (c : Cell) (d : Direction)
    (h : allowed w (connectingRoot w) d) (n : ℕ) :
    (graph w).Reachable (aVertex (c, 0)) (aVertex (stepCell c d n, 0)) := by
  induction n with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ n ih => exact ih.trans (aCell_step w _ d h)

theorem aCell_reachable (w : Witness) (c : Cell) :
    (graph w).Reachable (aVertex ((0, 0), 0)) (aVertex (c, 0)) := by
  have h : ∀ c : Cell, ∃ (n : Fin 7) (k : Fin 5),
    stepCell (stepCell (0, 0) (true, 0) n.val) (false, 2) k.val = c := by decide
  obtain ⟨n, k, hk⟩ := h c
  rw [← hk]
  exact (stepCell_reachable w (0, 0) (true, 0) (root_prev w) n.val).trans
    (stepCell_reachable w _ (false, 2) (root_next w) k.val)

theorem bRoot_reachable (w : Witness) (b : B) :
    (graph w).Reachable (aVertex ((0, 0), 0)) (bVertex b) := by
  have h : ∀ (w : Witness) (r : Fin 8), ∃ j : Position, allowed w r (false, j) := by decide
  obtain ⟨j, hj⟩ := h w b.2
  exact (aCell_reachable w (shift b.1 (false, j))).trans
    (reachable_ab (coupled_shift w b (false, j) 0 hj))

theorem graph_connected (w : Witness) : (graph w).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨aVertex ((0, 0), 0), ?_⟩
  rintro ((e | g) | a | b | l)
  · exact (bRoot_reachable w e.val.2).trans (bridge_adj_b e).symm.reachable
  · exact (bRoot_reachable w g.1).trans (guard_adj_b g).symm.reachable
  · exact (aCell_reachable w a.1).trans (aRoot_reachable w a.1 a.2)
  · exact bRoot_reachable w b
  · exact ((bRoot_reachable w l.1.1).trans (guard_adj_b l.1).symm.reachable).trans
      (guard_adj_leaf l).reachable

theorem graph_no_isolated (w : Witness) : ∀ v : Vertex w, ∃ u, (graph w).Adj v u := by
  rintro ((e | g) | a | b | l)
  · exact ⟨_, bridge_adj_b e⟩
  · exact ⟨_, guard_adj_b g⟩
  · let d : Direction := (false, 0)
    let b : B := (a.1, connectingRoot w)
    have h : coupled w a b := by
      have he : (shift b.1 d, a.2) = a := by simp [b, d]
      exact he ▸ coupled_shift w b d a.2 (root_now w)
    exact ⟨_, (bridge_adj_a ⟨(a, b), h⟩).symm⟩
  · exact ⟨_, (guard_adj_b ⟨b, ⟨0, guards_pos w b⟩⟩).symm⟩
  · exact ⟨_, (guard_adj_leaf l).symm⟩

end TotalDomination.LayeredCertificate
