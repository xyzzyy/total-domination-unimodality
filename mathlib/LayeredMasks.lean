import LayeredCounting

open Finset Polynomial
open scoped BigOperators

namespace TotalDomination.LayeredCertificate

abbrev Mask := Position → Bool

/-- `true` records that the bundle is incomplete. -/
def incomplete (f : Fin 3 → Bool) : Bool :=
  !(decide (∀ r, f r = true))

noncomputable def aWeight (m : Bool) : Poly := if m then someMissing (Fin 3) else X ^ 3

theorem aWeight_choices (m : Bool) :
    (∑ f : Fin 3 → Bool, gate (incomplete f = m) (assignmentWeight f)) = aWeight m := by
  cases m
  · simpa [incomplete, aWeight] using (all_selected_weight (V := Fin 3))
  · simp [incomplete, aWeight, someMissing]

def maskEligible (w : Witness) (s t : Mask) (j : Position) (r : Fin 8) : Prop :=
  ∀ d : Direction, allowed w r d → (if d.1 then s else t) (j + d.2) = false

instance (w : Witness) (s t : Mask) (j : Position) (r : Fin 8) :
    Decidable (maskEligible w s t j r) :=
  inferInstanceAs (Decidable (∀ d : Direction, allowed w r d → _))

noncomputable def transfer (w : Witness) (s t : Mask) : Poly :=
  (∏ j, aWeight (t j)) *
    ∏ j, ∏ r, bWeight (profile w r).guards (maskEligible w s t j r)

/-- Each layer receives the preceding mask and its own mask, with wraparound. -/
noncomputable def cyclicMaskCount (w : Witness) : Poly :=
  ∑ m : Layer → Mask, ∏ i : Layer, transfer w (m (i - 1)) (m i)

private theorem row_reindex (w : Witness) (m : Layer → Mask) :
    (∏ c : Cell, aWeight (m c.1 c.2)) *
        (∏ b : B, bWeight (guardCount w b) (maskEligible w (m (b.1.1 - 1)) (m b.1.1) b.1.2 b.2)) =
      ∏ i : Layer, transfer w (m (i - 1)) (m i) := by
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [Fintype.prod_prod_type, guardCount, transfer, Finset.prod_mul_distrib]

private theorem eligible_mask (w : Witness) (f : Cell → Fin 3 → Bool) (b : B) :
    eligible w ((prodAssignments Cell (Fin 3)).symm f) b ↔
      maskEligible w
        (fun j => incomplete (f (b.1.1 - 1, j)))
        (fun j => incomplete (f (b.1.1, j))) b.1.2 b.2 := by
  simp only [eligible, maskEligible]
  apply forall_congr'
  rintro ⟨(_ | _), j⟩
  · have h : ∀ i : Layer, i - 0 = i := by decide
    simp [shift, prodAssignments, incomplete, h]
  · simp [shift, prodAssignments, incomplete]

private theorem insert_classification {F M : Type*} [Fintype F] [Fintype M]
    (classify : F → M) (v : F → M → Poly) :
    (∑ f, v f (classify f)) = ∑ m, ∑ f, gate (classify f = m) (v f m) := by
  classical
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [sum_eq_single (classify f)]
  · simp
  · intro m _ hm
    simp [Ne.symm hm]
  · simp

theorem rootLeaf_maskCount (w : Witness) :
    subsetPolynomial (LayeredTransfer.meetsBridgesAndGuards
      (coupled := coupled w) (leaves := fun _ : Guard w => 2)) = cyclicMaskCount w := by
  classical
  rw [rootLeaf_reindex]
  let mOf (f : Cell → Fin 3 → Bool) : Layer → Mask := fun i j => incomplete (f (i, j))
  let bProd (m : Layer → Mask) : Poly := ∏ b : B,
    bWeight (guardCount w b) (maskEligible w (m (b.1.1 - 1)) (m b.1.1) b.1.2 b.2)
  calc
    _ = ∑ f : Cell → Fin 3 → Bool, (∏ c, assignmentWeight (f c)) * bProd (mOf f) := by
      apply Fintype.sum_equiv (prodAssignments Cell (Fin 3))
      intro f
      obtain ⟨f, rfl⟩ := (prodAssignments Cell (Fin 3)).symm.surjective f
      rw [Equiv.apply_symm_apply, assignmentWeight_prod]
      congr 1
      apply prod_congr rfl
      intro b _
      rw [propext (eligible_mask w f b)]
    _ = ∑ m : Layer → Mask, ∑ f : Cell → Fin 3 → Bool,
        gate (mOf f = m) ((∏ c, assignmentWeight (f c)) * bProd m) :=
      insert_classification mOf (fun f m => (∏ c, assignmentWeight (f c)) * bProd m)
    _ = _ := by
      unfold cyclicMaskCount
      apply sum_congr rfl
      intro m _
      have hg (f : Cell → Fin 3 → Bool) : mOf f = m ↔ ∀ c : Cell, incomplete (f c) = m c.1 c.2 := by
        simp [mOf, funext_iff]
      have hgate (p : Prop) (u v : Poly) : gate p (u * v) = gate p u * v := by
        by_cases h : p <;> simp [gate, h]
      simp_rw [gate_congr (hg _), hgate, gate_prod_univ, ← sum_mul]
      rw [← Fintype.prod_sum (fun (c : Cell) (f : Fin 3 → Bool) =>
        gate (incomplete f = m c.1 c.2) (assignmentWeight f))]
      simp_rw [aWeight_choices]
      exact row_reindex w m

theorem totalDomPoly_eq_cyclicMaskCount (w : Witness) :
    totalDomPoly (graph w) = bridgeFactor w * cyclicMaskCount w := by
  rw [graph, LayeredTransfer.graph_factor (coupled w) (fun _ : Guard w => 2)
      (guards_pos w) (fun _ => Nat.zero_lt_succ 1),
    bridgeFactor_correct, rootLeaf_maskCount]

#print axioms graph_order
#print axioms graph_connected
#print axioms graph_colorable
#print axioms graph_no_isolated
#print axioms totalDomPoly_eq_cyclicMaskCount

end TotalDomination.LayeredCertificate
