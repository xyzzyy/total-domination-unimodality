import LayeredCertificate.Choices

open Finset Polynomial
open scoped BigOperators

namespace TotalDomination.LayeredCertificate

noncomputable def someSelected (V : Type*) [Fintype V] [DecidableEq V] : Poly :=
  ∑ f : V → Bool, gate (∃ v, f v = true) (assignmentWeight f)

noncomputable def someMissing (V : Type*) [Fintype V] [DecidableEq V] : Poly :=
  ∑ f : V → Bool, gate (¬ ∀ v, f v = true) (assignmentWeight f)

theorem someSelected_add_one (V : Type*) [Fintype V] [DecidableEq V] :
    someSelected V + 1 = (1 + X) ^ Fintype.card V := some_selected_add_one

theorem someMissing_add_full (V : Type*) [Fintype V] [DecidableEq V] :
    someMissing V + X ^ Fintype.card V = (1 + X) ^ Fintype.card V := by
  rw [← all_selected_weight (V := V), ← sum_bitWeight (V := V), add_comm]
  exact sum_gate_compl (fun f : V → Bool => ∀ v, f v = true) assignmentWeight

noncomputable def bridgeFactor (w : Witness) : Poly :=
  X ^ guards w * someSelected (BridgeKind w) ^ 105

theorem bridgeFactor_correct (w : Witness) :
    subsetPolynomial (LayeredTransfer.includesGuardsAndBridges
      (coupled := coupled w) (guards := guardCount w)) = bridgeFactor w := by
  classical
  rw [subsetPolynomial_assignments]
  let e := sumAssignments (Bridge w) (Guard w)
  let k := (bridgeEquiv w).arrowCongr (Equiv.refl Bool)
  let r := (prodAssignments A (BridgeKind w))
  let ek := e.trans ((k.trans r).prodCongr (Equiv.refl (Guard w → Bool)))
  calc
    _ = ∑ p : (A → BridgeKind w → Bool) × (Guard w → Bool),
      gate ((∀ g, p.2 g = true) ∧ (∀ a, ∃ d, p.1 a d = true))
        (assignmentWeight p.2 * ∏ a, assignmentWeight (p.1 a)) := by
      apply Fintype.sum_equiv ek
      intro f
      obtain ⟨⟨s, g⟩, rfl⟩ := ek.symm.surjective f
      rw [Equiv.apply_symm_apply]
      let s' := (prodAssignments A (BridgeKind w)).symm s
      change gate (LayeredTransfer.includesGuardsAndBridges
          ((assignmentEquiv _).symm (Sum.elim (s' ∘ bridgeEquiv w) g)))
            (assignmentWeight (Sum.elim (s' ∘ bridgeEquiv w) g)) = _
      rw [assignmentWeight_sum, assignmentWeight_equiv, assignmentWeight_prod, mul_comm]
      apply gate_congr
      simp only [LayeredTransfer.includesGuardsAndBridges, mem_assignmentEquiv_symm, Sum.elim_inr,
        Sum.elim_inl, Function.comp_apply]
      apply and_congr_right
      intro _
      apply forall_congr'
      intro a
      constructor
      · rintro ⟨e, he, h⟩
        exact ⟨(bridgeEquiv w e).2, by simpa only [s', prodAssignments, bridgeEquiv,
          Equiv.coe_fn_mk, h] using he⟩
      · rintro ⟨d, hd⟩
        refine ⟨(bridgeEquiv w).symm (a, d), ?_, ?_⟩
        · simpa only [Equiv.apply_symm_apply] using hd
        · exact congrArg Prod.fst ((bridgeEquiv w).apply_symm_apply (a, d))
    _ = _ := by
      simp only [gate_mul, gate_prod_univ]
      rw [Fintype.sum_prod_type]
      simp_rw [← sum_mul, all_selected_weight, card_guard, ← mul_sum]
      rw [← Fintype.prod_sum (fun (_ : A) (f : BridgeKind w → Bool) =>
        gate (∃ d, f d = true) (assignmentWeight f))]
      simp [bridgeFactor, someSelected]

/-- A B root can be omitted exactly when every neighboring A root belongs to the set. -/
def eligible (w : Witness) (f : A → Bool) (b : B) : Prop :=
  ∀ d : Direction, allowed w b.2 d → ∀ r : Fin 3, f (shift b.1 d, r) = true

theorem eligible_iff (w : Witness) (f : A → Bool) (b : B) :
    eligible w f b ↔ ∀ a : A, coupled w a b → f a = true := by
  constructor
  · intro h a ha
    simpa only [ha.1] using h _ ha.2 a.2
  · intro h d hd r
    exact h _ (coupled_shift w b d r hd)

noncomputable def selectedB (g : ℕ) : Poly := X * (1 + X) ^ (2 * g)
noncomputable def omittedB (g : ℕ) : Poly := someSelected (Fin 2) ^ g

noncomputable def bWeight (g : ℕ) (p : Prop) : Poly := selectedB g + gate p (omittedB g)

private theorem bLocal (g : ℕ) (p : Prop) :
    (∑ t : Bool × (Fin g → Fin 2 → Bool),
      gate ((p ∨ t.1 = true) ∧ (∀ j, t.1 = true ∨ ∃ i, t.2 j i = true))
        (bitWeight t.1 * ∏ j, assignmentWeight (t.2 j))) = bWeight g p := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Bool.false_eq_true, or_false, false_or, true_or, or_true, bitWeight, if_false,
    if_true, forall_const, gate_mul, gate_prod_univ, one_mul, gate_true trivial]
  have h (v : Fin g → Fin 2 → Bool) :
      gate (p ∧ ∀ j, ∃ i, v j i = true) (∏ j, assignmentWeight (v j)) =
        gate p 1 * ∏ j, gate (∃ i, v j i = true) (assignmentWeight (v j)) := by
    rw [← gate_prod_univ, ← gate_mul, one_mul]
  simp_rw [h, ← mul_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin g) (f : Fin 2 → Bool) =>
    gate (∃ i, f i = true) (assignmentWeight f))]
  rw [← Fintype.prod_sum (fun (_ : Fin g) (f : Fin 2 → Bool) => assignmentWeight f)]
  simp only [sum_bitWeight, Fintype.card_fin, prod_const, card_univ, ← pow_mul]
  by_cases hp : p <;>
    simp [bWeight, selectedB, omittedB, someSelected, hp, add_comm]

theorem rootLeaf_reindex (w : Witness) :
    subsetPolynomial (LayeredTransfer.meetsBridgesAndGuards
      (coupled := coupled w) (leaves := fun _ : Guard w => 2)) =
    ∑ f : A → Bool, assignmentWeight f * ∏ b : B, bWeight (guardCount w b) (eligible w f b) := by
  classical
  rw [subsetPolynomial_assignments]
  let reindex : (A ⊕ B ⊕ Leaf w → Bool) ≃
      ((A → Bool) × ((b : B) → Bool × (Fin (guardCount w b) → Fin 2 → Bool))) :=
    { toFun := fun f => (fun a => f (.inl a), fun b =>
        (f (.inr (.inl b)), fun j i => f (.inr (.inr ⟨⟨b, j⟩, i⟩))))
      invFun := fun (a, b) => Sum.elim a (Sum.elim (fun i => (b i).1)
        (fun v => (b v.1.1).2 v.1.2 v.2))
      left_inv := by intro f; funext v; rcases v with (a | b | l) <;> rfl
      right_inv := by rintro ⟨a, b⟩; rfl }
  let localTerm (f : A → Bool) (b : B) (t : Bool × (Fin (guardCount w b) → Fin 2 → Bool)) :=
    gate ((eligible w f b ∨ t.1 = true) ∧ (∀ j, t.1 = true ∨ ∃ i, t.2 j i = true))
      (bitWeight t.1 * ∏ j, assignmentWeight (t.2 j))
  calc
    _ = ∑ q : (A → Bool) × ((b : B) → Bool × (Fin (guardCount w b) → Fin 2 → Bool)),
        assignmentWeight q.1 * ∏ b, localTerm q.1 b (q.2 b) := by
      apply Fintype.sum_equiv reindex
      intro f
      obtain ⟨⟨a, b⟩, rfl⟩ := reindex.symm.surjective f
      rw [Equiv.apply_symm_apply]
      let l : Leaf w → Bool := fun v => (b v.1.1).2 v.1.2 v.2
      change gate (LayeredTransfer.meetsBridgesAndGuards
        (coupled := coupled w) (leaves := fun _ : Guard w => 2)
        ((assignmentEquiv _).symm (Sum.elim a (Sum.elim (fun i => (b i).1) l))))
        (assignmentWeight (Sum.elim a (Sum.elim (fun i => (b i).1) l))) = _
      have hWeight : assignmentWeight l = ∏ i, ∏ j, assignmentWeight ((b i).2 j) := by
        change assignmentWeight ((sigmaAssignments _).symm
          (fun (g : Guard w) => (b g.1).2 g.2)) = _
        rw [assignmentWeight_sigma, ← univ_sigma_univ, Finset.prod_sigma]
      have hPredicate :
          LayeredTransfer.meetsBridgesAndGuards
            (coupled := coupled w) (leaves := fun _ : Guard w => 2)
            ((assignmentEquiv _).symm (Sum.elim a (Sum.elim (fun i => (b i).1) l))) ↔
          ∀ i, (eligible w a i ∨ (b i).1 = true) ∧
            (∀ j, (b i).1 = true ∨ ∃ k, (b i).2 j k = true) := by
        simp only [LayeredTransfer.meetsBridgesAndGuards, mem_assignmentEquiv_symm,
          Sum.elim_inl, Sum.elim_inr, l, forall_and]
        constructor
        · rintro ⟨h, g⟩
          refine ⟨fun i => ?_, fun i j => g ⟨i, j⟩⟩
          by_cases hi : (b i).1 = true
          · exact Or.inr hi
          · exact Or.inl ((eligible_iff w a i).mpr
              (fun x hx => (h ⟨(x, i), hx⟩).resolve_right hi))
        · rintro ⟨h, g⟩
          exact ⟨fun e => (h e.val.2).imp_left
            (fun he => (eligible_iff w a e.val.2).mp he e.val.1 e.property),
            fun i => g i.1 i.2⟩
      have hgate (p : Prop) (u v : Poly) : gate p (u * v) = u * gate p v := by
        by_cases h : p <;> simp [gate, h]
      rw [assignmentWeight_sum, assignmentWeight_sum, hWeight, gate_congr hPredicate, hgate]
      unfold assignmentWeight at *
      rw [← Finset.prod_mul_distrib, gate_prod_univ]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum, ← Fintype.prod_sum (localTerm _), localTerm, bLocal]

end TotalDomination.LayeredCertificate
