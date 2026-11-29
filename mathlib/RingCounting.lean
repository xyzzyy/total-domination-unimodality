import GraphFactorizations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.Pi

open Finset Polynomial
open scoped BigOperators Classical

namespace TotalDomination.RingTransfer

private noncomputable def weight {V : Type*} (P : Finset V → Prop) (S : Finset V) :
    Polynomial ℕ := by
  exact if P S then X ^ S.card else 0

private theorem subset_eq_sum {V : Type*} [Fintype V] (P : Finset V → Prop) :
    subsetPolynomial P = ∑ S : Finset V, weight P S := by
  unfold subsetPolynomial
  congr 1

private def splitSum (V W : Type*) : Finset (V ⊕ W) ≃ Finset V × Finset W where
  toFun S := (S.toLeft, S.toRight)
  invFun S := S.1.disjSum S.2
  left_inv _ := toLeft_disjSum_toRight
  right_inv _ := by simp

private noncomputable def splitSigma {I : Type*} (V : I → Type*) [Fintype I] :
    Finset (Sigma V) ≃ (∀ i, Finset (V i)) := by
  exact {
    toFun := fun s i => s.preimage (Sigma.mk i) (fun _ _ _ _ h => sigma_mk_injective h)
    invFun := fun f => univ.sigma f
    left_inv := by intro s; ext ⟨i, a⟩; simp [mem_preimage]
    right_inv := by intro s; funext i; ext a; simp [mem_preimage] }

private theorem sum_splitSum {V W : Type*} [Fintype V] [Fintype W]
    (f : Finset (V ⊕ W) → Polynomial ℕ) :
    (∑ S, f S) = ∑ A : Finset V, ∑ B : Finset W, f (A.disjSum B) := by
  rw [← Fintype.sum_prod_type' (fun (A : Finset V) (B : Finset W) => f (A.disjSum B))]
  exact Fintype.sum_equiv (splitSum V W) _ _ (fun S => congrArg f (show S.toLeft.disjSum S.toRight = S from toLeft_disjSum_toRight).symm)

private theorem sum_splitSigma {I : Type*} {V : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)]
    (f : Finset (Sigma V) → Polynomial ℕ) :
    (∑ S, f S) = ∑ S : ∀ i, Finset (V i), f (univ.sigma S) := by
  exact Fintype.sum_equiv (splitSigma V) _ _
    (fun S => congrArg f ((splitSigma V).left_inv S).symm)

private theorem sum_weight_true (V : Type*) [Fintype V] :
    (∑ S : Finset V, weight (fun _ => True) S) = (1 + X) ^ Fintype.card V := by
  simp only [weight, if_true]
  rw [← powerset_univ]
  have he := Finset.prod_add (fun _ : V => (X : Polynomial ℕ)) (fun _ => 1) univ
  simpa [add_comm] using he.symm

private theorem sum_weight_full (V : Type*) [Fintype V] :
    (∑ S : Finset V, weight (fun S => S = univ) S) = X ^ Fintype.card V := by
  simp only [weight]
  rw [sum_eq_single (univ : Finset V)]
  · simp
  · intro S _ h
    simp [h]
  · simp

private theorem sum_weight_notFull (V : Type*) [Fintype V] :
    (∑ S : Finset V, weight (fun S => S ≠ univ) S) + X ^ Fintype.card V =
      (1 + X) ^ Fintype.card V := by
  rw [← sum_weight_full, ← sum_add_distrib, ← sum_weight_true]
  exact sum_congr rfl fun S _ => by by_cases h : S = univ <;> simp [weight, h]

private abbrev BRoots {m : ℕ} (q : Fin m → ℕ) := Sigma fun i => Fin (q i)

private def bEquiv (B D : Type*) : B ⊕ (B × D) ≃ Σ _ : B, Option D where
  toFun
    | .inl b => ⟨b, none⟩
    | .inr (b, e) => ⟨b, some e⟩
  invFun
    | ⟨b, none⟩ => .inl b
    | ⟨b, some e⟩ => .inr (b, e)
  left_inv := by rintro (b | ⟨b, e⟩) <;> rfl
  right_inv := by rintro ⟨b, _ | e⟩ <;> rfl

/-- The window ending at block i contains only full A blocks. -/
def fullWindow {m p w : ℕ} (hw : w ≤ m) (A : Fin m → Finset (Fin p)) (i : Fin m) : Prop :=
  ∀ s : Fin w, A (i - ⟨s.val, s.isLt.trans_le hw⟩) = univ

private def bAllowed {d : ℕ} (P : Prop) (S : Finset (Option (Fin d))) : Prop :=
  none ∈ S ∨ P ∧ ∀ e : Fin d, some e ∈ S

private theorem bAllowed_iff {d : ℕ} (P : Prop) (S : Finset (Option (Fin d))) :
    bAllowed P S ↔ (∀ e : Fin d, none ∈ S ∨ some e ∈ S) ∧ (none ∈ S ∨ P) := by
  by_cases h : none ∈ S <;> simp [bAllowed, h, and_comm]

private def optionSplit (D : Type*) [DecidableEq D] : Finset (Option D) ≃ Finset D × Bool where
  toFun S := (S.eraseNone, decide (none ∈ S))
  invFun S := if S.2 then S.1.insertNone else S.1.map Function.Embedding.some
  left_inv S := by
    by_cases hh : none ∈ S
    · simp [hh, insertNone_eraseNone, insert_eq_of_mem]
    · simp [hh, map_some_eraseNone, erase_eq_of_not_mem]
  right_inv := by
    rintro ⟨S, b⟩
    cases b <;> simp [eraseNone_map_some, eraseNone_insertNone]

/-- The contribution of a selected B root and its arbitrary private vertices. -/
def selectedWeight {R : Type*} [Semiring R] (x : R) (d : ℕ) : R := x * (1 + x)^d

private theorem sum_weight_bAllowed {d : ℕ} (P : Prop) :
    (∑ S : Finset (Option (Fin d)), weight (bAllowed P) S) =
      selectedWeight (X : Polynomial ℕ) d + (if P then X^d else 0) := by
  rw [Fintype.sum_equiv (optionSplit (Fin d)) _
    (fun SB => weight (bAllowed P) ((optionSplit (Fin d)).symm SB))
    (fun S => by simp only [Equiv.symm_apply_apply]), Fintype.sum_prod_type]
  have hfull (S : Finset (Fin d)) : (∀ e, e ∈ S) ↔ S = univ := eq_univ_iff_forall.symm
  simp only [Fintype.sum_bool, optionSplit, Equiv.coe_fn_symm_mk, Bool.false_eq_true, if_false,
    if_true, weight, bAllowed, none_mem_insertNone, true_or, mem_map, Function.Embedding.some_apply,
    reduceCtorEq, and_false, exists_false, false_or, Option.some.injEq, exists_eq_right', exists_eq_right,
    hfull, card_map, card_insertNone, pow_succ, sum_add_distrib]
  congr 1
  · unfold selectedWeight
    have he : (1 + X : Polynomial ℕ)^d = ∑ S : Finset (Fin d), X ^ S.card := by
      simpa [weight] using (sum_weight_true (Fin d)).symm
    rw [mul_comm, he, sum_mul]
  · by_cases h : P
    · simp [h, weight, exists_eq_right, hfull, sum_weight_full]
    · simp [h]

private theorem window_iff {m p w : ℕ} (hw : w ≤ m) (A : Fin m → Finset (Fin p))
    (i : Fin m) (P : Prop) :
    (∀ s : Fin w, ∀ a : Fin p, P ∨ a ∈ A (i - ⟨s.val, s.isLt.trans_le hw⟩)) ↔
      (P ∨ fullWindow hw A i) := by
  by_cases h : P <;> simp [h, fullWindow, eq_univ_iff_forall]

theorem full_A_weights (p : ℕ) :
    (∑ S : Finset (Fin p), if S = univ then (X : Polynomial ℕ)^S.card else 0) = X^p := by
  refine (sum_congr rfl (fun S _ => ?_)).trans (by simpa only [Fintype.card_fin] using sum_weight_full (Fin p))
  by_cases h : S = univ <;> simp [weight, h]

theorem proper_A_weights_add_full (p : ℕ) :
    (∑ S : Finset (Fin p), if S ≠ univ then (X : Polynomial ℕ)^S.card else 0) + X^p =
      (1 + X)^p := by
  refine Eq.trans (congrArg (fun a : Polynomial ℕ => a + X^p)
    (sum_congr rfl (fun S _ => ?_))) (by simpa only [Fintype.card_fin] using sum_weight_notFull (Fin p))
  by_cases h : S = univ <;> simp [weight, h]

set_option maxHeartbeats 2000000 in
/-- After the A subsets are fixed, each B root with its private vertices
    contributes independently. -/
theorem variablePolynomial_eq_sum_blocks {m p w d : ℕ} {q : Fin m → ℕ} (hw : w ≤ m) :
    subsetPolynomial (fun T => ∀ c, ∃ u ∈ T, incident (p := p) (d := d) (q := q) hw c u) =
      ∑ A : Fin m → Finset (Fin p),
        ∏ i : Fin m, X ^ (A i).card *
          (selectedWeight X d + (if fullWindow hw A i then X^d else 0)) ^ q i := by
  let C (T : Finset (Variables m p d q)) := ∀ c, ∃ u ∈ T, incident (p := p) hw c u
  change subsetPolynomial C = _
  rw [subset_eq_sum, sum_splitSum]
  let eA := (Equiv.sigmaEquivProd (Fin m) (Fin p)).symm
  rw [Fintype.sum_equiv (eA.finsetCongr) _
    (fun A => ∑ B : Finset (BRoots q ⊕ (BRoots q × Fin d)),
      weight C ((eA.finsetCongr.symm A).disjSum B))
    (fun A => by simp only [Equiv.symm_apply_apply]), sum_splitSigma]
  apply Fintype.sum_congr
  intro A
  let eB := bEquiv (BRoots q) (Fin d)
  rw [Fintype.sum_equiv (eB.finsetCongr) _
    (fun B => weight C ((eA.finsetCongr.symm (univ.sigma A)).disjSum (eB.finsetCongr.symm B)))
    (fun B => by simp only [Equiv.symm_apply_apply]), sum_splitSigma]
  let P (b : BRoots q) := fullWindow hw A b.1
  let W (b : BRoots q) := fun S : Finset (Option (Fin d)) => weight (bAllowed (P b)) S
  have hpoint (B : ∀ _ : BRoots q, Finset (Option (Fin d))) :
      weight (fun T => ∀ c, ∃ u ∈ T, incident (p := p) (d := d) (q := q) hw c u)
        ((eA.finsetCongr.symm (univ.sigma A)).disjSum (eB.finsetCongr.symm (univ.sigma B))) =
        (∏ i, X ^ (A i).card) * ∏ b, W b (B b) := by
    have hmA (i : Fin m) (a : Fin p) :
        (i, a) ∈ eA.finsetCongr.symm (univ.sigma A) ↔ a ∈ A i := by
      simp [eA, Equiv.finsetCongr, Equiv.sigmaEquivProd]
    have hmB (b : BRoots q) :
        Sum.inl b ∈ eB.finsetCongr.symm (univ.sigma B) ↔ none ∈ B b := by
      simp [eB, Equiv.finsetCongr, bEquiv]
    have hmZ (b : BRoots q) (j : Fin d) :
        Sum.inr (b, j) ∈ eB.finsetCongr.symm (univ.sigma B) ↔ some j ∈ B b := by
      simp [eB, Equiv.finsetCongr, bEquiv]
    have hCover :
        (∀ c, ∃ u ∈ (eA.finsetCongr.symm (univ.sigma A)).disjSum
          (eB.finsetCongr.symm (univ.sigma B)), incident (p := p) hw c u) ↔
          ∀ b, bAllowed (P b) (B b) := by
      simp only [Sum.forall, Prod.forall, incident, and_or_left, exists_or, exists_eq_right,
        inl_mem_disjSum, inr_mem_disjSum, hmA, hmB, hmZ, ← forall_and]
      simp only [bAllowed_iff, P]
      apply forall_congr'
      intro b
      exact and_congr_right (fun _ => window_iff hw A b.1 (none ∈ B b))
    simp only [weight, W]
    simp only [hCover]
    simp only [card_disjSum, Equiv.finsetCongr_symm,
      Equiv.finsetCongr_apply, card_map, card_sigma, ← Finset.prod_pow_eq_pow_sum, pow_add]
    by_cases h : ∀ b, bAllowed (P b) (B b)
    · simp [h]
    · push_neg at h
      obtain ⟨b, hb⟩ := h
      have he : (∏ j, if bAllowed (P j) (B j) then (X : Polynomial ℕ) ^ (B j).card else 0) = 0 :=
        Finset.prod_eq_zero (mem_univ b) (if_neg hb)
      rw [if_neg (fun h => hb (h b)), he, mul_zero]
  simp_rw [C, hpoint, ← mul_sum, ← Fintype.prod_sum]
  simp only [W, P, sum_weight_bAllowed, Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.univ_sigma_univ, Finset.prod_sigma]
  apply prod_congr rfl
  intro i _
  let a : Polynomial ℕ := selectedWeight X d + (if fullWindow hw A i then X^d else 0)
  change (∏ _ : Fin (q i), a) = a ^ q i
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.prod_const (s := (univ : Finset (Fin (q i)))) a

theorem subsetPolynomial_coeff_count {V : Type*} [Fintype V]
    (P : Finset V → Prop) (k : ℕ) :
    (subsetPolynomial P).coeff k = (univ.filter (fun S : Finset V => P S ∧ S.card = k)).card := by
  rw [subset_eq_sum, finset_sum_coeff, card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases hp : P S
  · by_cases hk : S.card = k
    · simp [weight, hp, hk, coeff_X_pow]
    · simp [weight, hp, hk, coeff_X_pow, Ne.symm hk]
  · simp [weight, hp]

#print axioms variablePolynomial_eq_sum_blocks

end TotalDomination.RingTransfer
