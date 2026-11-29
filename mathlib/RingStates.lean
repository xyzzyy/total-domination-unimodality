import RingCounting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Abel

open Finset Polynomial
open scoped BigOperators Classical

namespace TotalDomination.RingTransfer

/-- The number of consecutive full blocks, ending at i, inspected up to depth n. -/
private noncomputable def run {m : ℕ} [NeZero m] (full : Fin m → Prop) : ℕ → Fin m → ℕ
  | 0, _ => 0
  | n + 1, i => if full i then run full n (i - 1) + 1 else 0

private theorem run_le {m : ℕ} [NeZero m] (full : Fin m → Prop) (n : ℕ) (i : Fin m) :
    run full n i ≤ n := by
  induction n generalizing i with
  | zero => simp [run]
  | succ n ih =>
    rw [run]
    split
    · exact Nat.succ_le_succ (ih (i - 1))
    · exact Nat.zero_le _

private theorem le_run_iff {m : ℕ} [NeZero m] (full : Fin m → Prop)
    (n k : ℕ) (i : Fin m) (hk : k ≤ n) :
    k ≤ run full n i ↔ ∀ s : Fin k, full (i - (s.val : Fin m)) := by
  induction k generalizing n i with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [run, Fin.forall_fin_succ]
      simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
      have hShift (s : Fin k) :
          i - ((s.succ.val : ℕ) : Fin m) = i - 1 - (s.val : Fin m) := by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        abel
      simp only [hShift]
      by_cases h : full i
      · simpa [h] using (ih n (i - 1) (by omega))
      · simp [h]

/-- Advance a run of full blocks, or reset the state to zero. -/
def advance {w : ℕ} (r : Fin (w + 1)) : Fin (w + 1) :=
  ⟨min (r.val + 1) w, Nat.lt_succ_of_le (min_le_right _ _)⟩

private noncomputable def state {m : ℕ} [NeZero m] (full : Fin m → Prop) (w : ℕ)
    (i : Fin m) : Fin (w + 1) :=
  ⟨run full w (i - 1), Nat.lt_succ_of_le (run_le full w (i - 1))⟩

private theorem state_next {m : ℕ} [NeZero m] (full : Fin m → Prop) (w : ℕ)
    (i : Fin m) :
    state full w (i + 1) =
      if full i then advance (state full w i) else 0 := by
  apply Fin.ext
  simp only [state, add_sub_cancel_right]
  have hcap : run full w i = min (run full (w + 1) i) w := by
    apply le_antisymm
    · rw [le_min_iff]
      refine ⟨?_, run_le full w i⟩
      rw [le_run_iff _ _ _ _ ((run_le full w i).trans (Nat.le_succ _))]
      exact (le_run_iff _ _ _ _ (run_le full w i)).mp le_rfl
    · rw [le_run_iff _ _ _ _ (min_le_right _ _)]
      exact (le_run_iff _ _ _ _ ((min_le_left _ _).trans (run_le full (w + 1) i))).mp
        (min_le_left _ _)
  rw [hcap, run]
  by_cases hf : full i <;> simp [hf, state, advance]

private theorem valid_state_iff {m w : ℕ} [NeZero m] (full : Fin m → Prop)
    (r : Fin m → Fin (w + 1)) :
    (∀ i, r (i + 1) = if full i then advance (r i) else 0) ↔ r = state full w := by
  refine ⟨fun h => ?_, fun h i => h ▸ state_next full w i⟩
  have hr (k : ℕ) (hk : k ≤ w) (i : Fin m) :
      k ≤ (r (i + 1)).val ↔ ∀ s : Fin k, full (i - (s.val : Fin m)) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [h, Fin.forall_fin_succ]
      simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
      have he (s : Fin k) : i - (s.succ.val : Fin m) = i - 1 - (s.val : Fin m) := by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        abel
      simp only [he]
      by_cases hf : full i
      · simp only [hf, if_true, true_and, advance, le_min_iff, hk, and_true,
          Nat.succ_le_succ_iff]
        simpa using ih (by omega) (i - 1)
      · simp [hf]
  funext i
  apply Fin.ext
  change (r i).val = run full w (i - 1)
  have k_le (k : ℕ) (hk : k ≤ w) : k ≤ (r i).val ↔ k ≤ run full w (i - 1) := by
    rw [le_run_iff full w k (i - 1) hk]
    simpa using hr k hk (i - 1)
  exact le_antisymm
    ((k_le _ (Nat.le_of_lt_succ (r i).isLt)).mp le_rfl)
    ((k_le _ (run_le full w (i - 1))).mpr le_rfl)

private theorem state_full_iff {m p w : ℕ} [NeZero m] (hw : w ≤ m)
    (A : Fin m → Finset (Fin p)) (i : Fin m) :
    (state (fun j => A j = univ) w (i + 1)).val = w ↔ fullWindow hw A i := by
  have hle : (state (fun j => A j = univ) w (i + 1)).val ≤ w :=
    Nat.le_of_lt_succ (Fin.isLt _)
  rw [show (state (fun j => A j = univ) w (i + 1)).val = w ↔
    w ≤ (state (fun j => A j = univ) w (i + 1)).val from
    ⟨fun h => h.ge, fun h => le_antisymm hle h⟩]
  simp only [state, add_sub_cancel_right]
  rw [le_run_iff _ _ _ _ le_rfl]
  apply forall_congr'
  intro s
  have he : (s.val : Fin m) = ⟨s.val, s.isLt.trans_le hw⟩ := by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt (s.isLt.trans_le hw)]
  simp [fullWindow, he]

/-- The weight of the proper subsets of an A block. -/
def partialWeight {R : Type*} [Semiring R] (x : R) : ℕ → R
  | 0 => 0
  | p + 1 => (1 + x) * partialWeight x p + x^p

theorem partialWeight_add_full {R : Type*} [CommSemiring R] (x : R) (p : ℕ) :
    partialWeight x p + x^p = (1 + x)^p := by
  induction p with
  | zero => simp [partialWeight]
  | succ p ih =>
    rw [partialWeight, show x ^ (p + 1) = x^p * x from pow_succ _ _, add_assoc,
      ← mul_one_add, mul_comm (x^p), ← mul_add, ih, pow_succ, mul_comm]

/-- A transfer entry. The first term chooses a proper A subset.
    The second term chooses the full A subset. -/
def entry {R : Type*} [Semiring R] {w : ℕ} (x : R) (p d q : ℕ)
    (r s : Fin (w + 1)) : R :=
  ((if s = 0 then partialWeight x p else 0) +
    (if s = advance r then x^p else 0)) *
    (selectedWeight x d + if s.val = w then x^d else 0)^q

theorem variablePolynomial_eq_cycle {m p w d : ℕ} [NeZero m] {q : Fin m → ℕ}
    (hw : w ≤ m) :
    subsetPolynomial (fun T => ∀ c, ∃ u ∈ T, incident (p := p) (d := d) (q := q) hw c u) =
      ∑ r : Fin m → Fin (w + 1), ∏ i : Fin m, entry X p d (q i) (r i) (r (i + 1)) := by
  rw [variablePolynomial_eq_sum_blocks hw]
  let step (r : Fin m → Fin (w + 1)) (i : Fin m) (A : Finset (Fin p)) : Polynomial ℕ :=
    if r (i + 1) = (if A = univ then advance (r i) else 0) then
      X ^ A.card * (selectedWeight X d + if (r (i + 1)).val = w then X^d else 0)^q i
    else 0
  have hEntry (r : Fin m → Fin (w + 1)) (i : Fin m) :
      entry X p d (q i) (r i) (r (i + 1)) = ∑ A, step r i A := by
    unfold entry step
    have hsum : (∑ A : Finset (Fin p), if A ≠ univ then (X : Polynomial ℕ)^A.card else 0) =
        partialWeight X p := by
      ext k
      have h := congrArg (fun a : Polynomial ℕ => a.coeff k)
        ((proper_A_weights_add_full p).trans (partialWeight_add_full X p).symm)
      exact Nat.add_right_cancel (by simpa only [coeff_add] using h)
    have hfull : (∑ A : Finset (Fin p), if A = univ then (X : Polynomial ℕ)^A.card else 0) = X^p := by
      exact full_A_weights p
    conv_rhs =>
      enter [2, A]
      rw [show (if r (i + 1) = (if A = univ then advance (r i) else 0) then
          X ^ A.card * (selectedWeight X d + if (r (i + 1)).val = w then X^d else 0)^q i
        else 0) =
        ((if r (i + 1) = 0 then (if A ≠ univ then X^A.card else 0) else 0) +
          (if r (i + 1) = advance (r i) then (if A = univ then X^A.card else 0) else 0)) *
          (selectedWeight X d + if (r (i + 1)).val = w then X^d else 0)^q i from by
          by_cases h : A = univ <;> simp [h, ite_mul]]
    rw [← sum_mul, sum_add_distrib]
    by_cases h0 : r (i + 1) = 0 <;> by_cases ha : r (i + 1) = advance (r i)
    · simp only [if_pos h0, if_pos ha, hsum, hfull]
    · simp only [if_pos h0, if_neg ha, sum_const_zero, hsum]
    · simp only [if_neg h0, if_pos ha, sum_const_zero, hfull]
    · simp only [if_neg h0, if_neg ha, sum_const_zero]

  simp_rw [hEntry, Fintype.prod_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  let rs := state (fun i => A i = univ) w
  rw [sum_eq_single rs]
  · apply prod_congr rfl
    intro i _
    have hs : rs (i + 1) = (if A i = univ then advance (rs i) else 0) := by
      by_cases h : A i = univ <;> simpa only [rs, h, if_true, if_false] using state_next (fun j => A j = univ) w i
    simp only [step, if_pos hs, rs, state_full_iff hw A i]
  · intro r _ hr
    have h : ¬ ∀ i, r (i + 1) = (if A i = univ then advance (r i) else 0) := by
      intro hv
      apply hr
      apply (valid_state_iff (fun j => A j = univ) r).mp
      intro i
      by_cases hi : A i = univ <;> simpa only [hi, if_true, if_false] using hv i
    push_neg at h
    obtain ⟨i, hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [step, hi])
  · simp

end TotalDomination.RingTransfer
