import RingStates
import Mathlib.Algebra.Polynomial.Eval.Algebra

open Finset Polynomial
open scoped BigOperators

namespace TotalDomination.RingTransfer

/-- Multiply consecutive transfer entries along a path with fixed endpoints. -/
def pathWeight {R S : Type*} [CommSemiring R] : (n : ℕ) →
    (Fin (n + 1) → S → S → R) → S → S → (Fin n → S) → R
  | 0, M, a, b, _ => M 0 a b
  | n + 1, M, a, b, f =>
    M 0 a (f 0) * pathWeight n (fun i => M i.succ) (f 0) b (fun i => f i.succ)

private theorem pathWeight_eq_prod {R S : Type*} [CommSemiring R] (n : ℕ)
    (M : Fin (n + 1) → S → S → R) (a b : S) (f : Fin n → S) :
    pathWeight n M a b f =
      ∏ i : Fin (n + 1), M i (Fin.cons (α := fun _ => S) a f i) (@Fin.snoc n (fun _ => S) f b i) := by
  induction n generalizing a b with
  | zero => simp [pathWeight, Fin.snoc_zero]
  | succ n ih =>
    rw [pathWeight, Fin.prod_univ_succ, ih]
    congr 1
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, Fin.castSucc_zero, Fin.cons_zero]
    · apply prod_congr rfl
      intro i _
      congr 1
      · exact congrFun (Fin.cons_self_tail f) i
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
        · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

private theorem sum_cons {R S : Type*} [AddCommMonoid R] [Fintype S] (n : ℕ)
    (f : (Fin (n + 1) → S) → R) :
    (∑ z, f z) = ∑ a : S, ∑ r : Fin n → S, f (Fin.cons a r) := by
  rw [← Fintype.sum_prod_type' (fun (a : S) (r : Fin n → S) => f (Fin.cons a r))]
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => S)).symm _ _
    (fun z => congrArg f ((Fin.consEquiv (fun _ : Fin (n + 1) => S)).apply_symm_apply z).symm)

/-- The transfer product, defined by summing over the next state. -/
def transferProduct {R S : Type*} [CommSemiring R] [Fintype S] : (n : ℕ) →
    (Fin (n + 1) → S → S → R) → S → S → R
  | 0, M, a, b => M 0 a b
  | n + 1, M, a, b =>
    ∑ c : S, M 0 a c * transferProduct n (fun i => M i.succ) c b

private theorem transferProduct_eq_sum {R S : Type*} [CommSemiring R] [Fintype S]
    (n : ℕ) (M : Fin (n + 1) → S → S → R) (a b : S) :
    transferProduct n M a b = ∑ f : Fin n → S, pathWeight n M a b f := by
  induction n generalizing a b with
  | zero => simp [pathWeight, transferProduct]
  | succ n ih =>
    rw [transferProduct, sum_cons]
    simp_rw [ih, mul_sum, pathWeight, Fin.cons_zero, Fin.cons_succ]

/-- The diagonal sum closes each transfer path around the ring. -/
def transferTrace {R S : Type*} [CommSemiring R] [Fintype S] (n : ℕ)
    (M : Fin (n + 1) → S → S → R) : R :=
  ∑ a : S, transferProduct n M a a

private theorem transferTrace_eq_cycle {R S : Type*} [CommSemiring R] [Fintype S]
    (n : ℕ) (M : Fin (n + 1) → S → S → R) :
    transferTrace n M = ∑ r : Fin (n + 1) → S, ∏ i, M i (r i) (r (i + 1)) := by
  simp_rw [transferTrace, transferProduct_eq_sum, pathWeight_eq_prod]
  rw [sum_cons]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro f _
  apply prod_congr rfl
  intro i _
  congr 1
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Fin.last_add_one]
  · rw [Fin.snoc_castSucc, Fin.coeSucc_eq_succ, Fin.cons_succ]

theorem variablePolynomial_eq_transfer {n p w d : ℕ} {q : Fin (n + 1) → ℕ}
    (hw : w ≤ n + 1) :
    subsetPolynomial (fun T => ∀ c, ∃ u ∈ T, incident (p := p) (d := d) (q := q) hw c u) =
      transferTrace n (fun i => entry (X : Polynomial ℕ) p d (q i) (w := w)) := by
  rw [transferTrace_eq_cycle, variablePolynomial_eq_cycle hw]

theorem map_transferProduct {R T S : Type*} [CommSemiring R] [CommSemiring T] [Fintype S]
    (f : R →+* T) (n : ℕ) (M : Fin (n + 1) → S → S → R) (a b : S) :
    f (transferProduct n M a b) = transferProduct n (fun i x y => f (M i x y)) a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [transferProduct, map_sum, map_mul, ih]

theorem map_entry {R T : Type*} [Semiring R] [Semiring T] (f : R →+* T)
    (x : R) (p d q w : ℕ) (r s : Fin (w + 1)) :
    f (entry x p d q r s) = entry (f x) p d q r s := by
  have h (p : ℕ) : f (partialWeight x p) = partialWeight (f x) p := by
    induction p with
    | zero => simp [partialWeight]
    | succ p ih => simp [partialWeight, ih]
  simp only [entry, selectedWeight, map_mul, map_add, map_pow, map_one, apply_ite, h, map_zero]

theorem eval_graph_eq_transfer {n p w d : ℕ} {q : Fin (n + 1) → ℕ}
    [Nonempty (Clauses (n + 1) p w d q)] (hw : w ≤ n + 1) (x : ℕ) :
    (totalDomPoly (graph (n + 1) p w d q hw)).eval x =
      x * (1 + x)^(Fintype.card (Clauses (n + 1) p w d q) + 1) *
        transferTrace n (fun i => entry x p d (q i) (w := w)) := by
  rw [graph_factor hw, variablePolynomial_eq_transfer hw]
  change evalRingHom x _ = _
  simp only [map_mul, map_pow, map_add, map_one, transferTrace,
    map_sum, map_transferProduct, map_entry, coe_evalRingHom, eval_X]

#print axioms variablePolynomial_eq_transfer
#print axioms eval_graph_eq_transfer

end TotalDomination.RingTransfer
