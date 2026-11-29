import LayeredMasks
import Mathlib.Logic.Equiv.Fin.Basic

open Finset Polynomial
open scoped BigOperators

namespace TotalDomination.LayeredCertificate

private theorem sum_fin_fun_succ {α R : Type*} [Fintype α] [AddCommMonoid R]
    [DecidableEq α] (n : ℕ) (f : (Fin (n+1) → α) → R) :
    ∑ x, f x = ∑ h : α, ∑ t : Fin n → α, f (Fin.cons h t) := by
  classical
  rw [← Fintype.sum_prod_type' (fun (h : α) (t : Fin n → α) => f (Fin.cons h t))]
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => α)).symm _ _
    (fun x => by
      change f x = f (Fin.cons (x 0) (Fin.tail x))
      rw [Fin.cons_self_tail])

private theorem sum_fin_fun_zero {α R : Type*} [Fintype α] [AddCommMonoid R]
    [DecidableEq α] (f : (Fin 0 → α) → R) :
    ∑ x, f x = f Fin.elim0 := Fintype.sum_unique _

/-- A walk of length `n + 1` from `s` to `t` in the transfer matrix. -/
def pathWeight {R M : Type*} [Fintype M] [Semiring R] (T : M → M → R) :
    ℕ → M → M → R
  | 0, s, t => T s t
  | n + 1, s, t => ∑ u, T s u * pathWeight T n u t

set_option maxHeartbeats 4000000 in
theorem cyclicMaskCount_eq_paths (w : Witness) :
    cyclicMaskCount w = ∑ s, pathWeight (transfer w) 6 s s := by
  classical
  unfold cyclicMaskCount
  simp only [sum_fin_fun_succ (α := Mask), sum_fin_fun_zero (α := Mask), pathWeight, mul_sum]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
  change transfer w z s * (transfer w s t * (transfer w t u * (transfer w u v *
    (transfer w v x * (transfer w x y * transfer w y z))))) = _
  ac_rfl

end TotalDomination.LayeredCertificate
