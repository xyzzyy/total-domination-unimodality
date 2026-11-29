import GraphFactorizations
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.Fintype.Powerset

open Finset Polynomial

namespace TotalDomination.LayeredCertificate

/-- An integer evaluation represents the coefficients as base-`b` digits. -/
theorem coeff_of_eval {p : Polynomial ℕ} {b : ℕ} (hb : 0 < b)
    (h : ∀ i, p.coeff i < b) (k : ℕ) :
    p.eval b / b ^ k % b = p.coeff k := by
  induction k generalizing p with
  | zero =>
    have he : p.eval b = b * p.divX.eval b + p.coeff 0 := by
      conv_lhs => rw [← X_mul_divX_add p]
      simp only [eval_add, eval_mul, eval_X, eval_C]
    rw [pow_zero, Nat.div_one, he, Nat.mul_add_mod, Nat.mod_eq_of_lt (h 0)]
  | succ k ih =>
    have he : p.eval b = b * p.divX.eval b + p.coeff 0 := by
      conv_lhs => rw [← X_mul_divX_add p]
      simp only [eval_add, eval_mul, eval_X, eval_C]
    have hd : p.eval b / b = p.divX.eval b := by
      rw [he, Nat.mul_add_div hb, Nat.div_eq_of_lt (h 0), add_zero]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hd, ih (fun i => by simpa only [coeff_divX] using h (i + 1)),
      coeff_divX]

theorem totalDomCoeff_lt_base {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (totalDomPoly G).coeff k < 2 ^ (Fintype.card V + 1) := by
  classical
  rw [coeff_totalDomPoly, totalDomCoeff]
  have h := card_filter_le (s := (univ : Finset (Finset V)))
    (fun S => (∀ v, ∃ u ∈ S, G.Adj v u) ∧ S.card = k)
  simp only [card_univ, Fintype.card_finset] at h
  exact h.trans_lt (by rw [pow_succ]; have := Nat.pow_pos (a := 2) (n := Fintype.card V) (by decide); omega)

end TotalDomination.LayeredCertificate
