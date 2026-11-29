import TotalDomination
import Mathlib.Algebra.Polynomial.Inductions

open Finset Polynomial
open scoped BigOperators

namespace TotalDomination.RingTransfer

/-- Extract one digit from the value of a polynomial at a sufficiently large base. -/
theorem digit_eq_coeff (p : Polynomial ℕ) (base k : ℕ)
    (hbase : 0 < base) (hcoeff : ∀ j, p.coeff j < base) :
    p.eval base / base^k % base = p.coeff k := by
  have heval (p : Polynomial ℕ) : p.eval base = p.coeff 0 + base * p.divX.eval base := by
    conv_lhs => rw [← X_mul_divX_add p]
    simp [add_comm]
  induction k generalizing p with
  | zero =>
    rw [pow_zero, Nat.div_one, heval p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hcoeff 0)]
  | succ k ih =>
    have hdiv : p.eval base / base = p.divX.eval base := by
      rw [heval p, Nat.add_mul_div_left _ _ hbase, Nat.div_eq_of_lt (hcoeff 0), zero_add]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv, ih _ (fun j => by simpa [coeff_divX] using hcoeff (j + 1)),
      coeff_divX]

/-- Every coefficient counts at most all vertex subsets. -/
theorem totalDom_coeff_le_pow {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (totalDomPoly G).coeff k ≤ 2 ^ Fintype.card V := by
  classical
  rw [coeff_totalDomPoly, totalDomCoeff]
  exact (card_filter_le _ _).trans_eq (by rw [← powerset_univ, card_powerset, card_univ])

/-- Exponentiation by squaring with a bound on the number of binary digits. -/
def powBits (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, n =>
    let y := powBits a f (n / 2)
    if n % 2 = 0 then y * y else y * y * a

theorem powBits_eq (a f n : ℕ) (h : n < 2^f) : powBits a f n = a^n := by
  induction f generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this, powBits]
  | succ f ih =>
    rw [pow_succ] at h
    have hd : n / 2 < 2^f := (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    rw [powBits, ih _ hd, ← pow_add]
    have hn := Nat.mod_add_div n 2
    have hm := Nat.mod_lt n (by decide : 0 < 2)
    split
    · congr 1
      omega
    · rw [← pow_succ]
      congr 1
      omega

/-- The digit at a specified index. -/
def packedDigit (base x k : ℕ) : ℕ := x / base^k % base

theorem packedDigit_mod (base x k len : ℕ) (hbase : 0 < base) (h : k < len) :
    packedDigit base (x % base^len) k = packedDigit base x k := by
  unfold packedDigit
  conv_rhs => rw [← Nat.mod_add_div x (base^len)]
  rw [show base^len = base * base^(len - k - 1) * base^k by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega]
  rw [show base * base^(len - k - 1) * base^k * (x / (base * base^(len - k - 1) * base^k)) =
    base^k * (base * (base^(len - k - 1) * (x / (base * base^(len - k - 1) * base^k)))) by ac_rfl]
  rw [Nat.add_mul_div_left _ _ (pow_pos hbase _), Nat.add_mul_mod_self_left]

theorem packedDigit_div (base x offset k : ℕ) :
    packedDigit base (x / base^offset) k = packedDigit base x (offset + k) := by
  simp only [packedDigit, Nat.div_div_eq_div_mul, pow_add]

#print axioms digit_eq_coeff

end TotalDomination.RingTransfer
