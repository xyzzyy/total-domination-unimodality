import RingData
import RingDigits

open Finset Polynomial
open scoped BigOperators

namespace TotalDomination.RingTransfer

theorem card_clauses {m p w d : ℕ} (q : Fin m → ℕ) :
    Fintype.card (Clauses m p w d q) = (∑ i, q i) * d + (∑ i, q i) * (w * p) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]

/-- Use one more binary digit than the graph order, so a coefficient fits in each digit. -/
def ringBase (order : ℕ) : ℕ := powBits 2 16 (order + 1)

theorem coeff_eq_packed {V : Type*} [Fintype V] (G : SimpleGraph V)
    (order value : ℕ) (horder : Fintype.card V = order) (hbits : order + 1 < 2^16)
    (heval : (totalDomPoly G).eval (ringBase order) = value) (k : ℕ) :
    (totalDomPoly G).coeff k = packedDigit (ringBase order) value k := by
  rw [← heval, packedDigit, digit_eq_coeff]
  · rw [ringBase, powBits_eq _ _ _ hbits]
    positivity
  · intro j
    rw [ringBase, powBits_eq _ _ _ hbits]
    apply (totalDom_coeff_le_pow G j).trans_lt
    rw [horder, pow_succ]
    have h : 0 < 2^order := by positivity
    omega

/-- The four comparison ranges on the support of a strictly bimodal polynomial. -/
def StrictBimodalOn (P : Polynomial ℕ) (lo first valley last hi : ℕ) : Prop :=
  (∀ k, 0 < P.coeff k ↔ lo ≤ k ∧ k ≤ hi) ∧
  lo < first ∧ first < valley ∧ valley < last ∧ last < hi ∧
  (∀ k, lo ≤ k → k < first → P.coeff k < P.coeff (k + 1)) ∧
  (∀ k, first ≤ k → k < valley → P.coeff (k + 1) < P.coeff k) ∧
  (∀ k, valley ≤ k → k < last → P.coeff k < P.coeff (k + 1)) ∧
  (∀ k, last ≤ k → k < hi → P.coeff (k + 1) < P.coeff k)

end TotalDomination.RingTransfer
