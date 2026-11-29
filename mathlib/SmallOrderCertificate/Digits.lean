import SmallOrderCounts
import LayeredCertificate.Digits

open Finset Polynomial

namespace TotalDomination.SmallOrder

/-- Each rank sum fits in one digit of the integer count. -/
theorem packedRank_eq_avoidingLayer_card (B : Finset (Finset (Fin 12))) (r : ℕ) :
    packedRank (∑ S : Finset (Fin 12),
      if ∀ A ∈ B, ¬ A ⊆ S then base ^ S.card else 0) r =
        (avoidingLayer univ B r).card := by
  classical
  let C := (univ : Finset (Finset (Fin 12))).filter (fun S => ∀ A ∈ B, ¬ A ⊆ S)
  let p : Polynomial ℕ := ∑ S ∈ C, X ^ S.card
  have hcoeff (k : ℕ) : p.coeff k = (avoidingLayer univ B k).card := by
    simp only [p, finset_sum_coeff, coeff_X_pow]
    rw [← sum_filter]
    have hfilter : C.filter (fun S => k = S.card) = avoidingLayer univ B k := by
      ext S
      simp only [C, mem_avoidingLayer, subset_univ, true_and, mem_filter, mem_univ, eq_comm (a := k)]
      tauto
    simp [hfilter]
  have heval : p.eval base = ∑ S : Finset (Fin 12),
      if ∀ A ∈ B, ¬ A ⊆ S then base ^ S.card else 0 := by
    simp only [p, Polynomial.eval_finset_sum, eval_pow, eval_X]
    exact sum_filter _ _
  have hb (k : ℕ) : p.coeff k < base := by
    rw [hcoeff]
    apply lt_of_le_of_lt (card_le_univ _)
    rw [Fintype.card_finset, Fintype.card_fin]
    decide
  rw [← heval, packedRank, LayeredCertificate.coeff_of_eval (by decide) hb, hcoeff]

end TotalDomination.SmallOrder
