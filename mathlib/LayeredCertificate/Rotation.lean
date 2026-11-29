import LayeredCertificate.Paths

open Finset Polynomial
open scoped BigOperators

namespace TotalDomination.LayeredCertificate

def positionRotation (k : Position) : Equiv.Perm Position where
  toFun j := j + k
  invFun j := j - k
  left_inv := by
    have h : ∀ j k : Position, j + k - k = j := by decide
    exact fun j => h j k
  right_inv := by
    have h : ∀ j k : Position, j - k + k = j := by decide
    exact fun j => h j k

def rotateMask (k : Position) : Equiv.Perm Mask :=
  (positionRotation k).symm.arrowCongr (Equiv.refl Bool)

theorem rotateMask_apply (k : Position) (s : Mask) (j : Position) :
    rotateMask k s j = s (j + k) := rfl

theorem maskEligible_rotate (w : Witness) (k : Position) (s t : Mask) (j : Position)
    (r : Fin 8) : maskEligible w (rotateMask k s) (rotateMask k t) j r ↔
      maskEligible w s t (j + k) r := by
  have h : ∀ i j k : Position, (i + j) + k = (i + k) + j := by decide
  unfold maskEligible
  apply forall_congr'
  rintro ⟨(_ | _), d⟩ <;> simp only [Bool.false_eq_true, if_false, if_true, rotateMask_apply, h]

theorem transfer_rotate (w : Witness) (k : Position) (s t : Mask) :
    transfer w (rotateMask k s) (rotateMask k t) = transfer w s t := by
  unfold transfer
  rw [show (∏ j : Position, aWeight (rotateMask k t j)) = ∏ j : Position, aWeight (t j) from
    Equiv.prod_comp (positionRotation k) (fun j => aWeight (t j))]
  have he (j : Position) (r : Fin 8) :=
    propext (maskEligible_rotate w k s t j r)
  simp only [he]
  exact congrArg ((∏ j : Position, aWeight (t j)) * ·)
    (Equiv.prod_comp (positionRotation k)
      (fun j => ∏ r, bWeight (profile w r).guards (maskEligible w s t j r)))

end TotalDomination.LayeredCertificate
