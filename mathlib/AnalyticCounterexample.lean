import TotalDomination
import AJ.ValleyMargin

namespace TotalDomination

open AlikhaniJafariDisproof
open AlikhaniJafariDisproof.Params

private theorem margin_to_poly {n i j k scale : ℕ}
    (G : AlikhaniJafariDisproof.SimpleGraph n)
    (h : scale * totalDomCount G j < totalDomCount G i ∧
      scale * totalDomCount G j < totalDomCount G k) :
    scale * (totalDomPoly (ofCore G)).coeff j < (totalDomPoly (ofCore G)).coeff i ∧
    scale * (totalDomPoly (ofCore G)).coeff j < (totalDomPoly (ofCore G)).coeff k := by
  simpa only [coeff_totalDomPoly, totalDomCoeff_ofCore] using h

/-- Theorem A's factor of `2 ^ 68`, at the three manuscript indices. -/
theorem analytic_valley_margin :
    2050344001 < manuscriptMiddle ∧ manuscriptMiddle < 2051157001 ∧
    2 ^ 68 * (totalDomPoly (ofCore theGraph)).coeff manuscriptMiddle <
      (totalDomPoly (ofCore theGraph)).coeff 2050344001 ∧
    2 ^ 68 * (totalDomPoly (ofCore theGraph)).coeff manuscriptMiddle <
      (totalDomPoly (ofCore theGraph)).coeff 2051157001 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [show 2050344001 = k1 by decide, show 2051157001 = k3 by decide]
  rw [show (2 : ℕ) ^ (68 : ℕ) = @HPow.hPow Nat Nat Nat
    (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 68 by decide]
  have h := margin_to_poly (n := numV m p q) (i := k1) (j := manuscriptMiddle) (k := k3)
    (scale := @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 68)
    theGraph manuscript_margin
  exact h

/-- The structural claims and the strict coefficient margin in Theorem A. -/
theorem analytic_counterexample :
    Fintype.card (Fin 4094226002) = 4094226002 ∧
    counterexample.Connected ∧ counterexample.Colorable 2 ∧
    (∀ v, ∃ u, counterexample.Adj v u) ∧
    2050344001 < manuscriptMiddle ∧ manuscriptMiddle < 2051157001 ∧
    2 ^ 68 * (totalDomPoly (ofCore theGraph)).coeff manuscriptMiddle <
      (totalDomPoly (ofCore theGraph)).coeff 2050344001 ∧
    2 ^ 68 * (totalDomPoly (ofCore theGraph)).coeff manuscriptMiddle <
      (totalDomPoly (ofCore theGraph)).coeff 2051157001 := by
  obtain ⟨hConn, hColor, hNoIso, _⟩ := alikhani_jafari_false
  exact ⟨Fintype.card_fin _, connected_ofCore hConn, colorable_ofCore hColor, hNoIso,
    analytic_valley_margin⟩

end TotalDomination

#print axioms TotalDomination.analytic_valley_margin
#print axioms TotalDomination.analytic_counterexample
