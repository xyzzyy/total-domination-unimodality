import LayeredCertificate.Structure
import LayeredCertificate.Witness6580
import LayeredCertificate.Witness6685
import LayeredCertificate.Witness6790

namespace TotalDomination.LayeredCertificate

def degrees : Witness → ℕ × ℕ × ℕ
  | .n6580 => indices6580
  | .n6685 => indices6685
  | .n6790 => indices6790

def certificateCoefficients : Witness → ℕ × ℕ × ℕ
  | .n6580 => coefficients6580
  | .n6685 => coefficients6685
  | .n6790 => coefficients6790

theorem coefficients_eq_certificate (w : Witness) :
    graphCoefficients w (degrees w) = certificateCoefficients w := by
  cases w
  · exact exactCoefficients6580
  · exact exactCoefficients6685
  · exact exactCoefficients6790

/-- The three ordered degrees give strict inequalities on both sides of the valley. -/
theorem has_strict_valley (w : Witness) :
    let i := (degrees w).1
    let j := (degrees w).2.1
    let k := (degrees w).2.2
    i < j ∧ j < k ∧ totalDomCoeff (graph w) j < totalDomCoeff (graph w) i ∧
      totalDomCoeff (graph w) j < totalDomCoeff (graph w) k := by
  have hDegrees : (degrees w).1 < (degrees w).2.1 ∧ (degrees w).2.1 < (degrees w).2.2 := by
    cases w <;> decide
  have hCounts : (certificateCoefficients w).2.1 < (certificateCoefficients w).1 ∧
      (certificateCoefficients w).2.1 < (certificateCoefficients w).2.2 := by
    cases w <;> decide
  rw [← coefficients_eq_certificate w] at hCounts
  dsimp only [graphCoefficients] at hCounts
  dsimp only
  exact ⟨hDegrees.1, hDegrees.2, hCounts⟩

theorem graph_not_unimodal (w : Witness) :
    ¬ ∃ m : ℕ, MonotoneOn (totalDomPoly (graph w)).coeff (Set.Iic m) ∧
      AntitoneOn (totalDomPoly (graph w)).coeff (Set.Ici m) := by
  intro ⟨m, hMono, hAnti⟩
  obtain ⟨hij, hjk, hji, hjk'⟩ := has_strict_valley w
  rcases le_total (degrees w).2.1 m with hjm | hmj
  · have h := hMono (hij.le.trans hjm) hjm hij.le
    rw [coeff_totalDomPoly, coeff_totalDomPoly] at h
    exact (not_le_of_gt hji) h
  · have h := hAnti hmj (hmj.trans hjk.le) hjk.le
    rw [coeff_totalDomPoly, coeff_totalDomPoly] at h
    exact (not_le_of_gt hjk') h

theorem layered_counterexample (w : Witness) :
    Fintype.card (Vertex w) = order w ∧ Nat.card (graph w).edgeSet = edgeCount w ∧
      (graph w).Connected ∧ (graph w).Colorable 2 ∧
      (∀ v, ∃ u, (graph w).Adj v u) ∧
      (¬ ∃ m : ℕ, MonotoneOn (totalDomPoly (graph w)).coeff (Set.Iic m) ∧
        AntitoneOn (totalDomPoly (graph w)).coeff (Set.Ici m)) :=
  ⟨graph_order w, graph_edge_count w, graph_connected w, graph_colorable w,
    graph_no_isolated w, graph_not_unimodal w⟩

#print axioms coefficients_eq_certificate
#print axioms has_strict_valley
#print axioms layered_counterexample

end TotalDomination.LayeredCertificate
