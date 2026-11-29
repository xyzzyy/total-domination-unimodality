import RingWiden
import RingCompare
import RingKernel

open Polynomial

namespace TotalDomination.RingTransfer

private def packed25423 : ℕ :=
  packedRingWiden 25423 3 2 6 21801 3621 tree25423

private theorem eval_ringG2 :
    (totalDomPoly ringG2).eval (ringBase 25423) = packed25423 := by
  unfold ringG2 packed25423
  letI : Nonempty (Clauses 117 3 6 2 (balancedSizes 117 1090)) :=
    ⟨Sum.inl (⟨0, ⟨0, by decide⟩⟩, 0)⟩
  apply eval_graph_eq_packedWiden (n := 116) (p := 3) (w := 6) (d := 2)
    (ht := tree25423_blocks)
  · rw [card_clauses, sum_balancedSizes (by decide)]
  · decide
  · rw [card_variables, sum_balancedSizes (by decide)]
  · decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem check_eager25423 :
    withNat packed25423 (fun value =>
      checkPackedRing 25423 value 1091 13299 13356 13380 25423
        certCoeff25423_13299 certCoeff25423_13356 certCoeff25423_13380) = true := by
  ring_kernel_true

private theorem check_ringG2 :
    checkPackedRing 25423 packed25423 1091 13299 13356 13380 25423
      certCoeff25423_13299 certCoeff25423_13356 certCoeff25423_13380 = true :=
  withNat_true packed25423
    (fun value => checkPackedRing 25423 value 1091 13299 13356 13380 25423
      certCoeff25423_13299 certCoeff25423_13356 certCoeff25423_13380)
    check_eager25423

theorem ringG2_certificate :
    (totalDomPoly ringG2).coeff 13299 = certCoeff25423_13299 ∧
    (totalDomPoly ringG2).coeff 13356 = certCoeff25423_13356 ∧
    (totalDomPoly ringG2).coeff 13380 = certCoeff25423_13380 ∧
    StrictBimodalOn (totalDomPoly ringG2) 1091 13299 13356 13380 25423 := by
  apply checkPackedRing_sound (totalDomPoly ringG2) 25423 packed25423
    1091 13299 13356 13380 25423 certCoeff25423_13299 certCoeff25423_13356
    certCoeff25423_13380 (h := check_ringG2)
  · decide
  · decide
  · decide
  · decide
  · rw [← show ringBase 25423 = 2^(25423+1) from powBits_eq _ _ _ (by decide)]
    exact coeff_eq_packed ringG2 25423 packed25423 ringG2_order (by decide) eval_ringG2
  · intro k
    exact ringG2_order ▸ totalDom_coeff_lt_pow ringG2 k
  · exact ringG2_support

theorem ringG2_strict_bimodal :
    StrictBimodalOn (totalDomPoly ringG2) 1091 13299 13356 13380 25423 :=
  ringG2_certificate.2.2.2

theorem ringG2_strict_valley :
    (totalDomPoly ringG2).coeff 13356 < (totalDomPoly ringG2).coeff 13299 ∧
    (totalDomPoly ringG2).coeff 13356 < (totalDomPoly ringG2).coeff 13380 := by
  obtain ⟨hf, hv, hl, _⟩ := ringG2_certificate
  rw [hf, hv, hl]
  constructor <;> decide

#print axioms ringG2_certificate
#print axioms ringG2_strict_bimodal
#print axioms ringG2_strict_valley

end TotalDomination.RingTransfer
