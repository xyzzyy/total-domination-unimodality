import RingWiden
import RingCompare
import RingKernel
import RingNatTrace

open Polynomial

namespace TotalDomination.RingTransfer

private def packed22601 : ℕ :=
  let base := ringBase 22601
  let small := ringBase 3219
  withNat (traceNat small 2 2 9 tree22601) fun h =>
    base * powBits (1 + base) 16 19381 * widenDigits small base 12 3220 h

private theorem eval_ringG1 :
    (totalDomPoly ringG1).eval (ringBase 22601) = packed22601 := by
  unfold ringG1
  letI : Nonempty (Clauses 156 2 9 2 (balancedSizes 156 969)) :=
    ⟨Sum.inl (⟨0, ⟨0, by decide⟩⟩, 0)⟩
  have h := eval_graph_eq_packedWiden (n := 155) (p := 2) (w := 9) (d := 2)
    (q := balancedSizes 156 969) (by decide) tree22601 tree22601_blocks
    22601 19381 3219
    (by rw [card_clauses, sum_balancedSizes (by decide)])
    (by decide) (by rw [card_variables, sum_balancedSizes (by decide)]) (by decide)
  rw [h]
  unfold packedRingWiden packed22601
  dsimp only
  rw [withTransferTrace_eq, withNat_eq, traceNat_eq]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem check_eager22601 :
    withNat packed22601 (fun value =>
      checkPackedRing 22601 value 970 11843 11858 11888 22601
        certCoeff22601_11843 certCoeff22601_11858 certCoeff22601_11888) = true := by
  ring_kernel_true

private theorem check_ringG1 :
    checkPackedRing 22601 packed22601 970 11843 11858 11888 22601
      certCoeff22601_11843 certCoeff22601_11858 certCoeff22601_11888 = true :=
  withNat_true packed22601
    (fun value => checkPackedRing 22601 value 970 11843 11858 11888 22601
      certCoeff22601_11843 certCoeff22601_11858 certCoeff22601_11888)
    check_eager22601

theorem ringG1_certificate :
    (totalDomPoly ringG1).coeff 11843 = certCoeff22601_11843 ∧
    (totalDomPoly ringG1).coeff 11858 = certCoeff22601_11858 ∧
    (totalDomPoly ringG1).coeff 11888 = certCoeff22601_11888 ∧
    StrictBimodalOn (totalDomPoly ringG1) 970 11843 11858 11888 22601 := by
  apply checkPackedRing_sound (totalDomPoly ringG1) 22601 packed22601
    970 11843 11858 11888 22601 certCoeff22601_11843 certCoeff22601_11858
    certCoeff22601_11888 (h := check_ringG1)
  · decide
  · decide
  · decide
  · decide
  · rw [← show ringBase 22601 = 2^(22601+1) from powBits_eq _ _ _ (by decide)]
    exact coeff_eq_packed ringG1 22601 packed22601 ringG1_order (by decide) eval_ringG1
  · intro k
    exact ringG1_order ▸ totalDom_coeff_lt_pow ringG1 k
  · exact ringG1_support

theorem ringG1_strict_bimodal :
    StrictBimodalOn (totalDomPoly ringG1) 970 11843 11858 11888 22601 :=
  ringG1_certificate.2.2.2

theorem ringG1_strict_valley :
    (totalDomPoly ringG1).coeff 11858 < (totalDomPoly ringG1).coeff 11843 ∧
    (totalDomPoly ringG1).coeff 11858 < (totalDomPoly ringG1).coeff 11888 := by
  obtain ⟨hf, hv, hl, _⟩ := ringG1_certificate
  rw [hf, hv, hl]
  constructor <;> decide

#print axioms ringG1_certificate
#print axioms ringG1_strict_bimodal
#print axioms ringG1_strict_valley

end TotalDomination.RingTransfer
