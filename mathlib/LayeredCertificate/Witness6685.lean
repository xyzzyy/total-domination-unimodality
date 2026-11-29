import LayeredCertificate.Fast
import LayeredCertificate.Data
import LayeredCertificate.Kernel

namespace TotalDomination.LayeredCertificate

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked6685_bool :
    (fastComputedCoefficients .n6685 indices6685 == coefficients6685) = true := by
  layered_kernel_true

theorem checked6685 : fastComputedCoefficients .n6685 indices6685 = coefficients6685 :=
  beq_iff_eq.mp checked6685_bool

theorem exactCoefficients6685 : graphCoefficients .n6685 indices6685 = coefficients6685 :=
  (fastComputedCoefficients_correct _ _ (by decide) (by decide) (by decide)).symm.trans checked6685

#print axioms checked6685
#print axioms exactCoefficients6685

end TotalDomination.LayeredCertificate
