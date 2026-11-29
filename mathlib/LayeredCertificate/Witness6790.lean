import LayeredCertificate.Fast
import LayeredCertificate.Data
import LayeredCertificate.Kernel

namespace TotalDomination.LayeredCertificate

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked6790_bool :
    (fastComputedCoefficients .n6790 indices6790 == coefficients6790) = true := by
  layered_kernel_true

theorem checked6790 : fastComputedCoefficients .n6790 indices6790 = coefficients6790 :=
  beq_iff_eq.mp checked6790_bool

theorem exactCoefficients6790 : graphCoefficients .n6790 indices6790 = coefficients6790 :=
  (fastComputedCoefficients_correct _ _ (by decide) (by decide) (by decide)).symm.trans checked6790

#print axioms checked6790
#print axioms exactCoefficients6790

end TotalDomination.LayeredCertificate
