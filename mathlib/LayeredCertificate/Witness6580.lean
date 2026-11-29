import LayeredCertificate.Fast
import LayeredCertificate.Data
import LayeredCertificate.Kernel

namespace TotalDomination.LayeredCertificate

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked6580_bool :
    (fastComputedCoefficients .n6580 indices6580 == coefficients6580) = true := by
  layered_kernel_true

theorem checked6580 : fastComputedCoefficients .n6580 indices6580 = coefficients6580 :=
  beq_iff_eq.mp checked6580_bool

theorem exactCoefficients6580 : graphCoefficients .n6580 indices6580 = coefficients6580 :=
  (fastComputedCoefficients_correct _ _ (by decide) (by decide) (by decide)).symm.trans checked6580

#print axioms checked6580
#print axioms exactCoefficients6580

end TotalDomination.LayeredCertificate
