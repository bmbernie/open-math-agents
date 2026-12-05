import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert37_0 : BoxCertificate :=
  .cut 4

theorem checkedBox37_0 : pentagonTwoCert37_0.checkRow ![3, 6, 5, 4, 5] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
