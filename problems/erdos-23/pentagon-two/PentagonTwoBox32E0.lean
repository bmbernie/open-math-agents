import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert32_0 : BoxCertificate :=
  .cut 0

theorem checkedBox32_0 : pentagonTwoCert32_0.checkRow ![3, 5, 7, 3, 5] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
