import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert22_0 : BoxCertificate :=
  .cut 0

theorem checkedBox22_0 : pentagonTwoCert22_0.checkRow ![3, 5, 3, 6, 6] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
