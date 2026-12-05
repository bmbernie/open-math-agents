import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert40_0 : BoxCertificate :=
  .cut 4

theorem checkedBox40_0 : pentagonTwoCert40_0.checkRow ![3, 7, 4, 4, 5] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
