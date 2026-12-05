import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert39_0 : BoxCertificate :=
  .cut 2

theorem checkedBox39_0 : pentagonTwoCert39_0.checkRow ![3, 7, 3, 5, 5] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
