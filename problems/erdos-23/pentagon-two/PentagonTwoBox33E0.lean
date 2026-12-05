import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert33_0 : BoxCertificate :=
  .cut 2

theorem checkedBox33_0 : pentagonTwoCert33_0.checkRow ![3, 6, 3, 5, 6] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
