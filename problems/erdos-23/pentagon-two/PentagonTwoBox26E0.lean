import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert26_0 : BoxCertificate :=
  .cut 0

theorem checkedBox26_0 : pentagonTwoCert26_0.checkRow ![3, 5, 4, 6, 5] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
