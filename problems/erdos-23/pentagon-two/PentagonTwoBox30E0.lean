import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert30_0 : BoxCertificate :=
  .cut 0

theorem checkedBox30_0 : pentagonTwoCert30_0.checkRow ![3, 5, 6, 3, 6] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
