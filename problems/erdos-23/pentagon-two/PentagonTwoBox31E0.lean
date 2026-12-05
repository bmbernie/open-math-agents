import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert31_0 : BoxCertificate :=
  .cut 0

theorem checkedBox31_0 : pentagonTwoCert31_0.checkRow ![3, 5, 6, 4, 5] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
