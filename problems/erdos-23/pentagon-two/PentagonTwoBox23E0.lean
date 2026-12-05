import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert23_0 : BoxCertificate :=
  .cut 0

theorem checkedBox23_0 : pentagonTwoCert23_0.checkRow ![3, 5, 3, 7, 5] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
