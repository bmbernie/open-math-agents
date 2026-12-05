import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert29_0 : BoxCertificate :=
  .cut 0

theorem checkedBox29_0 : pentagonTwoCert29_0.checkRow ![3, 5, 5, 5, 5] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
