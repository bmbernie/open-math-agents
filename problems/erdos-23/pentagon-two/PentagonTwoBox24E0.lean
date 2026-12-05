import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert24_0 : BoxCertificate :=
  .cut 0

theorem checkedBox24_0 : pentagonTwoCert24_0.checkRow ![3, 5, 4, 4, 7] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
