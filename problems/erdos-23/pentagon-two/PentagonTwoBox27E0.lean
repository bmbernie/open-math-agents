import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert27_0 : BoxCertificate :=
  .cut 0

theorem checkedBox27_0 : pentagonTwoCert27_0.checkRow ![3, 5, 5, 3, 7] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
