import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert28_0 : BoxCertificate :=
  .cut 0

theorem checkedBox28_0 : pentagonTwoCert28_0.checkRow ![3, 5, 5, 4, 6] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
