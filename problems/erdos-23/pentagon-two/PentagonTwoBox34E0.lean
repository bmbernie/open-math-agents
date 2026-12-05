import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert34_0 : BoxCertificate :=
  .cut 4

theorem checkedBox34_0 : pentagonTwoCert34_0.checkRow ![3, 6, 3, 6, 5] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
