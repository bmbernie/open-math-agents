import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert35_0 : BoxCertificate :=
  .cut 4

theorem checkedBox35_0 : pentagonTwoCert35_0.checkRow ![3, 6, 4, 5, 5] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
