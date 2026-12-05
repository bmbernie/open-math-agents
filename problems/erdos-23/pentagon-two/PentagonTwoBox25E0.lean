import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert25_0 : BoxCertificate :=
  .cut 0

theorem checkedBox25_0 : pentagonTwoCert25_0.checkRow ![3, 5, 4, 5, 6] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
