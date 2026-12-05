import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert41_0 : BoxCertificate :=
  .cut 2

theorem checkedBox41_0 : pentagonTwoCert41_0.checkRow ![3, 7, 5, 3, 5] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
