import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert36_0 : BoxCertificate :=
  .cut 2

theorem checkedBox36_0 : pentagonTwoCert36_0.checkRow ![3, 6, 5, 3, 6] 0 = true := by
  decide +kernel

end Erdos23PentagonTwo
