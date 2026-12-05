import PentagonTwoBox0E1Sections

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert0_1 : BoxCertificate := certPentagonTwoBox0E1Sections

theorem checkedBox0_1 : pentagonTwoCert0_1.checkRow ![4, 5, 4, 5, 5] 1 = true :=
  checkPentagonTwoBox0E1Sections

end Erdos23PentagonTwo
