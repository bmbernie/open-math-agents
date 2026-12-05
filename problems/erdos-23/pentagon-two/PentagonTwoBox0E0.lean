import PentagonTwoBox0E0Sections

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert0_0 : BoxCertificate := certPentagonTwoBox0E0Sections

theorem checkedBox0_0 : pentagonTwoCert0_0.checkRow ![4, 5, 4, 5, 5] 0 = true :=
  checkPentagonTwoBox0E0Sections

end Erdos23PentagonTwo
