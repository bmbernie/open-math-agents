import PentagonTwoBox1E1Sections

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert1_1 : BoxCertificate := certPentagonTwoBox1E1Sections

theorem checkedBox1_1 : pentagonTwoCert1_1.checkRow ![4, 5, 5, 4, 5] 1 = true :=
  checkPentagonTwoBox1E1Sections

end Erdos23PentagonTwo
