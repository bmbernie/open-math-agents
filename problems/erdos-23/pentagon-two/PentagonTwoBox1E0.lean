import PentagonTwoBox1E0Sections

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def pentagonTwoCert1_0 : BoxCertificate := certPentagonTwoBox1E0Sections

theorem checkedBox1_0 : pentagonTwoCert1_0.checkRow ![4, 5, 5, 4, 5] 0 = true :=
  checkPentagonTwoBox1E0Sections

end Erdos23PentagonTwo
