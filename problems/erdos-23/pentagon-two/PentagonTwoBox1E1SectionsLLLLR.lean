import PentagonTwoBox1E1SectionsLLLLRL
import PentagonTwoBox1E1SectionsLLLLRR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLLLLR : BoxCertificate := .branch true 4 certPentagonTwoBox1E1SectionsLLLLRL certPentagonTwoBox1E1SectionsLLLLRR

theorem checkPentagonTwoBox1E1SectionsLLLLR : certPentagonTwoBox1E1SectionsLLLLR.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 0, 3, 0, 0]) (#v[4, 2, 2, 4, 2], #v[4, 2, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsLLLLRL checkPentagonTwoBox1E1SectionsLLLLRR

end Erdos23PentagonTwo
