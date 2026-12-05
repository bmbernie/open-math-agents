import PentagonTwoBox1E1SectionsLLLRL
import PentagonTwoBox1E1SectionsLLLRR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLLLR : BoxCertificate := .branch true 2 certPentagonTwoBox1E1SectionsLLLRL certPentagonTwoBox1E1SectionsLLLRR

theorem checkPentagonTwoBox1E1SectionsLLLR : certPentagonTwoBox1E1SectionsLLLR.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 3, 0, 0, 0]) (#v[4, 2, 2, 4, 2], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsLLLRL checkPentagonTwoBox1E1SectionsLLLRR

end Erdos23PentagonTwo
