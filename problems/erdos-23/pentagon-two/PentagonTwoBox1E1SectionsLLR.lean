import PentagonTwoBox1E1SectionsLLRL
import PentagonTwoBox1E1SectionsLLRR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLLR : BoxCertificate := .branch true 1 certPentagonTwoBox1E1SectionsLLRL certPentagonTwoBox1E1SectionsLLRR

theorem checkPentagonTwoBox1E1SectionsLLR : certPentagonTwoBox1E1SectionsLLR.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 0, 0, 3], #v[0, 0, 0, 0, 0]) (#v[4, 2, 2, 4, 5], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsLLRL checkPentagonTwoBox1E1SectionsLLRR

end Erdos23PentagonTwo
