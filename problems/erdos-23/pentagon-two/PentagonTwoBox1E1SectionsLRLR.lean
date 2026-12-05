import PentagonTwoBox1E1SectionsLRLRL
import PentagonTwoBox1E1SectionsLRLRR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLRLR : BoxCertificate := .branch true 2 certPentagonTwoBox1E1SectionsLRLRL certPentagonTwoBox1E1SectionsLRLRR

theorem checkPentagonTwoBox1E1SectionsLRLR : certPentagonTwoBox1E1SectionsLRLR.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 3, 0, 0], #v[0, 3, 0, 0, 0]) (#v[4, 2, 5, 4, 2], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsLRLRL checkPentagonTwoBox1E1SectionsLRLRR

end Erdos23PentagonTwo
