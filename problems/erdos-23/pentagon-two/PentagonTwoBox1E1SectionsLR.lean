import PentagonTwoBox1E1SectionsLRL
import PentagonTwoBox1E1SectionsLRR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLR : BoxCertificate := .branch false 4 certPentagonTwoBox1E1SectionsLRL certPentagonTwoBox1E1SectionsLRR

theorem checkPentagonTwoBox1E1SectionsLR : certPentagonTwoBox1E1SectionsLR.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 3, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 5, 4, 5], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsLRL checkPentagonTwoBox1E1SectionsLRR

end Erdos23PentagonTwo
