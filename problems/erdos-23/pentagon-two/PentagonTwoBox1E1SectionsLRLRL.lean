import PentagonTwoBox1E1SectionsLRLRLL
import PentagonTwoBox1E1SectionsLRLRLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLRLRL : BoxCertificate := .branch true 4 certPentagonTwoBox1E1SectionsLRLRLL certPentagonTwoBox1E1SectionsLRLRLR

theorem checkPentagonTwoBox1E1SectionsLRLRL : certPentagonTwoBox1E1SectionsLRLRL.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 3, 0, 0], #v[0, 3, 0, 0, 0]) (#v[4, 2, 5, 4, 2], #v[4, 5, 2, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsLRLRLL checkPentagonTwoBox1E1SectionsLRLRLR

end Erdos23PentagonTwo
