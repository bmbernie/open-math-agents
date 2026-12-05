import PentagonTwoBox1E1SectionsLRLL
import PentagonTwoBox1E1SectionsLRLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLRL : BoxCertificate := .branch true 1 certPentagonTwoBox1E1SectionsLRLL certPentagonTwoBox1E1SectionsLRLR

theorem checkPentagonTwoBox1E1SectionsLRL : certPentagonTwoBox1E1SectionsLRL.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 3, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 5, 4, 2], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsLRLL checkPentagonTwoBox1E1SectionsLRLR

end Erdos23PentagonTwo
