import PentagonTwoBox1E0SectionsLRLL
import PentagonTwoBox1E0SectionsLRLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E0SectionsLRL : BoxCertificate := .branch true 1 certPentagonTwoBox1E0SectionsLRLL certPentagonTwoBox1E0SectionsLRLR

theorem checkPentagonTwoBox1E0SectionsLRL : certPentagonTwoBox1E0SectionsLRL.checks ![4, 5, 5, 4, 5] 0
    (#v[0, 0, 3, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 5, 4, 2], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E0SectionsLRLL checkPentagonTwoBox1E0SectionsLRLR

end Erdos23PentagonTwo
