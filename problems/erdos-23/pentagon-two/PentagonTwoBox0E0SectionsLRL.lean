import PentagonTwoBox0E0SectionsLRLL
import PentagonTwoBox0E0SectionsLRLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E0SectionsLRL : BoxCertificate := .branch true 1 certPentagonTwoBox0E0SectionsLRLL certPentagonTwoBox0E0SectionsLRLR

theorem checkPentagonTwoBox0E0SectionsLRL : certPentagonTwoBox0E0SectionsLRL.checks ![4, 5, 4, 5, 5] 0
    (#v[0, 0, 0, 3, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 5, 2], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E0SectionsLRLL checkPentagonTwoBox0E0SectionsLRLR

end Erdos23PentagonTwo
