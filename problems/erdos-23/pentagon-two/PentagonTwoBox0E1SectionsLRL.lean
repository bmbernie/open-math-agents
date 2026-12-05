import PentagonTwoBox0E1SectionsLRLL
import PentagonTwoBox0E1SectionsLRLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsLRL : BoxCertificate := .branch true 1 certPentagonTwoBox0E1SectionsLRLL certPentagonTwoBox0E1SectionsLRLR

theorem checkPentagonTwoBox0E1SectionsLRL : certPentagonTwoBox0E1SectionsLRL.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 0, 0, 3, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 5, 2], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsLRLL checkPentagonTwoBox0E1SectionsLRLR

end Erdos23PentagonTwo
