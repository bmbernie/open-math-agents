import PentagonTwoBox0E1SectionsRLL
import PentagonTwoBox0E1SectionsRLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsRL : BoxCertificate := .branch false 4 certPentagonTwoBox0E1SectionsRLL certPentagonTwoBox0E1SectionsRLR

theorem checkPentagonTwoBox0E1SectionsRL : certPentagonTwoBox0E1SectionsRL.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 3, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 5, 4, 2, 5], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsRLL checkPentagonTwoBox0E1SectionsRLR

end Erdos23PentagonTwo
