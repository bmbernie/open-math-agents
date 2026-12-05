import PentagonTwoBox0E0SectionsRLL
import PentagonTwoBox0E0SectionsRLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E0SectionsRL : BoxCertificate := .branch false 4 certPentagonTwoBox0E0SectionsRLL certPentagonTwoBox0E0SectionsRLR

theorem checkPentagonTwoBox0E0SectionsRL : certPentagonTwoBox0E0SectionsRL.checks ![4, 5, 4, 5, 5] 0
    (#v[0, 3, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 5, 4, 2, 5], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E0SectionsRLL checkPentagonTwoBox0E0SectionsRLR

end Erdos23PentagonTwo
