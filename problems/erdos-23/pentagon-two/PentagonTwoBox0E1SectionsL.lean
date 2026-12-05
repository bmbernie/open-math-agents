import PentagonTwoBox0E1SectionsLL
import PentagonTwoBox0E1SectionsLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsL : BoxCertificate := .branch false 3 certPentagonTwoBox0E1SectionsLL certPentagonTwoBox0E1SectionsLR

theorem checkPentagonTwoBox0E1SectionsL : certPentagonTwoBox0E1SectionsL.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 5, 5], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsLL checkPentagonTwoBox0E1SectionsLR

end Erdos23PentagonTwo
