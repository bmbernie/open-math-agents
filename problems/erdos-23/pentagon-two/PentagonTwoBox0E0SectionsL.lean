import PentagonTwoBox0E0SectionsLL
import PentagonTwoBox0E0SectionsLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E0SectionsL : BoxCertificate := .branch false 3 certPentagonTwoBox0E0SectionsLL certPentagonTwoBox0E0SectionsLR

theorem checkPentagonTwoBox0E0SectionsL : certPentagonTwoBox0E0SectionsL.checks ![4, 5, 4, 5, 5] 0
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 5, 5], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E0SectionsLL checkPentagonTwoBox0E0SectionsLR

end Erdos23PentagonTwo
