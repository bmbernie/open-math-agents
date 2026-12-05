import PentagonTwoBox0E0SectionsLLL
import PentagonTwoBox0E0SectionsLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E0SectionsLL : BoxCertificate := .branch false 4 certPentagonTwoBox0E0SectionsLLL certPentagonTwoBox0E0SectionsLLR

theorem checkPentagonTwoBox0E0SectionsLL : certPentagonTwoBox0E0SectionsLL.checks ![4, 5, 4, 5, 5] 0
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 2, 5], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E0SectionsLLL checkPentagonTwoBox0E0SectionsLLR

end Erdos23PentagonTwo
