import PentagonTwoBox0E1SectionsLLL
import PentagonTwoBox0E1SectionsLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsLL : BoxCertificate := .branch false 4 certPentagonTwoBox0E1SectionsLLL certPentagonTwoBox0E1SectionsLLR

theorem checkPentagonTwoBox0E1SectionsLL : certPentagonTwoBox0E1SectionsLL.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 2, 5], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsLLL checkPentagonTwoBox0E1SectionsLLR

end Erdos23PentagonTwo
