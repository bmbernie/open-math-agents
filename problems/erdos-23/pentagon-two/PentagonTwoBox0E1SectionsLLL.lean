import PentagonTwoBox0E1SectionsLLLL
import PentagonTwoBox0E1SectionsLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsLLL : BoxCertificate := .branch true 1 certPentagonTwoBox0E1SectionsLLLL certPentagonTwoBox0E1SectionsLLLR

theorem checkPentagonTwoBox0E1SectionsLLL : certPentagonTwoBox0E1SectionsLLL.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 2, 2], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsLLLL checkPentagonTwoBox0E1SectionsLLLR

end Erdos23PentagonTwo
