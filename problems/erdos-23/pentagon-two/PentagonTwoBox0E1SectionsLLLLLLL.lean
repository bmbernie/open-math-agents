import PentagonTwoBox0E1SectionsLLLLLLLL
import PentagonTwoBox0E1SectionsLLLLLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsLLLLLLL : BoxCertificate := .branch false 2 certPentagonTwoBox0E1SectionsLLLLLLLL certPentagonTwoBox0E1SectionsLLLLLLLR

theorem checkPentagonTwoBox0E1SectionsLLLLLLL : certPentagonTwoBox0E1SectionsLLLLLLL.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[2, 2, 4, 2, 2], #v[4, 2, 4, 2, 2]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsLLLLLLLL checkPentagonTwoBox0E1SectionsLLLLLLLR

end Erdos23PentagonTwo
