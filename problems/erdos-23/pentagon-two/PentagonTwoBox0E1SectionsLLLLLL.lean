import PentagonTwoBox0E1SectionsLLLLLLL
import PentagonTwoBox0E1SectionsLLLLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsLLLLLL : BoxCertificate := .branch false 0 certPentagonTwoBox0E1SectionsLLLLLLL certPentagonTwoBox0E1SectionsLLLLLLR

theorem checkPentagonTwoBox0E1SectionsLLLLLL : certPentagonTwoBox0E1SectionsLLLLLL.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 2, 2], #v[4, 2, 4, 2, 2]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsLLLLLLL checkPentagonTwoBox0E1SectionsLLLLLLR

end Erdos23PentagonTwo
