import PentagonTwoBox0E1SectionsLLLLLL
import PentagonTwoBox0E1SectionsLLLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsLLLLL : BoxCertificate := .branch true 4 certPentagonTwoBox0E1SectionsLLLLLL certPentagonTwoBox0E1SectionsLLLLLR

theorem checkPentagonTwoBox0E1SectionsLLLLL : certPentagonTwoBox0E1SectionsLLLLL.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 2, 2], #v[4, 2, 4, 2, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsLLLLLL checkPentagonTwoBox0E1SectionsLLLLLR

end Erdos23PentagonTwo
