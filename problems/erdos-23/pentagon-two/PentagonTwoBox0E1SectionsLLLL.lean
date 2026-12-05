import PentagonTwoBox0E1SectionsLLLLL
import PentagonTwoBox0E1SectionsLLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsLLLL : BoxCertificate := .branch true 3 certPentagonTwoBox0E1SectionsLLLLL certPentagonTwoBox0E1SectionsLLLLR

theorem checkPentagonTwoBox0E1SectionsLLLL : certPentagonTwoBox0E1SectionsLLLL.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 2, 2], #v[4, 2, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsLLLLL checkPentagonTwoBox0E1SectionsLLLLR

end Erdos23PentagonTwo
