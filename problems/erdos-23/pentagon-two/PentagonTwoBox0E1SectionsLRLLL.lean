import PentagonTwoBox0E1SectionsLRLLLL
import PentagonTwoBox0E1SectionsLRLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsLRLLL : BoxCertificate := .branch true 4 certPentagonTwoBox0E1SectionsLRLLLL certPentagonTwoBox0E1SectionsLRLLLR

theorem checkPentagonTwoBox0E1SectionsLRLLL : certPentagonTwoBox0E1SectionsLRLLL.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 0, 0, 3, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 5, 2], #v[4, 2, 4, 2, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsLRLLLL checkPentagonTwoBox0E1SectionsLRLLLR

end Erdos23PentagonTwo
