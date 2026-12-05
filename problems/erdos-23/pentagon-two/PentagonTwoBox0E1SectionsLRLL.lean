import PentagonTwoBox0E1SectionsLRLLL
import PentagonTwoBox0E1SectionsLRLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsLRLL : BoxCertificate := .branch true 3 certPentagonTwoBox0E1SectionsLRLLL certPentagonTwoBox0E1SectionsLRLLR

theorem checkPentagonTwoBox0E1SectionsLRLL : certPentagonTwoBox0E1SectionsLRLL.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 0, 0, 3, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 5, 2], #v[4, 2, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsLRLLL checkPentagonTwoBox0E1SectionsLRLLR

end Erdos23PentagonTwo
