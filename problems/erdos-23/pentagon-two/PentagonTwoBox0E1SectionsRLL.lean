import PentagonTwoBox0E1SectionsRLLL
import PentagonTwoBox0E1SectionsRLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsRLL : BoxCertificate := .branch true 1 certPentagonTwoBox0E1SectionsRLLL certPentagonTwoBox0E1SectionsRLLR

theorem checkPentagonTwoBox0E1SectionsRLL : certPentagonTwoBox0E1SectionsRLL.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 3, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 5, 4, 2, 2], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsRLLL checkPentagonTwoBox0E1SectionsRLLR

end Erdos23PentagonTwo
