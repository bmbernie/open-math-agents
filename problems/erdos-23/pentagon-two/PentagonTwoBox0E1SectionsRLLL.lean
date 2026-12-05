import PentagonTwoBox0E1SectionsRLLLL
import PentagonTwoBox0E1SectionsRLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsRLLL : BoxCertificate := .branch true 3 certPentagonTwoBox0E1SectionsRLLLL certPentagonTwoBox0E1SectionsRLLLR

theorem checkPentagonTwoBox0E1SectionsRLLL : certPentagonTwoBox0E1SectionsRLLL.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 3, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 5, 4, 2, 2], #v[4, 2, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsRLLLL checkPentagonTwoBox0E1SectionsRLLLR

end Erdos23PentagonTwo
