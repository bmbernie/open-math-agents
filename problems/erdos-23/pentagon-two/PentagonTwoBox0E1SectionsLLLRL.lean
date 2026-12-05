import PentagonTwoBox0E1SectionsLLLRLL
import PentagonTwoBox0E1SectionsLLLRLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsLLLRL : BoxCertificate := .branch true 4 certPentagonTwoBox0E1SectionsLLLRLL certPentagonTwoBox0E1SectionsLLLRLR

theorem checkPentagonTwoBox0E1SectionsLLLRL : certPentagonTwoBox0E1SectionsLLLRL.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 3, 0, 0, 0]) (#v[4, 2, 4, 2, 2], #v[4, 5, 4, 2, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsLLLRLL checkPentagonTwoBox0E1SectionsLLLRLR

end Erdos23PentagonTwo
