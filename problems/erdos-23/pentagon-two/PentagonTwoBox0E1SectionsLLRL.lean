import PentagonTwoBox0E1SectionsLLRLL
import PentagonTwoBox0E1SectionsLLRLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsLLRL : BoxCertificate := .branch true 3 certPentagonTwoBox0E1SectionsLLRLL certPentagonTwoBox0E1SectionsLLRLR

theorem checkPentagonTwoBox0E1SectionsLLRL : certPentagonTwoBox0E1SectionsLLRL.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 0, 0, 0, 3], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 2, 5], #v[4, 2, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsLLRLL checkPentagonTwoBox0E1SectionsLLRLR

end Erdos23PentagonTwo
