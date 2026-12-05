import PentagonTwoBox0E1SectionsLLRL
import PentagonTwoBox0E1SectionsLLRR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsLLR : BoxCertificate := .branch true 1 certPentagonTwoBox0E1SectionsLLRL certPentagonTwoBox0E1SectionsLLRR

theorem checkPentagonTwoBox0E1SectionsLLR : certPentagonTwoBox0E1SectionsLLR.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 0, 0, 0, 3], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 2, 5], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsLLRL checkPentagonTwoBox0E1SectionsLLRR

end Erdos23PentagonTwo
