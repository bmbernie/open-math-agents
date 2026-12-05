import PentagonTwoBox0E1SectionsLLLRL
import PentagonTwoBox0E1SectionsLLLRR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsLLLR : BoxCertificate := .branch true 3 certPentagonTwoBox0E1SectionsLLLRL certPentagonTwoBox0E1SectionsLLLRR

theorem checkPentagonTwoBox0E1SectionsLLLR : certPentagonTwoBox0E1SectionsLLLR.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 3, 0, 0, 0]) (#v[4, 2, 4, 2, 2], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsLLLRL checkPentagonTwoBox0E1SectionsLLLRR

end Erdos23PentagonTwo
