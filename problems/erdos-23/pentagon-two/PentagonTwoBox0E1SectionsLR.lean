import PentagonTwoBox0E1SectionsLRL
import PentagonTwoBox0E1SectionsLRR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsLR : BoxCertificate := .branch false 4 certPentagonTwoBox0E1SectionsLRL certPentagonTwoBox0E1SectionsLRR

theorem checkPentagonTwoBox0E1SectionsLR : certPentagonTwoBox0E1SectionsLR.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 0, 0, 3, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 5, 5], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsLRL checkPentagonTwoBox0E1SectionsLRR

end Erdos23PentagonTwo
