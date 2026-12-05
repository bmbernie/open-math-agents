import PentagonTwoBox0E0SectionsLRL
import PentagonTwoBox0E0SectionsLRR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E0SectionsLR : BoxCertificate := .branch false 4 certPentagonTwoBox0E0SectionsLRL certPentagonTwoBox0E0SectionsLRR

theorem checkPentagonTwoBox0E0SectionsLR : certPentagonTwoBox0E0SectionsLR.checks ![4, 5, 4, 5, 5] 0
    (#v[0, 0, 0, 3, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 5, 5], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E0SectionsLRL checkPentagonTwoBox0E0SectionsLRR

end Erdos23PentagonTwo
