import PentagonTwoBox0E0SectionsLLRL
import PentagonTwoBox0E0SectionsLLRR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E0SectionsLLR : BoxCertificate := .branch true 1 certPentagonTwoBox0E0SectionsLLRL certPentagonTwoBox0E0SectionsLLRR

theorem checkPentagonTwoBox0E0SectionsLLR : certPentagonTwoBox0E0SectionsLLR.checks ![4, 5, 4, 5, 5] 0
    (#v[0, 0, 0, 0, 3], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 2, 5], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E0SectionsLLRL checkPentagonTwoBox0E0SectionsLLRR

end Erdos23PentagonTwo
