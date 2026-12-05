import PentagonTwoBox0E0SectionsLLLL
import PentagonTwoBox0E0SectionsLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E0SectionsLLL : BoxCertificate := .branch true 1 certPentagonTwoBox0E0SectionsLLLL certPentagonTwoBox0E0SectionsLLLR

theorem checkPentagonTwoBox0E0SectionsLLL : certPentagonTwoBox0E0SectionsLLL.checks ![4, 5, 4, 5, 5] 0
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 2, 2], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E0SectionsLLLL checkPentagonTwoBox0E0SectionsLLLR

end Erdos23PentagonTwo
