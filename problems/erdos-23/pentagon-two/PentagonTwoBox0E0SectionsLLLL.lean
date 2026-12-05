import PentagonTwoBox0E0SectionsLLLLL
import PentagonTwoBox0E0SectionsLLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E0SectionsLLLL : BoxCertificate := .branch true 3 certPentagonTwoBox0E0SectionsLLLLL certPentagonTwoBox0E0SectionsLLLLR

theorem checkPentagonTwoBox0E0SectionsLLLL : certPentagonTwoBox0E0SectionsLLLL.checks ![4, 5, 4, 5, 5] 0
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 2, 2], #v[4, 2, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E0SectionsLLLLL checkPentagonTwoBox0E0SectionsLLLLR

end Erdos23PentagonTwo
