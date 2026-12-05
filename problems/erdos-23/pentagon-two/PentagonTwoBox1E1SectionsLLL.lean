import PentagonTwoBox1E1SectionsLLLL
import PentagonTwoBox1E1SectionsLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLLL : BoxCertificate := .branch true 1 certPentagonTwoBox1E1SectionsLLLL certPentagonTwoBox1E1SectionsLLLR

theorem checkPentagonTwoBox1E1SectionsLLL : certPentagonTwoBox1E1SectionsLLL.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 2, 4, 2], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsLLLL checkPentagonTwoBox1E1SectionsLLLR

end Erdos23PentagonTwo
