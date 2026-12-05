import PentagonTwoBox1E1SectionsLLLLL
import PentagonTwoBox1E1SectionsLLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLLLL : BoxCertificate := .branch true 2 certPentagonTwoBox1E1SectionsLLLLL certPentagonTwoBox1E1SectionsLLLLR

theorem checkPentagonTwoBox1E1SectionsLLLL : certPentagonTwoBox1E1SectionsLLLL.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 2, 4, 2], #v[4, 2, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsLLLLL checkPentagonTwoBox1E1SectionsLLLLR

end Erdos23PentagonTwo
