import PentagonTwoBox1E1SectionsLLLLLLL
import PentagonTwoBox1E1SectionsLLLLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLLLLLL : BoxCertificate := .branch false 0 certPentagonTwoBox1E1SectionsLLLLLLL certPentagonTwoBox1E1SectionsLLLLLLR

theorem checkPentagonTwoBox1E1SectionsLLLLLL : certPentagonTwoBox1E1SectionsLLLLLL.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 2, 4, 2], #v[4, 2, 2, 4, 2]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsLLLLLLL checkPentagonTwoBox1E1SectionsLLLLLLR

end Erdos23PentagonTwo
