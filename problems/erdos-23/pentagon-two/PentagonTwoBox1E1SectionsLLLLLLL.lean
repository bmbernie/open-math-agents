import PentagonTwoBox1E1SectionsLLLLLLLL
import PentagonTwoBox1E1SectionsLLLLLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLLLLLLL : BoxCertificate := .branch false 3 certPentagonTwoBox1E1SectionsLLLLLLLL certPentagonTwoBox1E1SectionsLLLLLLLR

theorem checkPentagonTwoBox1E1SectionsLLLLLLL : certPentagonTwoBox1E1SectionsLLLLLLL.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[2, 2, 2, 4, 2], #v[4, 2, 2, 4, 2]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsLLLLLLLL checkPentagonTwoBox1E1SectionsLLLLLLLR

end Erdos23PentagonTwo
