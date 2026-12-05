import PentagonTwoBox1E1SectionsLLLLLLLLL
import PentagonTwoBox1E1SectionsLLLLLLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLLLLLLLL : BoxCertificate := .branch true 0 certPentagonTwoBox1E1SectionsLLLLLLLLL certPentagonTwoBox1E1SectionsLLLLLLLLR

theorem checkPentagonTwoBox1E1SectionsLLLLLLLL : certPentagonTwoBox1E1SectionsLLLLLLLL.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[2, 2, 2, 2, 2], #v[4, 2, 2, 4, 2]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsLLLLLLLLL checkPentagonTwoBox1E1SectionsLLLLLLLLR

end Erdos23PentagonTwo
