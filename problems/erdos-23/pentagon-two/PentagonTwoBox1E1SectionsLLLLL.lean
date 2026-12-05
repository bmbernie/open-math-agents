import PentagonTwoBox1E1SectionsLLLLLL
import PentagonTwoBox1E1SectionsLLLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLLLLL : BoxCertificate := .branch true 4 certPentagonTwoBox1E1SectionsLLLLLL certPentagonTwoBox1E1SectionsLLLLLR

theorem checkPentagonTwoBox1E1SectionsLLLLL : certPentagonTwoBox1E1SectionsLLLLL.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 2, 4, 2], #v[4, 2, 2, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsLLLLLL checkPentagonTwoBox1E1SectionsLLLLLR

end Erdos23PentagonTwo
