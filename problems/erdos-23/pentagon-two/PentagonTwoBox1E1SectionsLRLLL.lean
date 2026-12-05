import PentagonTwoBox1E1SectionsLRLLLL
import PentagonTwoBox1E1SectionsLRLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLRLLL : BoxCertificate := .branch true 4 certPentagonTwoBox1E1SectionsLRLLLL certPentagonTwoBox1E1SectionsLRLLLR

theorem checkPentagonTwoBox1E1SectionsLRLLL : certPentagonTwoBox1E1SectionsLRLLL.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 3, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 5, 4, 2], #v[4, 2, 2, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsLRLLLL checkPentagonTwoBox1E1SectionsLRLLLR

end Erdos23PentagonTwo
