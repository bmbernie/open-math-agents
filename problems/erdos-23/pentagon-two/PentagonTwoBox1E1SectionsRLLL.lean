import PentagonTwoBox1E1SectionsRLLLL
import PentagonTwoBox1E1SectionsRLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsRLLL : BoxCertificate := .branch true 2 certPentagonTwoBox1E1SectionsRLLLL certPentagonTwoBox1E1SectionsRLLLR

theorem checkPentagonTwoBox1E1SectionsRLLL : certPentagonTwoBox1E1SectionsRLLL.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 3, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 5, 2, 4, 2], #v[4, 2, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsRLLLL checkPentagonTwoBox1E1SectionsRLLLR

end Erdos23PentagonTwo
