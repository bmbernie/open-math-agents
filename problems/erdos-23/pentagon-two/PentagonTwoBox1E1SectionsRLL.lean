import PentagonTwoBox1E1SectionsRLLL
import PentagonTwoBox1E1SectionsRLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsRLL : BoxCertificate := .branch true 1 certPentagonTwoBox1E1SectionsRLLL certPentagonTwoBox1E1SectionsRLLR

theorem checkPentagonTwoBox1E1SectionsRLL : certPentagonTwoBox1E1SectionsRLL.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 3, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 5, 2, 4, 2], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsRLLL checkPentagonTwoBox1E1SectionsRLLR

end Erdos23PentagonTwo
