import PentagonTwoBox1E0SectionsRLLL
import PentagonTwoBox1E0SectionsRLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E0SectionsRLL : BoxCertificate := .branch true 1 certPentagonTwoBox1E0SectionsRLLL certPentagonTwoBox1E0SectionsRLLR

theorem checkPentagonTwoBox1E0SectionsRLL : certPentagonTwoBox1E0SectionsRLL.checks ![4, 5, 5, 4, 5] 0
    (#v[0, 3, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 5, 2, 4, 2], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E0SectionsRLLL checkPentagonTwoBox1E0SectionsRLLR

end Erdos23PentagonTwo
