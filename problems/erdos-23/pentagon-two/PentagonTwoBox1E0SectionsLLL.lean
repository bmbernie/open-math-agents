import PentagonTwoBox1E0SectionsLLLL
import PentagonTwoBox1E0SectionsLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E0SectionsLLL : BoxCertificate := .branch true 1 certPentagonTwoBox1E0SectionsLLLL certPentagonTwoBox1E0SectionsLLLR

theorem checkPentagonTwoBox1E0SectionsLLL : certPentagonTwoBox1E0SectionsLLL.checks ![4, 5, 5, 4, 5] 0
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 2, 4, 2], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E0SectionsLLLL checkPentagonTwoBox1E0SectionsLLLR

end Erdos23PentagonTwo
