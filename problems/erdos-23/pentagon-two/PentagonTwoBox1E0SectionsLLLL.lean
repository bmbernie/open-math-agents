import PentagonTwoBox1E0SectionsLLLLL
import PentagonTwoBox1E0SectionsLLLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E0SectionsLLLL : BoxCertificate := .branch true 2 certPentagonTwoBox1E0SectionsLLLLL certPentagonTwoBox1E0SectionsLLLLR

theorem checkPentagonTwoBox1E0SectionsLLLL : certPentagonTwoBox1E0SectionsLLLL.checks ![4, 5, 5, 4, 5] 0
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 2, 4, 2], #v[4, 2, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E0SectionsLLLLL checkPentagonTwoBox1E0SectionsLLLLR

end Erdos23PentagonTwo
