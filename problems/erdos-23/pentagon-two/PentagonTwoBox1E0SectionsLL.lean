import PentagonTwoBox1E0SectionsLLL
import PentagonTwoBox1E0SectionsLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E0SectionsLL : BoxCertificate := .branch false 4 certPentagonTwoBox1E0SectionsLLL certPentagonTwoBox1E0SectionsLLR

theorem checkPentagonTwoBox1E0SectionsLL : certPentagonTwoBox1E0SectionsLL.checks ![4, 5, 5, 4, 5] 0
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 2, 4, 5], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E0SectionsLLL checkPentagonTwoBox1E0SectionsLLR

end Erdos23PentagonTwo
