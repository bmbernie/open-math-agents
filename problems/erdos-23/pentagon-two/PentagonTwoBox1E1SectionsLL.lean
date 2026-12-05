import PentagonTwoBox1E1SectionsLLL
import PentagonTwoBox1E1SectionsLLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLL : BoxCertificate := .branch false 4 certPentagonTwoBox1E1SectionsLLL certPentagonTwoBox1E1SectionsLLR

theorem checkPentagonTwoBox1E1SectionsLL : certPentagonTwoBox1E1SectionsLL.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 2, 4, 5], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsLLL checkPentagonTwoBox1E1SectionsLLR

end Erdos23PentagonTwo
