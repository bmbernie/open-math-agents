import PentagonTwoBox1E0SectionsLRL
import PentagonTwoBox1E0SectionsLRR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E0SectionsLR : BoxCertificate := .branch false 4 certPentagonTwoBox1E0SectionsLRL certPentagonTwoBox1E0SectionsLRR

theorem checkPentagonTwoBox1E0SectionsLR : certPentagonTwoBox1E0SectionsLR.checks ![4, 5, 5, 4, 5] 0
    (#v[0, 0, 3, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 5, 4, 5], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E0SectionsLRL checkPentagonTwoBox1E0SectionsLRR

end Erdos23PentagonTwo
