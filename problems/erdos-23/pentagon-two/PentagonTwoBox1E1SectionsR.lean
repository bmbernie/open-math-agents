import PentagonTwoBox1E1SectionsRL
import PentagonTwoBox1E1SectionsRR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsR : BoxCertificate := .branch false 2 certPentagonTwoBox1E1SectionsRL certPentagonTwoBox1E1SectionsRR

theorem checkPentagonTwoBox1E1SectionsR : certPentagonTwoBox1E1SectionsR.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 3, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 5, 5, 4, 5], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsRL checkPentagonTwoBox1E1SectionsRR

end Erdos23PentagonTwo
