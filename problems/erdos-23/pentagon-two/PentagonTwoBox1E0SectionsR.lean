import PentagonTwoBox1E0SectionsRL
import PentagonTwoBox1E0SectionsRR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E0SectionsR : BoxCertificate := .branch false 2 certPentagonTwoBox1E0SectionsRL certPentagonTwoBox1E0SectionsRR

theorem checkPentagonTwoBox1E0SectionsR : certPentagonTwoBox1E0SectionsR.checks ![4, 5, 5, 4, 5] 0
    (#v[0, 3, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 5, 5, 4, 5], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E0SectionsRL checkPentagonTwoBox1E0SectionsRR

end Erdos23PentagonTwo
