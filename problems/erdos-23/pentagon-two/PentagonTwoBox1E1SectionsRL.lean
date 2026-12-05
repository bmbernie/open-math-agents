import PentagonTwoBox1E1SectionsRLL
import PentagonTwoBox1E1SectionsRLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsRL : BoxCertificate := .branch false 4 certPentagonTwoBox1E1SectionsRLL certPentagonTwoBox1E1SectionsRLR

theorem checkPentagonTwoBox1E1SectionsRL : certPentagonTwoBox1E1SectionsRL.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 3, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 5, 2, 4, 5], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsRLL checkPentagonTwoBox1E1SectionsRLR

end Erdos23PentagonTwo
