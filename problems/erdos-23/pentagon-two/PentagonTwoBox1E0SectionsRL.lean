import PentagonTwoBox1E0SectionsRLL
import PentagonTwoBox1E0SectionsRLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E0SectionsRL : BoxCertificate := .branch false 4 certPentagonTwoBox1E0SectionsRLL certPentagonTwoBox1E0SectionsRLR

theorem checkPentagonTwoBox1E0SectionsRL : certPentagonTwoBox1E0SectionsRL.checks ![4, 5, 5, 4, 5] 0
    (#v[0, 3, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 5, 2, 4, 5], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E0SectionsRLL checkPentagonTwoBox1E0SectionsRLR

end Erdos23PentagonTwo
