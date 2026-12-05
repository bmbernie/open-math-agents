import PentagonTwoBox1E1SectionsLL
import PentagonTwoBox1E1SectionsLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsL : BoxCertificate := .branch false 2 certPentagonTwoBox1E1SectionsLL certPentagonTwoBox1E1SectionsLR

theorem checkPentagonTwoBox1E1SectionsL : certPentagonTwoBox1E1SectionsL.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 5, 4, 5], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsLL checkPentagonTwoBox1E1SectionsLR

end Erdos23PentagonTwo
