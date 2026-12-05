import PentagonTwoBox1E0SectionsLL
import PentagonTwoBox1E0SectionsLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E0SectionsL : BoxCertificate := .branch false 2 certPentagonTwoBox1E0SectionsLL certPentagonTwoBox1E0SectionsLR

theorem checkPentagonTwoBox1E0SectionsL : certPentagonTwoBox1E0SectionsL.checks ![4, 5, 5, 4, 5] 0
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 2, 5, 4, 5], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E0SectionsLL checkPentagonTwoBox1E0SectionsLR

end Erdos23PentagonTwo
