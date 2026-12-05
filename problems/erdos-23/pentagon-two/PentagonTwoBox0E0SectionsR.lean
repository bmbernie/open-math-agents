import PentagonTwoBox0E0SectionsRL
import PentagonTwoBox0E0SectionsRR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E0SectionsR : BoxCertificate := .branch false 3 certPentagonTwoBox0E0SectionsRL certPentagonTwoBox0E0SectionsRR

theorem checkPentagonTwoBox0E0SectionsR : certPentagonTwoBox0E0SectionsR.checks ![4, 5, 4, 5, 5] 0
    (#v[0, 3, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 5, 4, 5, 5], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E0SectionsRL checkPentagonTwoBox0E0SectionsRR

end Erdos23PentagonTwo
