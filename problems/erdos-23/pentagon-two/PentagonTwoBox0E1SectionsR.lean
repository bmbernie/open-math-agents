import PentagonTwoBox0E1SectionsRL
import PentagonTwoBox0E1SectionsRR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsR : BoxCertificate := .branch false 3 certPentagonTwoBox0E1SectionsRL certPentagonTwoBox0E1SectionsRR

theorem checkPentagonTwoBox0E1SectionsR : certPentagonTwoBox0E1SectionsR.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 3, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 5, 4, 5, 5], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsRL checkPentagonTwoBox0E1SectionsRR

end Erdos23PentagonTwo
