import PentagonTwoBox0E1SectionsL
import PentagonTwoBox0E1SectionsR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1Sections : BoxCertificate := .branch false 1 certPentagonTwoBox0E1SectionsL certPentagonTwoBox0E1SectionsR

theorem checkPentagonTwoBox0E1Sections : certPentagonTwoBox0E1Sections.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 5, 4, 5, 5], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E1SectionsL checkPentagonTwoBox0E1SectionsR

end Erdos23PentagonTwo
