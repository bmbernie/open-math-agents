import PentagonTwoBox0E0SectionsL
import PentagonTwoBox0E0SectionsR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E0Sections : BoxCertificate := .branch false 1 certPentagonTwoBox0E0SectionsL certPentagonTwoBox0E0SectionsR

theorem checkPentagonTwoBox0E0Sections : certPentagonTwoBox0E0Sections.checks ![4, 5, 4, 5, 5] 0
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 5, 4, 5, 5], #v[4, 5, 4, 5, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox0E0SectionsL checkPentagonTwoBox0E0SectionsR

end Erdos23PentagonTwo
