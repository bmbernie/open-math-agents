import PentagonTwoBox1E1SectionsL
import PentagonTwoBox1E1SectionsR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1Sections : BoxCertificate := .branch false 1 certPentagonTwoBox1E1SectionsL certPentagonTwoBox1E1SectionsR

theorem checkPentagonTwoBox1E1Sections : certPentagonTwoBox1E1Sections.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 5, 5, 4, 5], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsL checkPentagonTwoBox1E1SectionsR

end Erdos23PentagonTwo
