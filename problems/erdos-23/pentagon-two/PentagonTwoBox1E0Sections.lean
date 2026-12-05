import PentagonTwoBox1E0SectionsL
import PentagonTwoBox1E0SectionsR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E0Sections : BoxCertificate := .branch false 1 certPentagonTwoBox1E0SectionsL certPentagonTwoBox1E0SectionsR

theorem checkPentagonTwoBox1E0Sections : certPentagonTwoBox1E0Sections.checks ![4, 5, 5, 4, 5] 0
    (#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 5, 5, 4, 5], #v[4, 5, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E0SectionsL checkPentagonTwoBox1E0SectionsR

end Erdos23PentagonTwo
