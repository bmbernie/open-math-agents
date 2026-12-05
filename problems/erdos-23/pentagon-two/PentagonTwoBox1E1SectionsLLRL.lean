import PentagonTwoBox1E1SectionsLLRLL
import PentagonTwoBox1E1SectionsLLRLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLLRL : BoxCertificate := .branch true 2 certPentagonTwoBox1E1SectionsLLRLL certPentagonTwoBox1E1SectionsLLRLR

theorem checkPentagonTwoBox1E1SectionsLLRL : certPentagonTwoBox1E1SectionsLLRL.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 0, 0, 3], #v[0, 0, 0, 0, 0]) (#v[4, 2, 2, 4, 5], #v[4, 2, 5, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsLLRLL checkPentagonTwoBox1E1SectionsLLRLR

end Erdos23PentagonTwo
