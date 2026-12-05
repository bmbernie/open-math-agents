import PentagonTwoBox1E1SectionsLLLRLL
import PentagonTwoBox1E1SectionsLLLRLR

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLLLRL : BoxCertificate := .branch true 4 certPentagonTwoBox1E1SectionsLLLRLL certPentagonTwoBox1E1SectionsLLLRLR

theorem checkPentagonTwoBox1E1SectionsLLLRL : certPentagonTwoBox1E1SectionsLLLRL.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 3, 0, 0, 0]) (#v[4, 2, 2, 4, 2], #v[4, 5, 2, 4, 5]) = true := by
  exact BoxCertificate.check_branch checkPentagonTwoBox1E1SectionsLLLRLL checkPentagonTwoBox1E1SectionsLLLRLR

end Erdos23PentagonTwo
