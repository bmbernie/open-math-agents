import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLRLLR : BoxCertificate :=
  .adjacent 2

theorem checkPentagonTwoBox1E1SectionsLRLLR : certPentagonTwoBox1E1SectionsLRLLR.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 3, 0, 0], #v[0, 0, 3, 0, 0]) (#v[4, 2, 5, 4, 2], #v[4, 2, 5, 4, 5]) = true := by
  decide +kernel

end Erdos23PentagonTwo
