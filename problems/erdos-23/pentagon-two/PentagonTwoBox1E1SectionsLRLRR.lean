import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLRLRR : BoxCertificate :=
  .adjacent 2

theorem checkPentagonTwoBox1E1SectionsLRLRR : certPentagonTwoBox1E1SectionsLRLRR.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 3, 0, 0], #v[0, 3, 3, 0, 0]) (#v[4, 2, 5, 4, 2], #v[4, 5, 5, 4, 5]) = true := by
  decide +kernel

end Erdos23PentagonTwo
