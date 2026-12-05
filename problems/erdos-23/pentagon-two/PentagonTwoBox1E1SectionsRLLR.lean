import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsRLLR : BoxCertificate :=
  .adjacent 1

theorem checkPentagonTwoBox1E1SectionsRLLR : certPentagonTwoBox1E1SectionsRLLR.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 3, 0, 0, 0], #v[0, 3, 0, 0, 0]) (#v[4, 5, 2, 4, 2], #v[4, 5, 5, 4, 5]) = true := by
  decide +kernel

end Erdos23PentagonTwo
