import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsLRLLR : BoxCertificate :=
  .adjacent 3

theorem checkPentagonTwoBox0E1SectionsLRLLR : certPentagonTwoBox0E1SectionsLRLLR.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 0, 0, 3, 0], #v[0, 0, 0, 3, 0]) (#v[4, 2, 4, 5, 2], #v[4, 2, 4, 5, 5]) = true := by
  decide +kernel

end Erdos23PentagonTwo
