import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E0SectionsLRR : BoxCertificate :=
  .branch true 1 (.branch true 3 (.branch true 4 (.branch false 0 (.branch false 2 (.cut 3) (.cut 2)) (.cut 4)) (.branch false 0 (.branch false 2 (.cut 3) (.cut 2)) (.cut 4))) (.branch true 4 (.branch false 0 (.branch false 2 (.cut 3) (.cut 2)) (.cut 4)) (.branch false 0 (.branch false 2 (.cut 3) (.cut 2)) (.cut 4)))) (.branch true 3 (.branch true 4 (.branch false 0 (.branch false 2 (.cut 3) (.cut 2)) (.cut 4)) (.branch false 0 (.branch false 2 (.cut 3) (.cut 2)) (.cut 4))) (.branch true 4 (.branch false 0 (.branch false 2 (.cut 3) (.cut 2)) (.cut 4)) (.branch false 0 (.branch false 2 (.cut 3) (.cut 2)) (.cut 4))))

theorem checkPentagonTwoBox0E0SectionsLRR : certPentagonTwoBox0E0SectionsLRR.checks ![4, 5, 4, 5, 5] 0
    (#v[0, 0, 0, 3, 3], #v[0, 0, 0, 0, 0]) (#v[4, 2, 4, 5, 5], #v[4, 5, 4, 5, 5]) = true := by
  decide +kernel

end Erdos23PentagonTwo
