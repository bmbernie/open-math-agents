import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E1SectionsLLLRR : BoxCertificate :=
  .branch true 4 (.branch false 0 (.branch false 3 (.branch true 0 (.branch true 3 (.cut 1) (.cut 2)) (.cut 0)) (.branch true 0 (.branch true 3 (.branch false 0 (.branch false 1 (.branch false 2 (.cut 1) (.cut 2)) (.branch false 2 (.branch false 4 (.cut 1) (.cut 3)) (.cut 2))) (.branch false 1 (.branch false 2 (.cut 1) (.cut 2)) (.branch false 2 (.cut 0) (.cut 2)))) (.adjacent 3)) (.cut 0))) (.branch false 3 (.branch true 0 (.branch true 3 (.branch false 1 (.branch false 2 (.cut 1) (.branch false 3 (.branch false 4 (.cut 1) (.cut 4)) (.cut 2))) (.cut 0)) (.cut 2)) (.adjacent 0)) (.branch true 0 (.branch true 3 (.branch false 1 (.branch false 2 (.cut 1) (.cut 2)) (.cut 0)) (.adjacent 3)) (.adjacent 0)))) (.branch false 0 (.branch false 3 (.branch true 0 (.branch true 3 (.cut 1) (.budget true)) (.budget true)) (.branch true 0 (.branch true 3 (.branch false 0 (.branch false 1 (.branch false 2 (.cut 1) (.cut 2)) (.branch false 2 (.branch false 4 (.cut 1) (.cut 3)) (.cut 2))) (.branch false 1 (.branch false 2 (.cut 1) (.cut 2)) (.branch false 2 (.cut 0) (.cut 2)))) (.budget true)) (.budget true))) (.branch false 3 (.branch true 0 (.branch true 3 (.branch false 1 (.branch false 2 (.cut 1) (.branch false 3 (.branch false 4 (.cut 1) (.cut 4)) (.cut 2))) (.cut 0)) (.budget true)) (.budget true)) (.branch true 0 (.branch true 3 (.branch false 1 (.branch false 2 (.cut 1) (.cut 2)) (.cut 0)) (.budget true)) (.budget true))))

theorem checkPentagonTwoBox1E1SectionsLLLRR : certPentagonTwoBox1E1SectionsLLLRR.checks ![4, 5, 5, 4, 5] 1
    (#v[0, 0, 0, 0, 0], #v[0, 3, 3, 0, 0]) (#v[4, 2, 2, 4, 2], #v[4, 5, 5, 4, 5]) = true := by
  decide +kernel

end Erdos23PentagonTwo
