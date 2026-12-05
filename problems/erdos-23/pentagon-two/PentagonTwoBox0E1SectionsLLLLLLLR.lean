import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox0E1SectionsLLLLLLLR : BoxCertificate :=
  .branch true 0 (.branch true 2 (.branch false 0 (.branch false 1 (.branch false 3 (.branch false 4 (.branch true 0 (.branch true 1 (.branch true 2 (.branch true 3 (.cut 1) (.branch true 4 (.cut 2) (.branch false 0 (.cut 1) (.branch false 1 (.cut 2) (.cut 1))))) (.adjacent 2)) (.branch true 2 (.branch true 3 (.cut 1) (.branch true 4 (.branch false 0 (.cut 0) (.branch false 1 (.cut 0) (.cut 0))) (.branch false 0 (.cut 1) (.branch false 1 (.branch false 2 (.branch false 3 (.cut 0) (.cut 2)) (.branch false 3 (.cut 0) (.cut 2))) (.cut 1))))) (.adjacent 2))) (.branch true 1 (.branch true 2 (.branch true 3 (.cut 4) (.branch true 4 (.cut 2) (.cut 4))) (.adjacent 2)) (.cut 0))) (.branch true 0 (.branch true 1 (.branch true 2 (.branch true 3 (.cut 1) (.branch true 4 (.branch false 0 (.cut 0) (.cut 4)) (.branch false 0 (.cut 1) (.cut 4)))) (.adjacent 2)) (.branch true 2 (.branch true 3 (.cut 1) (.branch true 4 (.branch false 0 (.cut 0) (.cut 4)) (.branch false 0 (.cut 1) (.cut 4)))) (.adjacent 2))) (.branch true 1 (.branch true 2 (.branch true 3 (.cut 4) (.branch true 4 (.branch false 0 (.cut 0) (.cut 4)) (.cut 4))) (.adjacent 2)) (.cut 0)))) (.cut 2)) (.cut 1)) (.branch false 1 (.branch false 3 (.branch false 4 (.branch true 0 (.branch true 1 (.branch true 2 (.branch true 3 (.cut 4) (.branch true 4 (.cut 2) (.branch false 1 (.cut 2) (.cut 1)))) (.adjacent 2)) (.branch true 2 (.branch true 3 (.branch true 4 (.branch false 1 (.cut 2) (.cut 0)) (.branch false 1 (.cut 2) (.cut 1))) (.branch true 4 (.branch false 1 (.cut 2) (.cut 0)) (.branch false 1 (.branch false 2 (.branch false 3 (.cut 3) (.cut 2)) (.branch false 3 (.cut 3) (.cut 2))) (.cut 1)))) (.adjacent 2))) (.branch true 1 (.branch true 2 (.branch true 3 (.cut 4) (.branch true 4 (.cut 2) (.cut 4))) (.adjacent 2)) (.cut 0))) (.cut 4)) (.cut 2)) (.cut 1))) (.adjacent 2)) (.branch true 2 (.branch false 0 (.branch false 1 (.branch false 3 (.branch false 4 (.branch true 1 (.branch true 2 (.branch true 3 (.cut 4) (.branch true 4 (.cut 2) (.cut 4))) (.adjacent 2)) (.cut 0)) (.branch true 1 (.branch true 2 (.branch true 3 (.cut 4) (.branch true 4 (.branch false 0 (.cut 0) (.cut 4)) (.cut 4))) (.adjacent 2)) (.cut 0))) (.cut 2)) (.cut 1)) (.adjacent 0)) (.adjacent 2))

theorem checkPentagonTwoBox0E1SectionsLLLLLLLR : certPentagonTwoBox0E1SectionsLLLLLLLR.checks ![4, 5, 4, 5, 5] 1
    (#v[0, 0, 3, 0, 0], #v[0, 0, 0, 0, 0]) (#v[2, 2, 4, 2, 2], #v[4, 2, 4, 2, 2]) = true := by
  decide +kernel

end Erdos23PentagonTwo
