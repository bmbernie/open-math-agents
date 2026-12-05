import PentagonTwoArithmetic

namespace Erdos23PentagonTwo

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def certPentagonTwoBox1E0SectionsRR : BoxCertificate :=
  .branch false 4 (.branch true 1 (.branch true 2 (.branch true 4 (.branch false 0 (.branch false 3 (.cut 1) (.cut 2)) (.cut 0)) (.branch false 0 (.branch false 3 (.cut 1) (.cut 2)) (.cut 0))) (.branch true 4 (.branch false 0 (.branch false 3 (.cut 1) (.cut 2)) (.cut 0)) (.branch false 0 (.branch false 3 (.cut 1) (.cut 2)) (.cut 0)))) (.branch true 2 (.branch true 4 (.branch false 0 (.branch false 3 (.cut 1) (.cut 2)) (.cut 0)) (.branch false 0 (.branch false 3 (.cut 1) (.cut 2)) (.cut 0))) (.branch true 4 (.branch false 0 (.branch false 3 (.cut 1) (.cut 2)) (.cut 0)) (.branch false 0 (.branch false 3 (.cut 1) (.cut 2)) (.cut 0))))) (.branch true 1 (.branch true 2 (.branch true 4 (.branch false 0 (.branch false 3 (.cut 1) (.budget false)) (.budget false)) (.branch false 0 (.branch false 3 (.cut 1) (.budget false)) (.budget false))) (.branch true 4 (.branch false 0 (.branch false 3 (.cut 1) (.budget false)) (.budget false)) (.branch false 0 (.branch false 3 (.cut 1) (.budget false)) (.budget false)))) (.branch true 2 (.branch true 4 (.branch false 0 (.branch false 3 (.cut 1) (.budget false)) (.budget false)) (.branch false 0 (.branch false 3 (.cut 1) (.budget false)) (.budget false))) (.branch true 4 (.branch false 0 (.branch false 3 (.cut 1) (.budget false)) (.budget false)) (.branch false 0 (.branch false 3 (.cut 1) (.budget false)) (.budget false)))))

theorem checkPentagonTwoBox1E0SectionsRR : certPentagonTwoBox1E0SectionsRR.checks ![4, 5, 5, 4, 5] 0
    (#v[0, 3, 3, 0, 0], #v[0, 0, 0, 0, 0]) (#v[4, 5, 5, 4, 5], #v[4, 5, 5, 4, 5]) = true := by
  decide +kernel

end Erdos23PentagonTwo
