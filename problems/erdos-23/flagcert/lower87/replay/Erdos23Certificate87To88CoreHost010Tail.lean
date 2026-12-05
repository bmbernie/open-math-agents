import Erdos23Certificate87To88CoreHost010TailPart0
import Erdos23Certificate87To88CoreHost010TailPart1
import Erdos23Certificate87To88CoreHost010TailPart2
import Erdos23Certificate87To88CoreHost010TailPart3
import Erdos23Certificate87To88CoreHost010TailPart4

namespace Erdos23Certificate87To88Core

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue10 : tail V10 = (-3708271353869645370393600) := by
  unfold tail
  rw [tailValue10Part0, tailValue10Part1, tailValue10Part2, tailValue10Part3, tailValue10Part4]
  decide +kernel

end Erdos23Certificate87To88Core
