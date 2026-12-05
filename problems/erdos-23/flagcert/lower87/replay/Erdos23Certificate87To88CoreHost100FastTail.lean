import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded100 : Array Nat := #[0x6, 0x89, 0x51, 0x62, 0xa4, 0x18, 0xc, 0x12]
def V100 : Matrix 8 := fromRows 8 padded100

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue100Part0 : tail0 V100 = (0) := by
  decide +kernel

theorem tailValue100Part1 : tail1 V100 = (21172047324743471886489600) := by
  decide +kernel

theorem tailValue100Part2 : tail2 V100 = (181395140560291970205811200) := by
  decide +kernel

theorem tailValue100Part3 : tail3 V100 = (-28831626920316604734950400) := by
  decide +kernel

theorem tailValue100Part4 : tail4 V100 = (-191267117658119481974784000) := by
  decide +kernel

theorem tailValue100 : tail V100 = (-17531556693400644617433600) := by
  unfold tail
  rw [tailValue100Part0, tailValue100Part1, tailValue100Part2, tailValue100Part3, tailValue100Part4]
  decide +kernel

end Erdos23Certificate87To88Core
