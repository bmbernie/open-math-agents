import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded86 : Array Nat := #[0x46, 0x89, 0x11, 0x22, 0x24, 0x18, 0x1, 0x2]
def V86 : Matrix 8 := fromRows 8 padded86

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue86Part0 : tail0 V86 = (0) := by
  decide +kernel

theorem tailValue86Part1 : tail1 V86 = (19558947472692981820934400) := by
  decide +kernel

theorem tailValue86Part2 : tail2 V86 = (-13301510489207628088953600) := by
  decide +kernel

theorem tailValue86Part3 : tail3 V86 = (-17610056259574622178988800) := by
  decide +kernel

theorem tailValue86Part4 : tail4 V86 = (-7973864370382701358464000) := by
  decide +kernel

theorem tailValue86 : tail V86 = (-19326483646471969805472000) := by
  unfold tail
  rw [tailValue86Part0, tailValue86Part1, tailValue86Part2, tailValue86Part3, tailValue86Part4]
  decide +kernel

end Erdos23Certificate87To88Core
