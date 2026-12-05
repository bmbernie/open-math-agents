import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded88 : Array Nat := #[0x46, 0x9, 0x11, 0x22, 0x24, 0x98, 0x1, 0x20]
def V88 : Matrix 8 := fromRows 8 padded88

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue88Part0 : tail0 V88 = (0) := by
  decide +kernel

theorem tailValue88Part1 : tail1 V88 = (-43834441439583149586624000) := by
  decide +kernel

theorem tailValue88Part2 : tail2 V88 = (-14776606048729199017689600) := by
  decide +kernel

theorem tailValue88Part3 : tail3 V88 = (24087189576554961589267200) := by
  decide +kernel

theorem tailValue88Part4 : tail4 V88 = (-19700792942039731371379200) := by
  decide +kernel

theorem tailValue88 : tail V88 = (-54224650853797118386425600) := by
  unfold tail
  rw [tailValue88Part0, tailValue88Part1, tailValue88Part2, tailValue88Part3, tailValue88Part4]
  decide +kernel

end Erdos23Certificate87To88Core
