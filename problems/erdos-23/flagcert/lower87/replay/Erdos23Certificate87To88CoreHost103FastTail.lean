import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded103 : Array Nat := #[0x6, 0xc9, 0x51, 0x22, 0x24, 0x98, 0x6, 0x22]
def V103 : Matrix 8 := fromRows 8 padded103

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue103Part0 : tail0 V103 = (36935715930403920560236800) := by
  decide +kernel

theorem tailValue103Part1 : tail1 V103 = (11158076033591093739648000) := by
  decide +kernel

theorem tailValue103Part2 : tail2 V103 = (-82332970161456445098681600) := by
  decide +kernel

theorem tailValue103Part3 : tail3 V103 = (-87446189962548844993209600) := by
  decide +kernel

theorem tailValue103Part4 : tail4 V103 = (174629169214109570096678400) := by
  decide +kernel

theorem tailValue103 : tail V103 = (52943801054099294304672000) := by
  unfold tail
  rw [tailValue103Part0, tailValue103Part1, tailValue103Part2, tailValue103Part3, tailValue103Part4]
  decide +kernel

end Erdos23Certificate87To88Core
