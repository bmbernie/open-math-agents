import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded76 : Array Nat := #[0x6, 0x9, 0x11, 0x22, 0x44, 0x88, 0x90, 0x60]
def V76 : Matrix 8 := fromRows 8 padded76

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue76Part0 : tail0 V76 = (0) := by
  decide +kernel

theorem tailValue76Part1 : tail1 V76 = (6339151962157982456678400) := by
  decide +kernel

theorem tailValue76Part2 : tail2 V76 = (-124949197340823384041817600) := by
  decide +kernel

theorem tailValue76Part3 : tail3 V76 = (101612794762096212407961600) := by
  decide +kernel

theorem tailValue76Part4 : tail4 V76 = (0) := by
  decide +kernel

theorem tailValue76 : tail V76 = (-16997250616569189177177600) := by
  unfold tail
  rw [tailValue76Part0, tailValue76Part1, tailValue76Part2, tailValue76Part3, tailValue76Part4]
  decide +kernel

end Erdos23Certificate87To88Core
