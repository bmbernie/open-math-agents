import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded51 : Array Nat := #[0x1e, 0x21, 0x1, 0x1, 0x1, 0x42, 0xa0, 0x40]
def V51 : Matrix 8 := fromRows 8 padded51

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue51Part0 : tail0 V51 = (-143475613103437277162025600) := by
  decide +kernel

theorem tailValue51Part1 : tail1 V51 = (-9032074748346509513251200) := by
  decide +kernel

theorem tailValue51Part2 : tail2 V51 = (73186449037844232813004800) := by
  decide +kernel

theorem tailValue51Part3 : tail3 V51 = (21258798136770538815033600) := by
  decide +kernel

theorem tailValue51Part4 : tail4 V51 = (0) := by
  decide +kernel

theorem tailValue51 : tail V51 = (-58062440677169015047238400) := by
  unfold tail
  rw [tailValue51Part0, tailValue51Part1, tailValue51Part2, tailValue51Part3, tailValue51Part4]
  decide +kernel

end Erdos23Certificate87To88Core
