import Erdos23Certificate87To88CompressedLarge
import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 16500

theorem compressedLargeScore_eq_tail (B : AdjMatrix 8) :
    compressedLargeScore B = compressedEmptyRootScore B + Erdos23Certificate87To88Core.tail B := by
  simp only [compressedLargeScore, Erdos23Certificate87To88Core.tail, Erdos23Certificate87To88Core.tail0, Erdos23Certificate87To88Core.tail1, Erdos23Certificate87To88Core.tail2, Erdos23Certificate87To88Core.tail3, Erdos23Certificate87To88Core.tail4,
    Erdos23Certificate87To88Core.block1, Erdos23Certificate87To88Core.block2, Erdos23Certificate87To88Core.block3, Erdos23Certificate87To88Core.block4, Erdos23Certificate87To88Core.block5, Erdos23Certificate87To88Core.block6, Erdos23Certificate87To88Core.block7, Erdos23Certificate87To88Core.block8, Erdos23Certificate87To88Core.block9, add_zero, add_assoc]

end Erdos23Certificate87To88
