import Erdos23Certificate87To88CompressedEmpty

namespace Erdos23Certificate87To88
open Erdos23Enumeration

def compressedLargeScore (B : AdjMatrix 8) : ℤ :=
  compressedEmptyRootScore B + (Erdos23Certificate87To88Core.g8 B + (Erdos23Certificate87To88Core.g9 B + (Erdos23Certificate87To88Core.g10 B + (Erdos23Certificate87To88Core.block1 B + (Erdos23Certificate87To88Core.block2 B + (Erdos23Certificate87To88Core.block3 B + (Erdos23Certificate87To88Core.block4 B + (Erdos23Certificate87To88Core.block5 B + (Erdos23Certificate87To88Core.block6 B + (Erdos23Certificate87To88Core.block7 B + (Erdos23Certificate87To88Core.block8 B + (Erdos23Certificate87To88Core.block9 B + 0))))))))))))

theorem largeScore_eq_compressed (word : ℕ) :
    largeScore word = compressedLargeScore (packedMatrix 8 word) := by
  rw [largeScore_eq_core, packedMatrix_eq]
  unfold Erdos23Certificate87To88Core.score Erdos23Certificate87To88Core.block0 compressedLargeScore
  rw [← coreGroup7, score7_eq_compressed]
  simp only [add_zero, add_assoc]

end Erdos23Certificate87To88

