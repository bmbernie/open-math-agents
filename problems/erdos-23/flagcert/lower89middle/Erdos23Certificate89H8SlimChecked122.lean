import Erdos23Certificate89H8AcceleratedScoreSlim
import Erdos23Certificate89H8CoreSlim122Part3_0
import Erdos23Certificate89H8CoreSlim122Part3_1
import Erdos23Certificate89H8CoreSlim122Part3_2Except30
import Erdos23Certificate89H8CoreSlim122Chunk30

namespace Erdos23Certificate89H8
open Erd23Core Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 21000

theorem checked122 : score (Erdos23Enumeration.matrix 8 0x10713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B122 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B122 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B122 x y = Erdos23Certificate89H8Core.B122 y x
    decide +kernel
  rw [acceleratedScoreSlim_eq Erdos23Certificate89H8Core.B122 symmetric Erdos23Certificate89H8Core.tags122_2  Erdos23Certificate89H8Core.tags122_3  Erdos23Certificate89H8Core.tags122_4  Erdos23Certificate89H8Core.tags122_6
    Erdos23Certificate89H8Core.tagsOK122_2 Erdos23Certificate89H8Core.labelsOK122_2 Erdos23Certificate89H8Core.tagsOK122_3 Erdos23Certificate89H8Core.labelsOK122_3 Erdos23Certificate89H8Core.tagsOK122_4 Erdos23Certificate89H8Core.labelsOK122_4 Erdos23Certificate89H8Core.tagsOK122_6 Erdos23Certificate89H8Core.labelsOK122_6]
  unfold acceleratedScoreSlim
  rw [Erdos23Certificate89H8Core.score122_0, Erdos23Certificate89H8Core.score122_1, Erdos23Certificate89H8Core.score122_2, Erdos23Certificate89H8Core.score122_3, Erdos23Certificate89H8Core.score122_4, Erdos23Certificate89H8Core.score122_5, Erdos23Certificate89H8Core.score122_6, Erdos23Certificate89H8Core.score122_7, Erdos23Certificate89H8Core.score122_8, Erdos23Certificate89H8Core.score122_9, Erdos23Certificate89H8Core.score122_10, Erdos23Certificate89H8Core.score122_11, Erdos23Certificate89H8Core.score122_12, Erdos23Certificate89H8Core.score122_13, Erdos23Certificate89H8Core.score122_14, Erdos23Certificate89H8Core.score122_15, Erdos23Certificate89H8Core.score122_16, Erdos23Certificate89H8Core.score122_17, Erdos23Certificate89H8Core.score122_18, Erdos23Certificate89H8Core.score122_19, Erdos23Certificate89H8Core.score122_20, Erdos23Certificate89H8Core.score122_21, Erdos23Certificate89H8Core.score122_22, Erdos23Certificate89H8Core.score122_23, Erdos23Certificate89H8Core.score122_24, Erdos23Certificate89H8Core.score122_25, Erdos23Certificate89H8Core.score122_26, Erdos23Certificate89H8Core.score122_27]
  decide +kernel

end Erdos23Certificate89H8
