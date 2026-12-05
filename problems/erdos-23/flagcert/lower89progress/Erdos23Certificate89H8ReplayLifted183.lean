import Erdos23Certificate89H7SmallLookup183
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B183 : Matrix 8 := fromRows 8 #[70, 41, 49, 82, 140, 134, 137, 112]

def tags183_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (1, [4, 7]), (0, [5, 6]), (1, [5, 7]), (1, [6, 7])]
theorem tagsOK183_2 : checkFootprintTags B183 2 tags183_2 = true := by decide +kernel
theorem labelsOK183_2 : checkTagLabels models2 tags183_2 = true := by decide +kernel

def tags183_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (3, [6, 0, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (1, [4, 7, 0]), (1, [0, 6, 5]), (1, [5, 7, 0]), (3, [6, 0, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (1, [4, 7, 1]), (1, [1, 5, 6]), (3, [5, 1, 7]), (1, [6, 7, 1]), (3, [4, 2, 3]), (1, [2, 5, 3]), (1, [3, 6, 2]), (0, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (3, [4, 2, 7]), (1, [2, 5, 6]), (3, [5, 2, 7]), (1, [6, 7, 2]), (1, [3, 4, 5]), (3, [3, 4, 6]), (3, [4, 3, 7]), (1, [3, 6, 5]), (1, [5, 7, 3]), (3, [6, 3, 7]), (0, [4, 5, 6]), (3, [7, 4, 5]), (3, [7, 4, 6]), (3, [7, 5, 6])]
theorem tagsOK183_3 : checkFootprintTags B183 3 tags183_3 = true := by decide +kernel
theorem labelsOK183_3 : checkTagLabels models3 tags183_3 = true := by decide +kernel

def tags183_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (30, [0, 3, 1, 6]), (3, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (12, [0, 4, 7, 1]), (13, [0, 1, 5, 6]), (13, [1, 5, 7, 0]), (13, [0, 6, 7, 1]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (13, [0, 6, 3, 2]), (1, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (13, [2, 4, 7, 0]), (13, [0, 2, 5, 6]), (13, [2, 5, 7, 0]), (13, [0, 6, 7, 2]), (1, [3, 4, 0, 5]), (13, [3, 6, 0, 4]), (3, [4, 3, 7, 0]), (3, [6, 0, 3, 5]), (1, [5, 7, 0, 3]), (11, [6, 0, 3, 7]), (1, [0, 6, 4, 5]), (3, [7, 4, 5, 0]), (13, [6, 7, 4, 0]), (13, [6, 7, 5, 0]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (3, [3, 1, 6, 2]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (3, [4, 2, 7, 1]), (3, [5, 1, 2, 6]), (11, [5, 1, 2, 7]), (1, [6, 7, 1, 2]), (13, [1, 3, 4, 5]), (11, [3, 1, 4, 6]), (13, [3, 4, 7, 1]), (13, [1, 3, 6, 5]), (13, [1, 5, 7, 3]), (13, [3, 6, 7, 1]), (1, [1, 5, 4, 6]), (13, [5, 7, 4, 1]), (3, [7, 4, 6, 1]), (13, [5, 7, 6, 1]), (13, [2, 4, 3, 5]), (13, [3, 4, 2, 6]), (11, [4, 2, 3, 7]), (12, [2, 3, 6, 5]), (3, [5, 2, 7, 3]), (3, [6, 3, 7, 2]), (3, [2, 4, 5, 6]), (30, [2, 7, 4, 5]), (13, [4, 7, 6, 2]), (13, [5, 7, 6, 2]), (3, [3, 4, 6, 5]), (13, [4, 7, 5, 3]), (30, [3, 7, 4, 6]), (13, [6, 7, 5, 3]), (11, [7, 4, 5, 6])]
theorem tagsOK183_4 : checkFootprintTags B183 4 tags183_4 = true := by decide +kernel
theorem labelsOK183_4 : checkTagLabels models4 tags183_4 = true := by decide +kernel

def tags183_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [0, 3, 4, 2, 1, 6]), (1260, [4, 0, 1, 3, 2, 7]), (3448, [0, 3, 5, 1, 2, 6]), (1197, [1, 5, 2, 0, 7, 3]), (1197, [0, 6, 3, 1, 7, 2]), (1197, [0, 2, 5, 1, 4, 6]), (3448, [2, 1, 7, 5, 4, 0]), (1260, [0, 4, 7, 6, 2, 1]), (3308, [0, 5, 7, 6, 1, 2]), (1197, [1, 3, 6, 0, 4, 5]), (1260, [1, 4, 7, 5, 3, 0]), (3448, [3, 0, 7, 6, 4, 1]), (3308, [1, 6, 7, 5, 0, 3]), (1260, [7, 0, 1, 5, 6, 4]), (1260, [2, 3, 6, 0, 4, 5]), (1197, [2, 4, 7, 5, 3, 0]), (3308, [4, 6, 0, 2, 3, 7]), (1260, [6, 2, 5, 7, 0, 3]), (3308, [2, 7, 6, 0, 4, 5]), (1197, [6, 7, 4, 3, 5, 0]), (1260, [3, 2, 5, 1, 4, 6]), (3308, [4, 5, 1, 3, 2, 7]), (1197, [3, 4, 7, 6, 2, 1]), (1260, [5, 3, 6, 7, 1, 2]), (1197, [5, 7, 4, 2, 6, 1]), (3308, [3, 7, 5, 1, 4, 6]), (3448, [4, 5, 6, 7, 3, 2])]
theorem tagsOK183_6 : checkFootprintTags B183 6 tags183_6 = true := by decide +kernel
theorem labelsOK183_6 : checkTagLabels models6 tags183_6 = true := by decide +kernel


theorem score183_0 : Erdos23Certificate89H8.block0 B183 = (-47540796594370168320000000000000) := by decide +kernel


theorem score183_1 : fastTagged1 B183 tags183_4 + 0 = (12156564284097425572744159488000) := by decide +kernel


theorem score183_2 : Erdos23Certificate89H8.independentPairScore B183 + (tg3 B183 tags183_6 + 0) = (0) := by decide +kernel


theorem score183_3 : fastTagged4 B183 tags183_4 + 0 = (0) := by decide +kernel


theorem score183_4 : taggedBlock4 B183 tags183_6 = (0) := by decide +kernel


theorem score183_5 : Erdos23Certificate89H8.block5 B183 = (0) := by decide +kernel


theorem score183_6 : taggedBlock6 B183 tags183_6 = (94204438526581447680000000000000) := by decide +kernel


theorem score183_7 : taggedBlock7 B183 tags183_6 = (0) := by decide +kernel


theorem score183_8 : fastTagged15 B183 tags183_4 + 0 = (16992356218781953225992312176640) := by decide +kernel


theorem score183_9 : taggedBlock9 B183 tags183_6 = (-35848531558098040320000000000000) := by decide +kernel


theorem score183_10 : fastTagged21 B183 tags183_4 + 0 = (-26396489306285535157105583278080) := by decide +kernel


theorem score183_11 : taggedBlock11 B183 tags183_6 = (0) := by decide +kernel


theorem score183_12 : taggedBlock12 B183 tags183_6 = (0) := by decide +kernel


theorem score183_13 : memoGram29 B183 tags183_3 + 0 = (15141761453450976156372830054400) := by
  have symm : Symmetric B183 := by
    change ∀ a b : Fin 8, B183 a b = B183 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B183 tags183_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B183 symm tags183_3 tagsOK183_3 labelsOK183_3,
    ← Erdos23Certificate89H8.coreBlock13 B183 symm]
  have same : B183 = Erdos23Enumeration.matrix 8 0xe049b13 := packedMatrix_eq 8 0xe049b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_183


theorem score183_14 : fusedGram30 B183 tags183_4 + 0 = (-12183478289307129227581494927360) := by decide +kernel


theorem score183_15 : fastTagged31 B183 tags183_4 + 0 = (19064555641170849644186201794560) := by decide +kernel


theorem score183_16 : taggedBlock16 B183 tags183_6 = (0) := by decide +kernel


theorem score183_17 : memoGram37 B183 tags183_3 + 0 = (19296296229368954240413400678400) := by
  have symm : Symmetric B183 := by
    change ∀ a b : Fin 8, B183 a b = B183 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B183 tags183_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B183 symm tags183_3 tagsOK183_3 labelsOK183_3,
    ← Erdos23Certificate89H8.coreBlock17 B183 symm]
  have same : B183 = Erdos23Enumeration.matrix 8 0xe049b13 := packedMatrix_eq 8 0xe049b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_183


theorem score183_18 : taggedBlock18 B183 tags183_6 = (-16740130463578368000000000000000) := by decide +kernel


theorem score183_19 : fastTagged43 B183 tags183_4 + 0 = (28055554637688008398789376163840) := by decide +kernel


theorem score183_20 : taggedBlock20 B183 tags183_6 = (0) := by decide +kernel


theorem score183_21 : memoGram48 B183 tags183_3 + 0 = (-5483583591432868107944809497600) := by
  have symm : Symmetric B183 := by
    change ∀ a b : Fin 8, B183 a b = B183 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B183 tags183_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B183 symm tags183_3 tagsOK183_3 labelsOK183_3,
    ← Erdos23Certificate89H8.coreBlock21 B183 symm]
  have same : B183 = Erdos23Enumeration.matrix 8 0xe049b13 := packedMatrix_eq 8 0xe049b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_183


theorem score183_22 : quadFast49 B183 tags183_2 + 0 = (-745345360887122370111770880000) := by
  have symm : Symmetric B183 := by
    change ∀ a b : Fin 8, B183 a b = B183 b a
    decide +kernel
  rw [quadFast_eq49 B183 symm tags183_2 tagsOK183_2]
  change taggedBlock22 B183 tags183_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B183 symm tags183_2 tagsOK183_2 labelsOK183_2,
    ← Erdos23Certificate89H8.coreBlock22 B183 symm]
  have same : B183 = Erdos23Enumeration.matrix 8 0xe049b13 := packedMatrix_eq 8 0xe049b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_183


theorem score183_23 : taggedBlock23 B183 tags183_6 = (0) := by decide +kernel


theorem score183_24 : memoGram51 B183 tags183_2 + 0 = (4520858486836965334077706905600) := by
  have symm : Symmetric B183 := by
    change ∀ a b : Fin 8, B183 a b = B183 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B183 tags183_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B183 symm tags183_2 tagsOK183_2 labelsOK183_2,
    ← Erdos23Certificate89H8.coreBlock24 B183 symm]
  have same : B183 = Erdos23Enumeration.matrix 8 0xe049b13 := packedMatrix_eq 8 0xe049b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_183


theorem score183_25 : Erdos23Certificate89H8.block25 B183 = (-14520102727092931584000000000000) := by decide +kernel


theorem score183_26 : taggedBlock26 B183 tags183_6 = (0) := by decide +kernel


theorem score183_27 : Erdos23Certificate89H8.compressedBlock27 B183 = (-50087033829678827520000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked183 : score (Erdos23Enumeration.matrix 8 0xe049b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B183 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B183 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B183 x y = Erdos23Certificate89H8Core.B183 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B183 symmetric Erdos23Certificate89H8Core.tags183_2  Erdos23Certificate89H8Core.tags183_3  Erdos23Certificate89H8Core.tags183_4  Erdos23Certificate89H8Core.tags183_6
    Erdos23Certificate89H8Core.tagsOK183_2 Erdos23Certificate89H8Core.labelsOK183_2 Erdos23Certificate89H8Core.tagsOK183_3 Erdos23Certificate89H8Core.labelsOK183_3 Erdos23Certificate89H8Core.tagsOK183_4 Erdos23Certificate89H8Core.labelsOK183_4 Erdos23Certificate89H8Core.tagsOK183_6 Erdos23Certificate89H8Core.labelsOK183_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score183_0, Erdos23Certificate89H8Core.score183_1, Erdos23Certificate89H8Core.score183_2, Erdos23Certificate89H8Core.score183_3, Erdos23Certificate89H8Core.score183_4, Erdos23Certificate89H8Core.score183_5, Erdos23Certificate89H8Core.score183_6, Erdos23Certificate89H8Core.score183_7, Erdos23Certificate89H8Core.score183_8, Erdos23Certificate89H8Core.score183_9, Erdos23Certificate89H8Core.score183_10, Erdos23Certificate89H8Core.score183_11, Erdos23Certificate89H8Core.score183_12, Erdos23Certificate89H8Core.score183_13, Erdos23Certificate89H8Core.score183_14, Erdos23Certificate89H8Core.score183_15, Erdos23Certificate89H8Core.score183_16, Erdos23Certificate89H8Core.score183_17, Erdos23Certificate89H8Core.score183_18, Erdos23Certificate89H8Core.score183_19, Erdos23Certificate89H8Core.score183_20, Erdos23Certificate89H8Core.score183_21, Erdos23Certificate89H8Core.score183_22, Erdos23Certificate89H8Core.score183_23, Erdos23Certificate89H8Core.score183_24, Erdos23Certificate89H8Core.score183_25, Erdos23Certificate89H8Core.score183_26, Erdos23Certificate89H8Core.score183_27]
  decide +kernel

end Erdos23Certificate89H8
