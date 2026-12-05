import Erdos23Certificate89H7SmallLookup116
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B116 : Matrix 8 := fromRows 8 #[102, 9, 17, 18, 12, 1, 1, 0]

def tags116_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK116_2 : checkFootprintTags B116 2 tags116_2 = true := by decide +kernel
theorem labelsOK116_2 : checkTagLabels models2 tags116_2 = true := by decide +kernel

def tags116_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (1, [0, 5, 4]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK116_3 : checkFootprintTags B116 3 tags116_3 = true := by decide +kernel
theorem labelsOK116_3 : checkTagLabels models3 tags116_3 = true := by decide +kernel

def tags116_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (13, [0, 1, 3, 6]), (3, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (3, [0, 1, 6, 4]), (1, [0, 1, 4, 7]), (11, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (3, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (3, [0, 2, 6, 3]), (1, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (3, [0, 2, 6, 7]), (12, [0, 3, 4, 5]), (12, [0, 3, 4, 6]), (1, [3, 4, 0, 7]), (3, [0, 5, 6, 3]), (1, [0, 5, 3, 7]), (1, [0, 6, 3, 7]), (3, [0, 5, 6, 4]), (1, [0, 5, 4, 7]), (1, [0, 6, 4, 7]), (3, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (3, [3, 1, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (1, [1, 3, 5, 6]), (1, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (1, [2, 4, 5, 6]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK116_4 : checkFootprintTags B116 4 tags116_4 = true := by decide +kernel
theorem labelsOK116_4 : checkTagLabels models4 tags116_4 = true := by decide +kernel

def tags116_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [0, 3, 4, 2, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (1101, [0, 1, 3, 2, 5, 6]), (77, [0, 1, 3, 2, 5, 7]), (77, [0, 1, 3, 2, 6, 7]), (1101, [0, 2, 4, 1, 5, 6]), (77, [0, 2, 4, 1, 5, 7]), (77, [0, 2, 4, 1, 6, 7]), (75, [0, 1, 2, 5, 6, 7]), (1110, [0, 3, 1, 4, 5, 6]), (86, [0, 3, 1, 4, 5, 7]), (86, [0, 3, 1, 4, 6, 7]), (77, [0, 1, 3, 5, 6, 7]), (11, [0, 1, 5, 6, 4, 7]), (1110, [0, 4, 2, 3, 5, 6]), (86, [0, 4, 2, 3, 5, 7]), (86, [0, 4, 2, 3, 6, 7]), (11, [0, 2, 5, 6, 3, 7]), (77, [0, 2, 4, 5, 6, 7]), (76, [0, 3, 4, 5, 6, 7]), (13, [3, 4, 2, 1, 5, 6]), (13, [3, 4, 2, 1, 5, 7]), (13, [3, 4, 2, 1, 6, 7]), (1, [1, 3, 2, 5, 6, 7]), (1, [2, 4, 1, 5, 6, 7]), (3, [3, 1, 4, 5, 6, 7]), (3, [4, 2, 3, 5, 6, 7])]
theorem tagsOK116_6 : checkFootprintTags B116 6 tags116_6 = true := by decide +kernel
theorem labelsOK116_6 : checkTagLabels models6 tags116_6 = true := by decide +kernel


theorem score116_0 : Erdos23Certificate89H8.block0 B116 = (16819487603784391680000000000000) := by decide +kernel


theorem score116_1 : fastTagged1 B116 tags116_4 + 0 = (-1184387765815373574163922357760) := by decide +kernel


theorem score116_2 : Erdos23Certificate89H8.independentPairScore B116 + (tg3 B116 tags116_6 + 0) = (0) := by decide +kernel


theorem score116_3 : fastTagged4 B116 tags116_4 + 0 = (-180122045580296849787400473600) := by decide +kernel


theorem score116_4 : taggedBlock4 B116 tags116_6 = (0) := by decide +kernel


theorem score116_5 : Erdos23Certificate89H8.block5 B116 = (789227889948368640000000000000) := by decide +kernel


theorem score116_6 : taggedBlock6 B116 tags116_6 = (-6412315191529040640000000000000) := by decide +kernel


theorem score116_7 : taggedBlock7 B116 tags116_6 = (0) := by decide +kernel


theorem score116_8 : fastTagged15 B116 tags116_4 + 0 = (0) := by decide +kernel


theorem score116_9 : taggedBlock9 B116 tags116_6 = (10332164653772157504000000000000) := by decide +kernel


theorem score116_10 : fastTagged21 B116 tags116_4 + 0 = (-7189178121055858181557501820160) := by decide +kernel


theorem score116_11 : taggedBlock11 B116 tags116_6 = (-53851821866065238400000000000000) := by decide +kernel


theorem score116_12 : taggedBlock12 B116 tags116_6 = (0) := by decide +kernel


theorem score116_13 : memoGram29 B116 tags116_3 + 0 = (3326513842651984699137400454400) := by
  have symm : Symmetric B116 := by
    change ∀ a b : Fin 8, B116 a b = B116 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B116 tags116_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B116 symm tags116_3 tagsOK116_3 labelsOK116_3,
    ← Erdos23Certificate89H8.coreBlock13 B116 symm]
  have same : B116 = Erdos23Enumeration.matrix 8 0x8713 := packedMatrix_eq 8 0x8713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_116


theorem score116_14 : fusedGram30 B116 tags116_4 + 0 = (11294738454578318407541288701440) := by decide +kernel


theorem score116_15 : fastTagged31 B116 tags116_4 + 0 = (590255612721500640295724851200) := by decide +kernel


theorem score116_16 : taggedBlock16 B116 tags116_6 = (-4251007043107292160000000000000) := by decide +kernel


theorem score116_17 : memoGram37 B116 tags116_3 + 0 = (11784947577032621703799345104000) := by
  have symm : Symmetric B116 := by
    change ∀ a b : Fin 8, B116 a b = B116 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B116 tags116_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B116 symm tags116_3 tagsOK116_3 labelsOK116_3,
    ← Erdos23Certificate89H8.coreBlock17 B116 symm]
  have same : B116 = Erdos23Enumeration.matrix 8 0x8713 := packedMatrix_eq 8 0x8713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_116


theorem score116_18 : taggedBlock18 B116 tags116_6 = (-7978180655912322240000000000000) := by decide +kernel


theorem score116_19 : fastTagged43 B116 tags116_4 + 0 = (32343202954622328313633264028160) := by decide +kernel


theorem score116_20 : taggedBlock20 B116 tags116_6 = (-15187618364133600000000000000000) := by decide +kernel


theorem score116_21 : memoGram48 B116 tags116_3 + 0 = (-3487608786205790372306902444800) := by
  have symm : Symmetric B116 := by
    change ∀ a b : Fin 8, B116 a b = B116 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B116 tags116_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B116 symm tags116_3 tagsOK116_3 labelsOK116_3,
    ← Erdos23Certificate89H8.coreBlock21 B116 symm]
  have same : B116 = Erdos23Enumeration.matrix 8 0x8713 := packedMatrix_eq 8 0x8713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_116


theorem score116_22 : quadFast49 B116 tags116_2 + 0 = (2354162158962546795826463808000) := by
  have symm : Symmetric B116 := by
    change ∀ a b : Fin 8, B116 a b = B116 b a
    decide +kernel
  rw [quadFast_eq49 B116 symm tags116_2 tagsOK116_2]
  change taggedBlock22 B116 tags116_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B116 symm tags116_2 tagsOK116_2 labelsOK116_2,
    ← Erdos23Certificate89H8.coreBlock22 B116 symm]
  have same : B116 = Erdos23Enumeration.matrix 8 0x8713 := packedMatrix_eq 8 0x8713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_116


theorem score116_23 : taggedBlock23 B116 tags116_6 = (0) := by decide +kernel


theorem score116_24 : memoGram51 B116 tags116_2 + 0 = (-2260619692919921279999167315200) := by
  have symm : Symmetric B116 := by
    change ∀ a b : Fin 8, B116 a b = B116 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B116 tags116_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B116 symm tags116_2 tagsOK116_2 labelsOK116_2,
    ← Erdos23Certificate89H8.coreBlock24 B116 symm]
  have same : B116 = Erdos23Enumeration.matrix 8 0x8713 := packedMatrix_eq 8 0x8713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_116


theorem score116_25 : Erdos23Certificate89H8.block25 B116 = (10080070732565906688000000000000) := by decide +kernel


theorem score116_26 : taggedBlock26 B116 tags116_6 = (0) := by decide +kernel


theorem score116_27 : Erdos23Certificate89H8.compressedBlock27 B116 = (2139306889999245120000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked116 : score (Erdos23Enumeration.matrix 8 0x8713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B116 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B116 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B116 x y = Erdos23Certificate89H8Core.B116 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B116 symmetric Erdos23Certificate89H8Core.tags116_2  Erdos23Certificate89H8Core.tags116_3  Erdos23Certificate89H8Core.tags116_4  Erdos23Certificate89H8Core.tags116_6
    Erdos23Certificate89H8Core.tagsOK116_2 Erdos23Certificate89H8Core.labelsOK116_2 Erdos23Certificate89H8Core.tagsOK116_3 Erdos23Certificate89H8Core.labelsOK116_3 Erdos23Certificate89H8Core.tagsOK116_4 Erdos23Certificate89H8Core.labelsOK116_4 Erdos23Certificate89H8Core.tagsOK116_6 Erdos23Certificate89H8Core.labelsOK116_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score116_0, Erdos23Certificate89H8Core.score116_1, Erdos23Certificate89H8Core.score116_2, Erdos23Certificate89H8Core.score116_3, Erdos23Certificate89H8Core.score116_4, Erdos23Certificate89H8Core.score116_5, Erdos23Certificate89H8Core.score116_6, Erdos23Certificate89H8Core.score116_7, Erdos23Certificate89H8Core.score116_8, Erdos23Certificate89H8Core.score116_9, Erdos23Certificate89H8Core.score116_10, Erdos23Certificate89H8Core.score116_11, Erdos23Certificate89H8Core.score116_12, Erdos23Certificate89H8Core.score116_13, Erdos23Certificate89H8Core.score116_14, Erdos23Certificate89H8Core.score116_15, Erdos23Certificate89H8Core.score116_16, Erdos23Certificate89H8Core.score116_17, Erdos23Certificate89H8Core.score116_18, Erdos23Certificate89H8Core.score116_19, Erdos23Certificate89H8Core.score116_20, Erdos23Certificate89H8Core.score116_21, Erdos23Certificate89H8Core.score116_22, Erdos23Certificate89H8Core.score116_23, Erdos23Certificate89H8Core.score116_24, Erdos23Certificate89H8Core.score116_25, Erdos23Certificate89H8Core.score116_26, Erdos23Certificate89H8Core.score116_27]
  decide +kernel

end Erdos23Certificate89H8
