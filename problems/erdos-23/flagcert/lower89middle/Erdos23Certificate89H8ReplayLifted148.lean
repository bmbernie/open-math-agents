import Erdos23Certificate89H7SmallLookup148
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B148 : Matrix 8 := fromRows 8 #[70, 41, 49, 146, 12, 6, 1, 8]

def tags148_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK148_2 : checkFootprintTags B148 2 tags148_2 = true := by decide +kernel
theorem labelsOK148_2 : checkTagLabels models2 tags148_2 = true := by decide +kernel

def tags148_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [0, 6, 3]), (1, [3, 7, 0]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (0, [0, 5, 7]), (1, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [3, 1, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (1, [3, 7, 2]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (3, [3, 4, 7]), (0, [3, 5, 6]), (1, [3, 7, 5]), (1, [3, 7, 6]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK148_3 : checkFootprintTags B148 3 tags148_3 = true := by decide +kernel
theorem labelsOK148_3 : checkTagLabels models3 tags148_3 = true := by decide +kernel

def tags148_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [0, 1, 3, 6]), (13, [1, 3, 7, 0]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (1, [0, 1, 4, 7]), (13, [0, 1, 5, 6]), (3, [1, 0, 5, 7]), (3, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [0, 2, 6, 3]), (12, [0, 3, 7, 2]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 5, 6]), (3, [2, 0, 5, 7]), (3, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (12, [0, 3, 4, 6]), (3, [3, 4, 7, 0]), (1, [0, 6, 3, 5]), (1, [3, 7, 0, 5]), (12, [0, 3, 7, 6]), (1, [0, 6, 4, 5]), (0, [0, 4, 5, 7]), (1, [0, 6, 4, 7]), (1, [0, 6, 5, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (1, [1, 3, 2, 6]), (3, [3, 1, 7, 2]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 4, 5]), (3, [3, 1, 4, 6]), (11, [3, 1, 4, 7]), (3, [1, 3, 5, 6]), (13, [1, 3, 7, 5]), (3, [3, 1, 7, 6]), (1, [1, 5, 4, 6]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (3, [4, 2, 3, 6]), (13, [3, 4, 2, 7]), (1, [2, 5, 3, 6]), (12, [2, 3, 7, 5]), (1, [3, 7, 2, 6]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (3, [3, 4, 7, 5]), (3, [3, 4, 7, 6]), (1, [3, 7, 5, 6]), (0, [4, 5, 6, 7])]
theorem tagsOK148_4 : checkFootprintTags B148 4 tags148_4 = true := by decide +kernel
theorem labelsOK148_4 : checkTagLabels models4 tags148_4 = true := by decide +kernel

def tags148_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (1260, [0, 3, 4, 2, 1, 6]), (1260, [3, 0, 2, 4, 1, 7]), (1197, [0, 1, 5, 2, 3, 6]), (3298, [1, 2, 3, 7, 0, 5]), (1110, [0, 3, 1, 7, 2, 6]), (1197, [0, 2, 5, 1, 4, 6]), (94, [2, 1, 0, 5, 4, 7]), (77, [0, 2, 4, 1, 6, 7]), (94, [0, 5, 1, 2, 6, 7]), (1187, [1, 0, 3, 4, 6, 5]), (1109, [1, 3, 4, 7, 0, 5]), (1110, [3, 0, 1, 6, 4, 7]), (1187, [1, 0, 3, 7, 6, 5]), (13, [0, 1, 5, 6, 4, 7]), (1187, [2, 0, 4, 3, 6, 5]), (1110, [2, 3, 4, 7, 0, 5]), (1196, [0, 3, 4, 2, 7, 6]), (1185, [0, 2, 3, 7, 5, 6]), (77, [2, 0, 6, 4, 5, 7]), (76, [3, 0, 6, 4, 7, 5]), (236, [1, 2, 4, 3, 5, 6]), (1260, [3, 2, 5, 1, 4, 7]), (77, [3, 4, 2, 1, 7, 6]), (86, [3, 5, 1, 2, 7, 6]), (13, [2, 5, 1, 4, 6, 7]), (77, [3, 1, 5, 4, 7, 6]), (86, [2, 3, 4, 7, 5, 6])]
theorem tagsOK148_6 : checkFootprintTags B148 6 tags148_6 = true := by decide +kernel
theorem labelsOK148_6 : checkTagLabels models6 tags148_6 = true := by decide +kernel


theorem score148_0 : Erdos23Certificate89H8.block0 B148 = (-8924626075477432320000000000000) := by decide +kernel


theorem score148_1 : fastTagged1 B148 tags148_4 + 0 = (-627709441853014439420138091840) := by decide +kernel


theorem score148_2 : Erdos23Certificate89H8.independentPairScore B148 + (tg3 B148 tags148_6 + 0) = (0) := by decide +kernel


theorem score148_3 : fastTagged4 B148 tags148_4 + 0 = (-245342144837109677408294517120) := by decide +kernel


theorem score148_4 : taggedBlock4 B148 tags148_6 = (0) := by decide +kernel


theorem score148_5 : Erdos23Certificate89H8.block5 B148 = (38035079033656320000000000000) := by decide +kernel


theorem score148_6 : taggedBlock6 B148 tags148_6 = (-5383974025016848800000000000000) := by decide +kernel


theorem score148_7 : taggedBlock7 B148 tags148_6 = (0) := by decide +kernel


theorem score148_8 : fastTagged15 B148 tags148_4 + 0 = (4091620603877741235155768242560) := by decide +kernel


theorem score148_9 : taggedBlock9 B148 tags148_6 = (-12144066600848922432000000000000) := by decide +kernel


theorem score148_10 : fastTagged21 B148 tags148_4 + 0 = (6712277079435558599167918709760) := by decide +kernel


theorem score148_11 : taggedBlock11 B148 tags148_6 = (-6077516437288123804076861376000) := by decide +kernel


theorem score148_12 : taggedBlock12 B148 tags148_6 = (-8066881928707224454382044032000) := by decide +kernel


theorem score148_13 : memoGram29 B148 tags148_3 + 0 = (2016325387501082049062567635200) := by
  have symm : Symmetric B148 := by
    change ∀ a b : Fin 8, B148 a b = B148 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B148 tags148_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B148 symm tags148_3 tagsOK148_3 labelsOK148_3,
    ← Erdos23Certificate89H8.coreBlock13 B148 symm]
  have same : B148 = Erdos23Enumeration.matrix 8 0x1009b13 := packedMatrix_eq 8 0x1009b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_148


theorem score148_14 : fusedGram30 B148 tags148_4 + 0 = (-1416265939503565506819384768000) := by decide +kernel


theorem score148_15 : fastTagged31 B148 tags148_4 + 0 = (1727900050173956024970144710400) := by decide +kernel


theorem score148_16 : taggedBlock16 B148 tags148_6 = (-4969151999283626735889347424000) := by decide +kernel


theorem score148_17 : memoGram37 B148 tags148_3 + 0 = (671188877660646571766160297600) := by
  have symm : Symmetric B148 := by
    change ∀ a b : Fin 8, B148 a b = B148 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B148 tags148_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B148 symm tags148_3 tagsOK148_3 labelsOK148_3,
    ← Erdos23Certificate89H8.coreBlock17 B148 symm]
  have same : B148 = Erdos23Enumeration.matrix 8 0x1009b13 := packedMatrix_eq 8 0x1009b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_148


theorem score148_18 : taggedBlock18 B148 tags148_6 = (-3575385473328123840000000000000) := by decide +kernel


theorem score148_19 : fastTagged43 B148 tags148_4 + 0 = (3115248619116965286796843242240) := by decide +kernel


theorem score148_20 : taggedBlock20 B148 tags148_6 = (25395722920613263680000000000000) := by decide +kernel


theorem score148_21 : memoGram48 B148 tags148_3 + 0 = (5116265222281304352835932019200) := by
  have symm : Symmetric B148 := by
    change ∀ a b : Fin 8, B148 a b = B148 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B148 tags148_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B148 symm tags148_3 tagsOK148_3 labelsOK148_3,
    ← Erdos23Certificate89H8.coreBlock21 B148 symm]
  have same : B148 = Erdos23Enumeration.matrix 8 0x1009b13 := packedMatrix_eq 8 0x1009b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_148


theorem score148_22 : quadFast49 B148 tags148_2 + 0 = (1436724107318622091027345056000) := by
  have symm : Symmetric B148 := by
    change ∀ a b : Fin 8, B148 a b = B148 b a
    decide +kernel
  rw [quadFast_eq49 B148 symm tags148_2 tagsOK148_2]
  change taggedBlock22 B148 tags148_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B148 symm tags148_2 tagsOK148_2 labelsOK148_2,
    ← Erdos23Certificate89H8.coreBlock22 B148 symm]
  have same : B148 = Erdos23Enumeration.matrix 8 0x1009b13 := packedMatrix_eq 8 0x1009b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_148


theorem score148_23 : taggedBlock23 B148 tags148_6 = (0) := by decide +kernel


theorem score148_24 : memoGram51 B148 tags148_2 + 0 = (2581233638926024219888800403200) := by
  have symm : Symmetric B148 := by
    change ∀ a b : Fin 8, B148 a b = B148 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B148 tags148_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B148 symm tags148_2 tagsOK148_2 labelsOK148_2,
    ← Erdos23Certificate89H8.coreBlock24 B148 symm]
  have same : B148 = Erdos23Enumeration.matrix 8 0x1009b13 := packedMatrix_eq 8 0x1009b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_148


theorem score148_25 : Erdos23Certificate89H8.block25 B148 = (-5945019810549595776000000000000) := by decide +kernel


theorem score148_26 : taggedBlock26 B148 tags148_6 = (0) := by decide +kernel


theorem score148_27 : Erdos23Certificate89H8.compressedBlock27 B148 = (4339706647427807040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked148 : score (Erdos23Enumeration.matrix 8 0x1009b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B148 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B148 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B148 x y = Erdos23Certificate89H8Core.B148 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B148 symmetric Erdos23Certificate89H8Core.tags148_2  Erdos23Certificate89H8Core.tags148_3  Erdos23Certificate89H8Core.tags148_4  Erdos23Certificate89H8Core.tags148_6
    Erdos23Certificate89H8Core.tagsOK148_2 Erdos23Certificate89H8Core.labelsOK148_2 Erdos23Certificate89H8Core.tagsOK148_3 Erdos23Certificate89H8Core.labelsOK148_3 Erdos23Certificate89H8Core.tagsOK148_4 Erdos23Certificate89H8Core.labelsOK148_4 Erdos23Certificate89H8Core.tagsOK148_6 Erdos23Certificate89H8Core.labelsOK148_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score148_0, Erdos23Certificate89H8Core.score148_1, Erdos23Certificate89H8Core.score148_2, Erdos23Certificate89H8Core.score148_3, Erdos23Certificate89H8Core.score148_4, Erdos23Certificate89H8Core.score148_5, Erdos23Certificate89H8Core.score148_6, Erdos23Certificate89H8Core.score148_7, Erdos23Certificate89H8Core.score148_8, Erdos23Certificate89H8Core.score148_9, Erdos23Certificate89H8Core.score148_10, Erdos23Certificate89H8Core.score148_11, Erdos23Certificate89H8Core.score148_12, Erdos23Certificate89H8Core.score148_13, Erdos23Certificate89H8Core.score148_14, Erdos23Certificate89H8Core.score148_15, Erdos23Certificate89H8Core.score148_16, Erdos23Certificate89H8Core.score148_17, Erdos23Certificate89H8Core.score148_18, Erdos23Certificate89H8Core.score148_19, Erdos23Certificate89H8Core.score148_20, Erdos23Certificate89H8Core.score148_21, Erdos23Certificate89H8Core.score148_22, Erdos23Certificate89H8Core.score148_23, Erdos23Certificate89H8Core.score148_24, Erdos23Certificate89H8Core.score148_25, Erdos23Certificate89H8Core.score148_26, Erdos23Certificate89H8Core.score148_27]
  decide +kernel

end Erdos23Certificate89H8
