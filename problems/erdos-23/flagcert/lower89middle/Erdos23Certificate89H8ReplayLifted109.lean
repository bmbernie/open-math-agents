import Erdos23Certificate89H7SmallLookup109
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B109 : Matrix 8 := fromRows 8 #[6, 9, 81, 98, 36, 24, 140, 64]

def tags109_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (1, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK109_2 : checkFootprintTags B109 2 tags109_2 = true := by decide +kernel
theorem labelsOK109_2 : checkTagLabels models2 tags109_2 = true := by decide +kernel

def tags109_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (1, [3, 6, 0]), (0, [0, 3, 7]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (1, [6, 7, 0]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [2, 6, 1]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (1, [6, 7, 1]), (1, [2, 4, 3]), (1, [3, 5, 2]), (3, [6, 2, 3]), (0, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (3, [6, 2, 7]), (3, [5, 3, 4]), (1, [3, 6, 4]), (0, [3, 4, 7]), (3, [3, 5, 6]), (1, [3, 5, 7]), (3, [6, 3, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK109_3 : checkFootprintTags B109 3 tags109_3 = true := by decide +kernel
theorem labelsOK109_3 : checkTagLabels models3 tags109_3 = true := by decide +kernel

def tags109_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (13, [0, 2, 6, 1]), (3, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (13, [1, 3, 6, 0]), (3, [1, 0, 3, 7]), (12, [0, 4, 5, 1]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (12, [0, 6, 7, 1]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (13, [2, 6, 3, 0]), (1, [0, 2, 3, 7]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [2, 0, 6, 5]), (1, [0, 2, 5, 7]), (13, [2, 6, 7, 0]), (3, [5, 3, 4, 0]), (1, [3, 6, 0, 4]), (0, [0, 3, 4, 7]), (3, [3, 5, 6, 0]), (1, [3, 5, 0, 7]), (3, [6, 3, 7, 0]), (1, [4, 5, 0, 6]), (1, [4, 5, 0, 7]), (1, [6, 7, 0, 4]), (1, [6, 7, 0, 5]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [3, 6, 2, 1]), (1, [1, 3, 2, 7]), (3, [4, 2, 5, 1]), (3, [2, 4, 6, 1]), (1, [2, 4, 1, 7]), (1, [2, 6, 1, 5]), (0, [1, 2, 5, 7]), (3, [6, 2, 7, 1]), (13, [3, 5, 4, 1]), (3, [3, 1, 6, 4]), (1, [1, 3, 4, 7]), (11, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (13, [3, 6, 7, 1]), (1, [4, 5, 1, 6]), (1, [4, 5, 1, 7]), (1, [6, 7, 1, 4]), (1, [6, 7, 1, 5]), (13, [4, 5, 3, 2]), (13, [2, 6, 3, 4]), (1, [2, 4, 3, 7]), (13, [3, 6, 2, 5]), (1, [3, 5, 2, 7]), (11, [6, 2, 3, 7]), (13, [2, 4, 5, 6]), (3, [4, 2, 5, 7]), (13, [2, 6, 7, 4]), (3, [6, 2, 7, 5]), (13, [3, 5, 4, 6]), (3, [5, 3, 4, 7]), (3, [6, 3, 7, 4]), (13, [3, 6, 7, 5]), (12, [4, 6, 7, 5])]
theorem tagsOK109_4 : checkFootprintTags B109 4 tags109_4 = true := by decide +kernel
theorem labelsOK109_4 : checkTagLabels models4 tags109_4 = true := by decide +kernel

def tags109_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1260, [2, 1, 3, 6, 0, 4]), (86, [1, 2, 0, 4, 3, 7]), (1260, [3, 0, 2, 6, 1, 5]), (86, [0, 3, 1, 5, 2, 7]), (1260, [6, 0, 1, 3, 2, 7]), (1187, [2, 0, 4, 5, 1, 6]), (86, [0, 4, 2, 5, 1, 7]), (1187, [2, 0, 6, 7, 1, 4]), (86, [0, 6, 2, 7, 1, 5]), (1187, [3, 1, 5, 4, 0, 6]), (86, [1, 5, 3, 4, 0, 7]), (86, [1, 6, 3, 7, 0, 4]), (1187, [3, 1, 6, 7, 0, 5]), (1184, [0, 4, 6, 7, 5, 1]), (1260, [2, 3, 5, 4, 6, 0]), (86, [2, 5, 4, 3, 0, 7]), (1109, [2, 6, 3, 7, 0, 4]), (1187, [6, 2, 3, 5, 0, 7]), (1187, [2, 4, 6, 7, 5, 0]), (86, [5, 6, 3, 7, 4, 0]), (1260, [3, 2, 4, 5, 6, 1]), (86, [3, 4, 5, 2, 1, 7]), (1187, [6, 2, 3, 1, 4, 7]), (1109, [3, 6, 2, 7, 1, 5]), (86, [4, 6, 2, 7, 5, 1]), (1187, [3, 5, 6, 7, 4, 1]), (1260, [6, 4, 5, 3, 2, 7])]
theorem tagsOK109_6 : checkFootprintTags B109 6 tags109_6 = true := by decide +kernel
theorem labelsOK109_6 : checkTagLabels models6 tags109_6 = true := by decide +kernel


theorem score109_0 : Erdos23Certificate89H8.block0 B109 = (-8924626075477432320000000000000) := by decide +kernel


theorem score109_1 : fastTagged1 B109 tags109_4 + 0 = (6243240673481797077884314427520) := by decide +kernel


theorem score109_2 : Erdos23Certificate89H8.independentPairScore B109 + (tg3 B109 tags109_6 + 0) = (-4522267804532067821311220448000) := by decide +kernel


theorem score109_3 : fastTagged4 B109 tags109_4 + 0 = (-28380892953646560023688055680) := by decide +kernel


theorem score109_4 : taggedBlock4 B109 tags109_6 = (0) := by decide +kernel


theorem score109_5 : Erdos23Certificate89H8.block5 B109 = (0) := by decide +kernel


theorem score109_6 : taggedBlock6 B109 tags109_6 = (0) := by decide +kernel


theorem score109_7 : taggedBlock7 B109 tags109_6 = (8381035244085447414938765760000) := by decide +kernel


theorem score109_8 : fastTagged15 B109 tags109_4 + 0 = (0) := by decide +kernel


theorem score109_9 : taggedBlock9 B109 tags109_6 = (-30078586590248528640000000000000) := by decide +kernel


theorem score109_10 : fastTagged21 B109 tags109_4 + 0 = (3365320097842482966734320819200) := by decide +kernel


theorem score109_11 : taggedBlock11 B109 tags109_6 = (0) := by decide +kernel


theorem score109_12 : taggedBlock12 B109 tags109_6 = (0) := by decide +kernel


theorem score109_13 : memoGram29 B109 tags109_3 + 0 = (10934187604272790260183107712000) := by
  have symm : Symmetric B109 := by
    change ∀ a b : Fin 8, B109 a b = B109 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B109 tags109_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B109 symm tags109_3 tagsOK109_3 labelsOK109_3,
    ← Erdos23Certificate89H8.coreBlock13 B109 symm]
  have same : B109 = Erdos23Enumeration.matrix 8 0x8066113 := packedMatrix_eq 8 0x8066113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_109


theorem score109_14 : fusedGram30 B109 tags109_4 + 0 = (13593141352569082423815600791040) := by decide +kernel


theorem score109_15 : fastTagged31 B109 tags109_4 + 0 = (2975105176065279147361481472000) := by decide +kernel


theorem score109_16 : taggedBlock16 B109 tags109_6 = (0) := by decide +kernel


theorem score109_17 : memoGram37 B109 tags109_3 + 0 = (-2891046141523159526701437350400) := by
  have symm : Symmetric B109 := by
    change ∀ a b : Fin 8, B109 a b = B109 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B109 tags109_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B109 symm tags109_3 tagsOK109_3 labelsOK109_3,
    ← Erdos23Certificate89H8.coreBlock17 B109 symm]
  have same : B109 = Erdos23Enumeration.matrix 8 0x8066113 := packedMatrix_eq 8 0x8066113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_109


theorem score109_18 : taggedBlock18 B109 tags109_6 = (-5430505365917976960000000000000) := by decide +kernel


theorem score109_19 : fastTagged43 B109 tags109_4 + 0 = (6173644660260769381497392471040) := by decide +kernel


theorem score109_20 : taggedBlock20 B109 tags109_6 = (0) := by decide +kernel


theorem score109_21 : memoGram48 B109 tags109_3 + 0 = (2575128300242007144662413478400) := by
  have symm : Symmetric B109 := by
    change ∀ a b : Fin 8, B109 a b = B109 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B109 tags109_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B109 symm tags109_3 tagsOK109_3 labelsOK109_3,
    ← Erdos23Certificate89H8.coreBlock21 B109 symm]
  have same : B109 = Erdos23Enumeration.matrix 8 0x8066113 := packedMatrix_eq 8 0x8066113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_109


theorem score109_22 : quadFast49 B109 tags109_2 + 0 = (3220630562895863987511734400000) := by
  have symm : Symmetric B109 := by
    change ∀ a b : Fin 8, B109 a b = B109 b a
    decide +kernel
  rw [quadFast_eq49 B109 symm tags109_2 tagsOK109_2]
  change taggedBlock22 B109 tags109_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B109 symm tags109_2 tagsOK109_2 labelsOK109_2,
    ← Erdos23Certificate89H8.coreBlock22 B109 symm]
  have same : B109 = Erdos23Enumeration.matrix 8 0x8066113 := packedMatrix_eq 8 0x8066113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_109


theorem score109_23 : taggedBlock23 B109 tags109_6 = (0) := by decide +kernel


theorem score109_24 : memoGram51 B109 tags109_2 + 0 = (-373034616530332993942385433600) := by
  have symm : Symmetric B109 := by
    change ∀ a b : Fin 8, B109 a b = B109 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B109 tags109_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B109 symm tags109_2 tagsOK109_2 labelsOK109_2,
    ← Erdos23Certificate89H8.coreBlock24 B109 symm]
  have same : B109 = Erdos23Enumeration.matrix 8 0x8066113 := packedMatrix_eq 8 0x8066113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_109


theorem score109_25 : Erdos23Certificate89H8.block25 B109 = (-6175722912873389568000000000000) := by decide +kernel


theorem score109_26 : taggedBlock26 B109 tags109_6 = (0) := by decide +kernel


theorem score109_27 : Erdos23Certificate89H8.compressedBlock27 B109 = (839550021262444800000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked109 : score (Erdos23Enumeration.matrix 8 0x8066113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B109 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B109 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B109 x y = Erdos23Certificate89H8Core.B109 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B109 symmetric Erdos23Certificate89H8Core.tags109_2  Erdos23Certificate89H8Core.tags109_3  Erdos23Certificate89H8Core.tags109_4  Erdos23Certificate89H8Core.tags109_6
    Erdos23Certificate89H8Core.tagsOK109_2 Erdos23Certificate89H8Core.labelsOK109_2 Erdos23Certificate89H8Core.tagsOK109_3 Erdos23Certificate89H8Core.labelsOK109_3 Erdos23Certificate89H8Core.tagsOK109_4 Erdos23Certificate89H8Core.labelsOK109_4 Erdos23Certificate89H8Core.tagsOK109_6 Erdos23Certificate89H8Core.labelsOK109_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score109_0, Erdos23Certificate89H8Core.score109_1, Erdos23Certificate89H8Core.score109_2, Erdos23Certificate89H8Core.score109_3, Erdos23Certificate89H8Core.score109_4, Erdos23Certificate89H8Core.score109_5, Erdos23Certificate89H8Core.score109_6, Erdos23Certificate89H8Core.score109_7, Erdos23Certificate89H8Core.score109_8, Erdos23Certificate89H8Core.score109_9, Erdos23Certificate89H8Core.score109_10, Erdos23Certificate89H8Core.score109_11, Erdos23Certificate89H8Core.score109_12, Erdos23Certificate89H8Core.score109_13, Erdos23Certificate89H8Core.score109_14, Erdos23Certificate89H8Core.score109_15, Erdos23Certificate89H8Core.score109_16, Erdos23Certificate89H8Core.score109_17, Erdos23Certificate89H8Core.score109_18, Erdos23Certificate89H8Core.score109_19, Erdos23Certificate89H8Core.score109_20, Erdos23Certificate89H8Core.score109_21, Erdos23Certificate89H8Core.score109_22, Erdos23Certificate89H8Core.score109_23, Erdos23Certificate89H8Core.score109_24, Erdos23Certificate89H8Core.score109_25, Erdos23Certificate89H8Core.score109_26, Erdos23Certificate89H8Core.score109_27]
  decide +kernel

end Erdos23Certificate89H8
