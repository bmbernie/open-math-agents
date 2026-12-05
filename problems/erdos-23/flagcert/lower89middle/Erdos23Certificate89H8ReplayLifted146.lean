import Erdos23Certificate89H7SmallLookup146
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B146 : Matrix 8 := fromRows 8 #[198, 41, 49, 18, 12, 6, 1, 1]

def tags146_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK146_2 : checkFootprintTags B146 2 tags146_2 = true := by decide +kernel
theorem labelsOK146_2 : checkTagLabels models2 tags146_2 = true := by decide +kernel

def tags146_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (3, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [0, 6, 3]), (1, [0, 7, 3]), (0, [0, 4, 5]), (1, [0, 6, 4]), (1, [0, 7, 4]), (1, [0, 6, 5]), (1, [0, 7, 5]), (3, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (0, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK146_3 : checkFootprintTags B146 3 tags146_3 = true := by decide +kernel
theorem labelsOK146_3 : checkTagLabels models3 tags146_3 = true := by decide +kernel

def tags146_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (11, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [0, 1, 3, 6]), (13, [0, 1, 3, 7]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (3, [0, 1, 7, 4]), (13, [0, 1, 5, 6]), (13, [0, 1, 5, 7]), (11, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [0, 2, 6, 3]), (3, [0, 2, 7, 3]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (13, [0, 2, 4, 7]), (13, [0, 2, 5, 6]), (13, [0, 2, 5, 7]), (11, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (12, [0, 3, 4, 6]), (12, [0, 3, 4, 7]), (1, [0, 6, 3, 5]), (1, [0, 7, 3, 5]), (3, [0, 6, 7, 3]), (1, [0, 6, 4, 5]), (1, [0, 7, 4, 5]), (3, [0, 6, 7, 4]), (3, [0, 6, 7, 5]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (3, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (1, [1, 5, 4, 6]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (1, [2, 5, 3, 6]), (1, [2, 5, 3, 7]), (0, [2, 3, 6, 7]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK146_4 : checkFootprintTags B146 4 tags146_4 = true := by decide +kernel
theorem labelsOK146_4 : checkTagLabels models4 tags146_4 = true := by decide +kernel

def tags146_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (1260, [0, 3, 4, 2, 1, 6]), (1260, [0, 3, 4, 2, 1, 7]), (1197, [0, 1, 5, 2, 3, 6]), (1197, [0, 1, 5, 2, 3, 7]), (1101, [0, 1, 3, 2, 6, 7]), (1197, [0, 2, 5, 1, 4, 6]), (1197, [0, 2, 5, 1, 4, 7]), (1101, [0, 2, 4, 1, 6, 7]), (1118, [0, 5, 1, 2, 6, 7]), (1187, [1, 0, 3, 4, 6, 5]), (1187, [1, 0, 3, 4, 7, 5]), (1110, [0, 3, 1, 4, 6, 7]), (1109, [0, 1, 3, 5, 6, 7]), (77, [0, 1, 5, 6, 7, 4]), (1187, [2, 0, 4, 3, 6, 5]), (1187, [2, 0, 4, 3, 7, 5]), (1110, [0, 4, 2, 3, 6, 7]), (77, [0, 2, 5, 6, 7, 3]), (1109, [0, 2, 4, 5, 6, 7]), (76, [0, 3, 4, 6, 7, 5]), (236, [1, 2, 4, 3, 5, 6]), (236, [1, 2, 4, 3, 5, 7]), (13, [3, 4, 2, 1, 6, 7]), (13, [1, 5, 2, 3, 6, 7]), (13, [2, 5, 1, 4, 6, 7]), (13, [1, 3, 4, 5, 6, 7]), (13, [2, 4, 3, 5, 6, 7])]
theorem tagsOK146_6 : checkFootprintTags B146 6 tags146_6 = true := by decide +kernel
theorem labelsOK146_6 : checkTagLabels models6 tags146_6 = true := by decide +kernel


theorem score146_0 : Erdos23Certificate89H8.block0 B146 = (-8924626075477432320000000000000) := by decide +kernel


theorem score146_1 : fastTagged1 B146 tags146_4 + 0 = (5832671058823517284732773500160) := by decide +kernel


theorem score146_2 : Erdos23Certificate89H8.independentPairScore B146 + (tg3 B146 tags146_6 + 0) = (0) := by decide +kernel


theorem score146_3 : fastTagged4 B146 tags146_4 + 0 = (-45489277609943570162012077440) := by decide +kernel


theorem score146_4 : taggedBlock4 B146 tags146_6 = (0) := by decide +kernel


theorem score146_5 : Erdos23Certificate89H8.block5 B146 = (-275754322994008320000000000000) := by decide +kernel


theorem score146_6 : taggedBlock6 B146 tags146_6 = (-6712487096124902400000000000000) := by decide +kernel


theorem score146_7 : taggedBlock7 B146 tags146_6 = (0) := by decide +kernel


theorem score146_8 : fastTagged15 B146 tags146_4 + 0 = (-25629609245661936525214220163840) := by decide +kernel


theorem score146_9 : taggedBlock9 B146 tags146_6 = (24077061991504900224000000000000) := by decide +kernel


theorem score146_10 : fastTagged21 B146 tags146_4 + 0 = (7385148114327186411115263121920) := by decide +kernel


theorem score146_11 : taggedBlock11 B146 tags146_6 = (0) := by decide +kernel


theorem score146_12 : taggedBlock12 B146 tags146_6 = (0) := by decide +kernel


theorem score146_13 : memoGram29 B146 tags146_3 + 0 = (-1360971019938401841573913478400) := by
  have symm : Symmetric B146 := by
    change ∀ a b : Fin 8, B146 a b = B146 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B146 tags146_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B146 symm tags146_3 tagsOK146_3 labelsOK146_3,
    ← Erdos23Certificate89H8.coreBlock13 B146 symm]
  have same : B146 = Erdos23Enumeration.matrix 8 0x209b13 := packedMatrix_eq 8 0x209b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_146


theorem score146_14 : fusedGram30 B146 tags146_4 + 0 = (-46596431897736653306316096000) := by decide +kernel


theorem score146_15 : fastTagged31 B146 tags146_4 + 0 = (5191103018533197529041008881920) := by decide +kernel


theorem score146_16 : taggedBlock16 B146 tags146_6 = (-4003426852730807040000000000000) := by decide +kernel


theorem score146_17 : memoGram37 B146 tags146_3 + 0 = (2951508611073050387650578672000) := by
  have symm : Symmetric B146 := by
    change ∀ a b : Fin 8, B146 a b = B146 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B146 tags146_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B146 symm tags146_3 tagsOK146_3 labelsOK146_3,
    ← Erdos23Certificate89H8.coreBlock17 B146 symm]
  have same : B146 = Erdos23Enumeration.matrix 8 0x209b13 := packedMatrix_eq 8 0x209b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_146


theorem score146_18 : taggedBlock18 B146 tags146_6 = (3029012736931843200000000000000) := by decide +kernel


theorem score146_19 : fastTagged43 B146 tags146_4 + 0 = (8784231010974384798916504270080) := by decide +kernel


theorem score146_20 : taggedBlock20 B146 tags146_6 = (-12847228385261719680000000000000) := by decide +kernel


theorem score146_21 : memoGram48 B146 tags146_3 + 0 = (-2310268509486680945810548617600) := by
  have symm : Symmetric B146 := by
    change ∀ a b : Fin 8, B146 a b = B146 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B146 tags146_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B146 symm tags146_3 tagsOK146_3 labelsOK146_3,
    ← Erdos23Certificate89H8.coreBlock21 B146 symm]
  have same : B146 = Erdos23Enumeration.matrix 8 0x209b13 := packedMatrix_eq 8 0x209b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_146


theorem score146_22 : quadFast49 B146 tags146_2 + 0 = (2008039528018655864808457536000) := by
  have symm : Symmetric B146 := by
    change ∀ a b : Fin 8, B146 a b = B146 b a
    decide +kernel
  rw [quadFast_eq49 B146 symm tags146_2 tagsOK146_2]
  change taggedBlock22 B146 tags146_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B146 symm tags146_2 tagsOK146_2 labelsOK146_2,
    ← Erdos23Certificate89H8.coreBlock22 B146 symm]
  have same : B146 = Erdos23Enumeration.matrix 8 0x209b13 := packedMatrix_eq 8 0x209b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_146


theorem score146_23 : taggedBlock23 B146 tags146_6 = (10643482949584826880000000000000) := by decide +kernel


theorem score146_24 : memoGram51 B146 tags146_2 + 0 = (-660497912940357341988330931200) := by
  have symm : Symmetric B146 := by
    change ∀ a b : Fin 8, B146 a b = B146 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B146 tags146_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B146 symm tags146_2 tagsOK146_2 labelsOK146_2,
    ← Erdos23Certificate89H8.coreBlock24 B146 symm]
  have same : B146 = Erdos23Enumeration.matrix 8 0x209b13 := packedMatrix_eq 8 0x209b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_146


theorem score146_25 : Erdos23Certificate89H8.block25 B146 = (-4716220668732220032000000000000) := by decide +kernel


theorem score146_26 : taggedBlock26 B146 tags146_6 = (0) := by decide +kernel


theorem score146_27 : Erdos23Certificate89H8.compressedBlock27 B146 = (-2482150866288730560000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked146 : score (Erdos23Enumeration.matrix 8 0x209b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B146 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B146 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B146 x y = Erdos23Certificate89H8Core.B146 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B146 symmetric Erdos23Certificate89H8Core.tags146_2  Erdos23Certificate89H8Core.tags146_3  Erdos23Certificate89H8Core.tags146_4  Erdos23Certificate89H8Core.tags146_6
    Erdos23Certificate89H8Core.tagsOK146_2 Erdos23Certificate89H8Core.labelsOK146_2 Erdos23Certificate89H8Core.tagsOK146_3 Erdos23Certificate89H8Core.labelsOK146_3 Erdos23Certificate89H8Core.tagsOK146_4 Erdos23Certificate89H8Core.labelsOK146_4 Erdos23Certificate89H8Core.tagsOK146_6 Erdos23Certificate89H8Core.labelsOK146_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score146_0, Erdos23Certificate89H8Core.score146_1, Erdos23Certificate89H8Core.score146_2, Erdos23Certificate89H8Core.score146_3, Erdos23Certificate89H8Core.score146_4, Erdos23Certificate89H8Core.score146_5, Erdos23Certificate89H8Core.score146_6, Erdos23Certificate89H8Core.score146_7, Erdos23Certificate89H8Core.score146_8, Erdos23Certificate89H8Core.score146_9, Erdos23Certificate89H8Core.score146_10, Erdos23Certificate89H8Core.score146_11, Erdos23Certificate89H8Core.score146_12, Erdos23Certificate89H8Core.score146_13, Erdos23Certificate89H8Core.score146_14, Erdos23Certificate89H8Core.score146_15, Erdos23Certificate89H8Core.score146_16, Erdos23Certificate89H8Core.score146_17, Erdos23Certificate89H8Core.score146_18, Erdos23Certificate89H8Core.score146_19, Erdos23Certificate89H8Core.score146_20, Erdos23Certificate89H8Core.score146_21, Erdos23Certificate89H8Core.score146_22, Erdos23Certificate89H8Core.score146_23, Erdos23Certificate89H8Core.score146_24, Erdos23Certificate89H8Core.score146_25, Erdos23Certificate89H8Core.score146_26, Erdos23Certificate89H8Core.score146_27]
  decide +kernel

end Erdos23Certificate89H8
