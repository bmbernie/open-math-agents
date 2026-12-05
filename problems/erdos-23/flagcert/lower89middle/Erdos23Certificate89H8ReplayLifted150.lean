import Erdos23Certificate89H7SmallLookup150
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B150 : Matrix 8 := fromRows 8 #[70, 41, 49, 18, 12, 6, 129, 64]

def tags150_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK150_2 : checkFootprintTags B150 2 tags150_2 = true := by decide +kernel
theorem labelsOK150_2 : checkTagLabels models2 tags150_2 = true := by decide +kernel

def tags150_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [0, 6, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (0, [0, 5, 7]), (3, [6, 0, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (1, [6, 7, 1]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (0, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (1, [6, 7, 2]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (1, [6, 7, 3]), (0, [4, 5, 6]), (0, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK150_3 : checkFootprintTags B150 3 tags150_3 = true := by decide +kernel
theorem labelsOK150_3 : checkTagLabels models3 tags150_3 = true := by decide +kernel

def tags150_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [0, 1, 3, 6]), (3, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (1, [0, 1, 4, 7]), (13, [0, 1, 5, 6]), (3, [1, 0, 5, 7]), (13, [0, 6, 7, 1]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [0, 2, 6, 3]), (1, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 5, 6]), (3, [2, 0, 5, 7]), (13, [0, 6, 7, 2]), (1, [3, 4, 0, 5]), (12, [0, 3, 4, 6]), (1, [3, 4, 0, 7]), (1, [0, 6, 3, 5]), (0, [0, 3, 5, 7]), (3, [6, 0, 7, 3]), (1, [0, 6, 4, 5]), (0, [0, 4, 5, 7]), (3, [6, 0, 7, 4]), (3, [6, 0, 7, 5]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (1, [6, 7, 1, 2]), (13, [1, 3, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (3, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (12, [1, 6, 7, 3]), (1, [1, 5, 4, 6]), (1, [1, 5, 4, 7]), (1, [6, 7, 1, 4]), (12, [1, 6, 7, 5]), (13, [2, 4, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (1, [2, 5, 3, 6]), (1, [2, 5, 3, 7]), (1, [6, 7, 2, 3]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (12, [2, 6, 7, 4]), (12, [2, 6, 7, 5]), (1, [3, 4, 5, 6]), (1, [3, 4, 5, 7]), (12, [3, 6, 7, 4]), (1, [6, 7, 3, 5]), (1, [6, 7, 4, 5])]
theorem tagsOK150_4 : checkFootprintTags B150 4 tags150_4 = true := by decide +kernel
theorem labelsOK150_4 : checkTagLabels models4 tags150_4 = true := by decide +kernel

def tags150_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (1260, [0, 3, 4, 2, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (1197, [0, 1, 5, 2, 3, 6]), (94, [1, 2, 0, 5, 3, 7]), (1187, [0, 1, 6, 7, 3, 2]), (1197, [0, 2, 5, 1, 4, 6]), (94, [2, 1, 0, 5, 4, 7]), (1187, [0, 2, 6, 7, 4, 1]), (3298, [0, 5, 6, 7, 1, 2]), (1187, [1, 0, 3, 4, 6, 5]), (77, [1, 3, 4, 0, 5, 7]), (1196, [3, 6, 0, 1, 7, 4]), (1110, [1, 6, 0, 7, 3, 5]), (86, [1, 6, 0, 7, 5, 4]), (1187, [2, 0, 4, 3, 6, 5]), (77, [2, 4, 3, 0, 5, 7]), (1196, [4, 6, 0, 2, 7, 3]), (86, [2, 6, 0, 7, 5, 3]), (1110, [2, 6, 0, 7, 4, 5]), (76, [6, 3, 4, 0, 7, 5]), (236, [1, 2, 4, 3, 5, 6]), (236, [1, 2, 4, 3, 5, 7]), (1185, [3, 4, 6, 7, 2, 1]), (1185, [1, 5, 6, 7, 2, 3]), (1185, [2, 5, 6, 7, 1, 4]), (1185, [1, 3, 6, 7, 4, 5]), (1185, [2, 4, 6, 7, 3, 5])]
theorem tagsOK150_6 : checkFootprintTags B150 6 tags150_6 = true := by decide +kernel
theorem labelsOK150_6 : checkTagLabels models6 tags150_6 = true := by decide +kernel


theorem score150_0 : Erdos23Certificate89H8.block0 B150 = (-8924626075477432320000000000000) := by decide +kernel


theorem score150_1 : fastTagged1 B150 tags150_4 + 0 = (-5402049161435633547726728451840) := by decide +kernel


theorem score150_2 : Erdos23Certificate89H8.independentPairScore B150 + (tg3 B150 tags150_6 + 0) = (0) := by decide +kernel


theorem score150_3 : fastTagged4 B150 tags150_4 + 0 = (195204267979438396199179317120) := by decide +kernel


theorem score150_4 : taggedBlock4 B150 tags150_6 = (0) := by decide +kernel


theorem score150_5 : Erdos23Certificate89H8.block5 B150 = (627578804055329280000000000000) := by decide +kernel


theorem score150_6 : taggedBlock6 B150 tags150_6 = (-6712487096124902400000000000000) := by decide +kernel


theorem score150_7 : taggedBlock7 B150 tags150_6 = (0) := by decide +kernel


theorem score150_8 : fastTagged15 B150 tags150_4 + 0 = (-4020939895908694942591185697920) := by decide +kernel


theorem score150_9 : taggedBlock9 B150 tags150_6 = (-14021056663883127936000000000000) := by decide +kernel


theorem score150_10 : fastTagged21 B150 tags150_4 + 0 = (-2164254645747840822851359829760) := by decide +kernel


theorem score150_11 : taggedBlock11 B150 tags150_6 = (33893522659970989852470923520000) := by decide +kernel


theorem score150_12 : taggedBlock12 B150 tags150_6 = (13165051086189326347961990976000) := by decide +kernel


theorem score150_13 : memoGram29 B150 tags150_3 + 0 = (-290209868304768766287035625600) := by
  have symm : Symmetric B150 := by
    change ∀ a b : Fin 8, B150 a b = B150 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B150 tags150_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B150 symm tags150_3 tagsOK150_3 labelsOK150_3,
    ← Erdos23Certificate89H8.coreBlock13 B150 symm]
  have same : B150 = Erdos23Enumeration.matrix 8 0x8009b13 := packedMatrix_eq 8 0x8009b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_150


theorem score150_14 : fusedGram30 B150 tags150_4 + 0 = (384362339754962514562744216320) := by decide +kernel


theorem score150_15 : fastTagged31 B150 tags150_4 + 0 = (1266863283549833161476962684160) := by decide +kernel


theorem score150_16 : taggedBlock16 B150 tags150_6 = (-2621998572146539265780565696000) := by decide +kernel


theorem score150_17 : memoGram37 B150 tags150_3 + 0 = (54396011897151929098959110400) := by
  have symm : Symmetric B150 := by
    change ∀ a b : Fin 8, B150 a b = B150 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B150 tags150_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B150 symm tags150_3 tagsOK150_3 labelsOK150_3,
    ← Erdos23Certificate89H8.coreBlock17 B150 symm]
  have same : B150 = Erdos23Enumeration.matrix 8 0x8009b13 := packedMatrix_eq 8 0x8009b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_150


theorem score150_18 : taggedBlock18 B150 tags150_6 = (10084285113236611200000000000000) := by decide +kernel


theorem score150_19 : fastTagged43 B150 tags150_4 + 0 = (10574315170795247166271291392000) := by decide +kernel


theorem score150_20 : taggedBlock20 B150 tags150_6 = (-15174763916126855040000000000000) := by decide +kernel


theorem score150_21 : memoGram48 B150 tags150_3 + 0 = (3870667674790425161301727478400) := by
  have symm : Symmetric B150 := by
    change ∀ a b : Fin 8, B150 a b = B150 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B150 tags150_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B150 symm tags150_3 tagsOK150_3 labelsOK150_3,
    ← Erdos23Certificate89H8.coreBlock21 B150 symm]
  have same : B150 = Erdos23Enumeration.matrix 8 0x8009b13 := packedMatrix_eq 8 0x8009b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_150


theorem score150_22 : quadFast49 B150 tags150_2 + 0 = (2585042211409727738526950400000) := by
  have symm : Symmetric B150 := by
    change ∀ a b : Fin 8, B150 a b = B150 b a
    decide +kernel
  rw [quadFast_eq49 B150 symm tags150_2 tagsOK150_2]
  change taggedBlock22 B150 tags150_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B150 symm tags150_2 tagsOK150_2 labelsOK150_2,
    ← Erdos23Certificate89H8.coreBlock22 B150 symm]
  have same : B150 = Erdos23Enumeration.matrix 8 0x8009b13 := packedMatrix_eq 8 0x8009b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_150


theorem score150_23 : taggedBlock23 B150 tags150_6 = (0) := by decide +kernel


theorem score150_24 : memoGram51 B150 tags150_2 + 0 = (-482995974014838638276275584000) := by
  have symm : Symmetric B150 := by
    change ∀ a b : Fin 8, B150 a b = B150 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B150 tags150_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B150 symm tags150_2 tagsOK150_2 labelsOK150_2,
    ← Erdos23Certificate89H8.coreBlock24 B150 symm]
  have same : B150 = Erdos23Enumeration.matrix 8 0x8009b13 := packedMatrix_eq 8 0x8009b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_150


theorem score150_25 : Erdos23Certificate89H8.block25 B150 = (-12795129718363149696000000000000) := by decide +kernel


theorem score150_26 : taggedBlock26 B150 tags150_6 = (0) := by decide +kernel


theorem score150_27 : Erdos23Certificate89H8.compressedBlock27 B150 = (-4193504421049722240000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked150 : score (Erdos23Enumeration.matrix 8 0x8009b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B150 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B150 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B150 x y = Erdos23Certificate89H8Core.B150 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B150 symmetric Erdos23Certificate89H8Core.tags150_2  Erdos23Certificate89H8Core.tags150_3  Erdos23Certificate89H8Core.tags150_4  Erdos23Certificate89H8Core.tags150_6
    Erdos23Certificate89H8Core.tagsOK150_2 Erdos23Certificate89H8Core.labelsOK150_2 Erdos23Certificate89H8Core.tagsOK150_3 Erdos23Certificate89H8Core.labelsOK150_3 Erdos23Certificate89H8Core.tagsOK150_4 Erdos23Certificate89H8Core.labelsOK150_4 Erdos23Certificate89H8Core.tagsOK150_6 Erdos23Certificate89H8Core.labelsOK150_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score150_0, Erdos23Certificate89H8Core.score150_1, Erdos23Certificate89H8Core.score150_2, Erdos23Certificate89H8Core.score150_3, Erdos23Certificate89H8Core.score150_4, Erdos23Certificate89H8Core.score150_5, Erdos23Certificate89H8Core.score150_6, Erdos23Certificate89H8Core.score150_7, Erdos23Certificate89H8Core.score150_8, Erdos23Certificate89H8Core.score150_9, Erdos23Certificate89H8Core.score150_10, Erdos23Certificate89H8Core.score150_11, Erdos23Certificate89H8Core.score150_12, Erdos23Certificate89H8Core.score150_13, Erdos23Certificate89H8Core.score150_14, Erdos23Certificate89H8Core.score150_15, Erdos23Certificate89H8Core.score150_16, Erdos23Certificate89H8Core.score150_17, Erdos23Certificate89H8Core.score150_18, Erdos23Certificate89H8Core.score150_19, Erdos23Certificate89H8Core.score150_20, Erdos23Certificate89H8Core.score150_21, Erdos23Certificate89H8Core.score150_22, Erdos23Certificate89H8Core.score150_23, Erdos23Certificate89H8Core.score150_24, Erdos23Certificate89H8Core.score150_25, Erdos23Certificate89H8Core.score150_26, Erdos23Certificate89H8Core.score150_27]
  decide +kernel

end Erdos23Certificate89H8
