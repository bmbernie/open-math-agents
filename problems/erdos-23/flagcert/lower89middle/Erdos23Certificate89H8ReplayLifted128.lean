import Erdos23Certificate89H7SmallLookup128
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B128 : Matrix 8 := fromRows 8 #[38, 9, 17, 82, 12, 1, 8, 0]

def tags128_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK128_2 : checkFootprintTags B128 2 tags128_2 = true := by decide +kernel
theorem labelsOK128_2 : checkTagLabels models2 tags128_2 = true := by decide +kernel

def tags128_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (1, [3, 6, 0]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (1, [3, 6, 2]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (3, [3, 4, 6]), (1, [3, 4, 7]), (1, [3, 6, 5]), (0, [3, 5, 7]), (1, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK128_3 : checkFootprintTags B128 3 tags128_3 = true := by decide +kernel
theorem labelsOK128_3 : checkTagLabels models3 tags128_3 = true := by decide +kernel

def tags128_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (13, [1, 3, 6, 0]), (3, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (3, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (12, [0, 3, 6, 2]), (1, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (12, [0, 3, 4, 5]), (3, [3, 4, 6, 0]), (1, [3, 4, 0, 7]), (12, [0, 3, 6, 5]), (1, [0, 5, 3, 7]), (1, [3, 6, 0, 7]), (1, [0, 5, 4, 6]), (1, [0, 5, 4, 7]), (0, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (3, [3, 1, 6, 2]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (3, [3, 1, 4, 5]), (11, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (3, [3, 1, 6, 5]), (1, [1, 3, 5, 7]), (3, [3, 1, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (3, [4, 2, 3, 5]), (13, [3, 4, 2, 6]), (3, [4, 2, 3, 7]), (1, [3, 6, 2, 5]), (0, [2, 3, 5, 7]), (1, [3, 6, 2, 7]), (1, [2, 4, 5, 6]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (3, [3, 4, 6, 5]), (1, [3, 4, 5, 7]), (3, [3, 4, 6, 7]), (1, [3, 6, 5, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK128_4 : checkFootprintTags B128 4 tags128_4 = true := by decide +kernel
theorem labelsOK128_4 : checkTagLabels models4 tags128_4 = true := by decide +kernel

def tags128_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [3, 0, 2, 4, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (1110, [0, 3, 1, 6, 2, 5]), (77, [0, 1, 3, 2, 5, 7]), (86, [0, 3, 1, 6, 2, 7]), (77, [0, 2, 4, 1, 5, 6]), (77, [0, 2, 4, 1, 5, 7]), (13, [0, 2, 4, 1, 6, 7]), (11, [0, 1, 2, 5, 6, 7]), (1110, [3, 0, 1, 5, 4, 6]), (86, [0, 3, 1, 4, 5, 7]), (77, [3, 1, 0, 4, 6, 7]), (86, [0, 3, 1, 6, 5, 7]), (3, [0, 1, 5, 4, 6, 7]), (1196, [0, 3, 4, 2, 6, 5]), (86, [0, 4, 2, 3, 5, 7]), (86, [2, 3, 4, 6, 0, 7]), (76, [0, 3, 6, 2, 5, 7]), (13, [0, 2, 4, 5, 6, 7]), (76, [3, 0, 5, 4, 6, 7]), (77, [3, 4, 2, 1, 6, 5]), (13, [3, 4, 2, 1, 5, 7]), (77, [3, 4, 2, 1, 6, 7]), (3, [3, 1, 6, 2, 5, 7]), (1, [2, 4, 1, 5, 6, 7]), (11, [3, 1, 4, 6, 5, 7]), (13, [3, 4, 2, 6, 5, 7])]
theorem tagsOK128_6 : checkFootprintTags B128 6 tags128_6 = true := by decide +kernel
theorem labelsOK128_6 : checkTagLabels models6 tags128_6 = true := by decide +kernel


theorem score128_0 : Erdos23Certificate89H8.block0 B128 = (16819487603784391680000000000000) := by decide +kernel


theorem score128_1 : fastTagged1 B128 tags128_4 + 0 = (-2416139742858538627617963978240) := by decide +kernel


theorem score128_2 : Erdos23Certificate89H8.independentPairScore B128 + (tg3 B128 tags128_6 + 0) = (0) := by decide +kernel


theorem score128_3 : fastTagged4 B128 tags128_4 + 0 = (-820555266579642388825765922880) := by decide +kernel


theorem score128_4 : taggedBlock4 B128 tags128_6 = (0) := by decide +kernel


theorem score128_5 : Erdos23Certificate89H8.block5 B128 = (1160069910526517760000000000000) := by decide +kernel


theorem score128_6 : taggedBlock6 B128 tags128_6 = (-15940806842775386880000000000000) := by decide +kernel


theorem score128_7 : taggedBlock7 B128 tags128_6 = (0) := by decide +kernel


theorem score128_8 : fastTagged15 B128 tags128_4 + 0 = (0) := by decide +kernel


theorem score128_9 : taggedBlock9 B128 tags128_6 = (-1772293812305296896000000000000) := by decide +kernel


theorem score128_10 : fastTagged21 B128 tags128_4 + 0 = (3889725758279059999827134361600) := by decide +kernel


theorem score128_11 : taggedBlock11 B128 tags128_6 = (-32386771970308990080000000000000) := by decide +kernel


theorem score128_12 : taggedBlock12 B128 tags128_6 = (445569195964160817357998112000) := by decide +kernel


theorem score128_13 : memoGram29 B128 tags128_3 + 0 = (1775192836050219470554002009600) := by
  have symm : Symmetric B128 := by
    change ∀ a b : Fin 8, B128 a b = B128 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B128 tags128_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B128 symm tags128_3 tagsOK128_3 labelsOK128_3,
    ← Erdos23Certificate89H8.coreBlock13 B128 symm]
  have same : B128 = Erdos23Enumeration.matrix 8 0x40713 := packedMatrix_eq 8 0x40713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_128


theorem score128_14 : fusedGram30 B128 tags128_4 + 0 = (2456460885858749480944620414720) := by decide +kernel


theorem score128_15 : fastTagged31 B128 tags128_4 + 0 = (5107384772561937282140558714880) := by decide +kernel


theorem score128_16 : taggedBlock16 B128 tags128_6 = (-8502014086214584320000000000000) := by decide +kernel


theorem score128_17 : memoGram37 B128 tags128_3 + 0 = (18674239834421062672187794464000) := by
  have symm : Symmetric B128 := by
    change ∀ a b : Fin 8, B128 a b = B128 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B128 tags128_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B128 symm tags128_3 tagsOK128_3 labelsOK128_3,
    ← Erdos23Certificate89H8.coreBlock17 B128 symm]
  have same : B128 = Erdos23Enumeration.matrix 8 0x40713 := packedMatrix_eq 8 0x40713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_128


theorem score128_18 : taggedBlock18 B128 tags128_6 = (-15376942665712393920000000000000) := by decide +kernel


theorem score128_19 : fastTagged43 B128 tags128_4 + 0 = (19570330463799733783012047594240) := by decide +kernel


theorem score128_20 : taggedBlock20 B128 tags128_6 = (2022609241390066560000000000000) := by decide +kernel


theorem score128_21 : memoGram48 B128 tags128_3 + 0 = (-1819999325705560580410385001600) := by
  have symm : Symmetric B128 := by
    change ∀ a b : Fin 8, B128 a b = B128 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B128 tags128_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B128 symm tags128_3 tagsOK128_3 labelsOK128_3,
    ← Erdos23Certificate89H8.coreBlock21 B128 symm]
  have same : B128 = Erdos23Enumeration.matrix 8 0x40713 := packedMatrix_eq 8 0x40713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_128


theorem score128_22 : quadFast49 B128 tags128_2 + 0 = (1125222326630027909147763360000) := by
  have symm : Symmetric B128 := by
    change ∀ a b : Fin 8, B128 a b = B128 b a
    decide +kernel
  rw [quadFast_eq49 B128 symm tags128_2 tagsOK128_2]
  change taggedBlock22 B128 tags128_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B128 symm tags128_2 tagsOK128_2 labelsOK128_2,
    ← Erdos23Certificate89H8.coreBlock22 B128 symm]
  have same : B128 = Erdos23Enumeration.matrix 8 0x40713 := packedMatrix_eq 8 0x40713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_128


theorem score128_23 : taggedBlock23 B128 tags128_6 = (0) := by decide +kernel


theorem score128_24 : memoGram51 B128 tags128_2 + 0 = (504986986231655181306668985600) := by
  have symm : Symmetric B128 := by
    change ∀ a b : Fin 8, B128 a b = B128 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B128 tags128_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B128 symm tags128_2 tagsOK128_2 labelsOK128_2,
    ← Erdos23Certificate89H8.coreBlock24 B128 symm]
  have same : B128 = Erdos23Enumeration.matrix 8 0x40713 := packedMatrix_eq 8 0x40713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_128


theorem score128_25 : Erdos23Certificate89H8.block25 B128 = (2134417504067912448000000000000) := by decide +kernel


theorem score128_26 : taggedBlock26 B128 tags128_6 = (0) := by decide +kernel


theorem score128_27 : Erdos23Certificate89H8.compressedBlock27 B128 = (3229890389420808960000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked128 : score (Erdos23Enumeration.matrix 8 0x40713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B128 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B128 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B128 x y = Erdos23Certificate89H8Core.B128 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B128 symmetric Erdos23Certificate89H8Core.tags128_2  Erdos23Certificate89H8Core.tags128_3  Erdos23Certificate89H8Core.tags128_4  Erdos23Certificate89H8Core.tags128_6
    Erdos23Certificate89H8Core.tagsOK128_2 Erdos23Certificate89H8Core.labelsOK128_2 Erdos23Certificate89H8Core.tagsOK128_3 Erdos23Certificate89H8Core.labelsOK128_3 Erdos23Certificate89H8Core.tagsOK128_4 Erdos23Certificate89H8Core.labelsOK128_4 Erdos23Certificate89H8Core.tagsOK128_6 Erdos23Certificate89H8Core.labelsOK128_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score128_0, Erdos23Certificate89H8Core.score128_1, Erdos23Certificate89H8Core.score128_2, Erdos23Certificate89H8Core.score128_3, Erdos23Certificate89H8Core.score128_4, Erdos23Certificate89H8Core.score128_5, Erdos23Certificate89H8Core.score128_6, Erdos23Certificate89H8Core.score128_7, Erdos23Certificate89H8Core.score128_8, Erdos23Certificate89H8Core.score128_9, Erdos23Certificate89H8Core.score128_10, Erdos23Certificate89H8Core.score128_11, Erdos23Certificate89H8Core.score128_12, Erdos23Certificate89H8Core.score128_13, Erdos23Certificate89H8Core.score128_14, Erdos23Certificate89H8Core.score128_15, Erdos23Certificate89H8Core.score128_16, Erdos23Certificate89H8Core.score128_17, Erdos23Certificate89H8Core.score128_18, Erdos23Certificate89H8Core.score128_19, Erdos23Certificate89H8Core.score128_20, Erdos23Certificate89H8Core.score128_21, Erdos23Certificate89H8Core.score128_22, Erdos23Certificate89H8Core.score128_23, Erdos23Certificate89H8Core.score128_24, Erdos23Certificate89H8Core.score128_25, Erdos23Certificate89H8Core.score128_26, Erdos23Certificate89H8Core.score128_27]
  decide +kernel

end Erdos23Certificate89H8
