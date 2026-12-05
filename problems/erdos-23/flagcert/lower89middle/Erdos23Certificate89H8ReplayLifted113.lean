import Erdos23Certificate89H7SmallLookup113
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B113 : Matrix 8 := fromRows 8 #[134, 9, 17, 18, 12, 64, 32, 1]

def tags113_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK113_2 : checkFootprintTags B113 2 tags113_2 = true := by decide +kernel
theorem labelsOK113_2 : checkTagLabels models2 tags113_2 = true := by decide +kernel

def tags113_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (3, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [0, 7, 3]), (0, [0, 4, 5]), (0, [0, 4, 6]), (1, [0, 7, 4]), (1, [5, 6, 0]), (1, [0, 7, 5]), (1, [0, 7, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [5, 6, 1]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [5, 6, 2]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [5, 6, 4]), (0, [4, 5, 7]), (0, [4, 6, 7]), (1, [5, 6, 7])]
theorem tagsOK113_3 : checkFootprintTags B113 3 tags113_3 = true := by decide +kernel
theorem labelsOK113_3 : checkTagLabels models3 tags113_3 = true := by decide +kernel

def tags113_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (11, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (3, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (13, [0, 1, 3, 7]), (1, [0, 1, 4, 5]), (1, [0, 1, 4, 6]), (3, [0, 1, 7, 4]), (12, [0, 5, 6, 1]), (3, [0, 1, 7, 5]), (3, [0, 1, 7, 6]), (13, [2, 4, 3, 0]), (1, [0, 2, 3, 5]), (1, [0, 2, 3, 6]), (3, [0, 2, 7, 3]), (3, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (12, [0, 5, 6, 2]), (3, [0, 2, 7, 5]), (3, [0, 2, 7, 6]), (1, [3, 4, 0, 5]), (1, [3, 4, 0, 6]), (12, [0, 3, 4, 7]), (1, [5, 6, 0, 3]), (1, [0, 7, 3, 5]), (1, [0, 7, 3, 6]), (1, [5, 6, 0, 4]), (1, [0, 7, 4, 5]), (1, [0, 7, 4, 6]), (12, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (1, [5, 6, 1, 2]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (3, [3, 1, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (12, [1, 5, 6, 3]), (1, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (1, [5, 6, 1, 4]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (1, [5, 6, 1, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (1, [5, 6, 2, 3]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (12, [2, 5, 6, 4]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [5, 6, 2, 7]), (12, [3, 5, 6, 4]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (1, [5, 6, 3, 7]), (1, [5, 6, 4, 7])]
theorem tagsOK113_4 : checkFootprintTags B113 4 tags113_4 = true := by decide +kernel
theorem labelsOK113_4 : checkTagLabels models4 tags113_4 = true := by decide +kernel

def tags113_6 : List (RootTag 8) := [(236, [0, 3, 4, 2, 1, 5]), (236, [0, 3, 4, 2, 1, 6]), (1260, [0, 3, 4, 2, 1, 7]), (1185, [0, 1, 5, 6, 3, 2]), (77, [0, 1, 3, 2, 7, 5]), (77, [0, 1, 3, 2, 7, 6]), (1185, [0, 2, 5, 6, 4, 1]), (77, [0, 2, 4, 1, 7, 5]), (77, [0, 2, 4, 1, 7, 6]), (1100, [0, 5, 6, 1, 2, 7]), (1185, [1, 3, 5, 6, 4, 0]), (86, [0, 3, 1, 4, 7, 5]), (86, [0, 3, 1, 4, 7, 6]), (1185, [0, 1, 5, 6, 3, 7]), (76, [0, 5, 6, 1, 7, 4]), (1185, [2, 4, 5, 6, 3, 0]), (86, [0, 4, 2, 3, 7, 5]), (86, [0, 4, 2, 3, 7, 6]), (76, [0, 5, 6, 2, 7, 3]), (1185, [0, 2, 5, 6, 4, 7]), (1184, [0, 3, 5, 6, 4, 7]), (1185, [3, 4, 5, 6, 2, 1]), (13, [3, 4, 2, 1, 5, 7]), (13, [3, 4, 2, 1, 6, 7]), (12, [1, 5, 6, 3, 2, 7]), (12, [2, 5, 6, 4, 1, 7]), (76, [3, 5, 6, 1, 4, 7]), (76, [4, 5, 6, 2, 3, 7])]
theorem tagsOK113_6 : checkFootprintTags B113 6 tags113_6 = true := by decide +kernel
theorem labelsOK113_6 : checkTagLabels models6 tags113_6 = true := by decide +kernel


theorem score113_0 : Erdos23Certificate89H8.block0 B113 = (16819487603784391680000000000000) := by decide +kernel


theorem score113_1 : fastTagged1 B113 tags113_4 + 0 = (19335056716576221304322599107840) := by decide +kernel


theorem score113_2 : Erdos23Certificate89H8.independentPairScore B113 + (tg3 B113 tags113_6 + 0) = (-10879454307594452098094630208000) := by decide +kernel


theorem score113_3 : fastTagged4 B113 tags113_4 + 0 = (1226951312125621418235709434240) := by decide +kernel


theorem score113_4 : taggedBlock4 B113 tags113_6 = (0) := by decide +kernel


theorem score113_5 : Erdos23Certificate89H8.block5 B113 = (532491106471188480000000000000) := by decide +kernel


theorem score113_6 : taggedBlock6 B113 tags113_6 = (-25685841310745141795029592832000) := by decide +kernel


theorem score113_7 : taggedBlock7 B113 tags113_6 = (0) := by decide +kernel


theorem score113_8 : fastTagged15 B113 tags113_4 + 0 = (0) := by decide +kernel


theorem score113_9 : taggedBlock9 B113 tags113_6 = (-7595652239908862976000000000000) := by decide +kernel


theorem score113_10 : fastTagged21 B113 tags113_4 + 0 = (-5001664383102661137969847822080) := by decide +kernel


theorem score113_11 : taggedBlock11 B113 tags113_6 = (0) := by decide +kernel


theorem score113_12 : taggedBlock12 B113 tags113_6 = (0) := by decide +kernel


theorem score113_13 : memoGram29 B113 tags113_3 + 0 = (-1695618585097813028361640377600) := by
  have symm : Symmetric B113 := by
    change ∀ a b : Fin 8, B113 a b = B113 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B113 tags113_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B113 symm tags113_3 tagsOK113_3 labelsOK113_3,
    ← Erdos23Certificate89H8.coreBlock13 B113 symm]
  have same : B113 = Erdos23Enumeration.matrix 8 0x300313 := packedMatrix_eq 8 0x300313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_113


theorem score113_14 : fusedGram30 B113 tags113_4 + 0 = (2690336251847873401982347057920) := by decide +kernel


theorem score113_15 : fastTagged31 B113 tags113_4 + 0 = (3934817761917034069793041751040) := by decide +kernel


theorem score113_16 : taggedBlock16 B113 tags113_6 = (32503419595150468979903602560000) := by decide +kernel


theorem score113_17 : memoGram37 B113 tags113_3 + 0 = (-10258083845013505339295430019200) := by
  have symm : Symmetric B113 := by
    change ∀ a b : Fin 8, B113 a b = B113 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B113 tags113_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B113 symm tags113_3 tagsOK113_3 labelsOK113_3,
    ← Erdos23Certificate89H8.coreBlock17 B113 symm]
  have same : B113 = Erdos23Enumeration.matrix 8 0x300313 := packedMatrix_eq 8 0x300313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_113


theorem score113_18 : taggedBlock18 B113 tags113_6 = (19710153610342272000000000000000) := by decide +kernel


theorem score113_19 : fastTagged43 B113 tags113_4 + 0 = (-4703159505216204130169141199360) := by decide +kernel


theorem score113_20 : taggedBlock20 B113 tags113_6 = (-18639419178657150720000000000000) := by decide +kernel


theorem score113_21 : memoGram48 B113 tags113_3 + 0 = (-4638188342800858341651590265600) := by
  have symm : Symmetric B113 := by
    change ∀ a b : Fin 8, B113 a b = B113 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B113 tags113_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B113 symm tags113_3 tagsOK113_3 labelsOK113_3,
    ← Erdos23Certificate89H8.coreBlock21 B113 symm]
  have same : B113 = Erdos23Enumeration.matrix 8 0x300313 := packedMatrix_eq 8 0x300313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_113


theorem score113_22 : quadFast49 B113 tags113_2 + 0 = (-157189948217512973834391936000) := by
  have symm : Symmetric B113 := by
    change ∀ a b : Fin 8, B113 a b = B113 b a
    decide +kernel
  rw [quadFast_eq49 B113 symm tags113_2 tagsOK113_2]
  change taggedBlock22 B113 tags113_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B113 symm tags113_2 tagsOK113_2 labelsOK113_2,
    ← Erdos23Certificate89H8.coreBlock22 B113 symm]
  have same : B113 = Erdos23Enumeration.matrix 8 0x300313 := packedMatrix_eq 8 0x300313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_113


theorem score113_23 : taggedBlock23 B113 tags113_6 = (0) := by decide +kernel


theorem score113_24 : memoGram51 B113 tags113_2 + 0 = (-1708392500530718277632704300800) := by
  have symm : Symmetric B113 := by
    change ∀ a b : Fin 8, B113 a b = B113 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B113 tags113_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B113 symm tags113_2 tagsOK113_2 labelsOK113_2,
    ← Erdos23Certificate89H8.coreBlock24 B113 symm]
  have same : B113 = Erdos23Enumeration.matrix 8 0x300313 := packedMatrix_eq 8 0x300313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_113


theorem score113_25 : Erdos23Certificate89H8.block25 B113 = (-8594542633419300096000000000000) := by decide +kernel


theorem score113_26 : taggedBlock26 B113 tags113_6 = (0) := by decide +kernel


theorem score113_27 : Erdos23Certificate89H8.compressedBlock27 B113 = (2693818820262810240000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked113 : score (Erdos23Enumeration.matrix 8 0x300313) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B113 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B113 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B113 x y = Erdos23Certificate89H8Core.B113 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B113 symmetric Erdos23Certificate89H8Core.tags113_2  Erdos23Certificate89H8Core.tags113_3  Erdos23Certificate89H8Core.tags113_4  Erdos23Certificate89H8Core.tags113_6
    Erdos23Certificate89H8Core.tagsOK113_2 Erdos23Certificate89H8Core.labelsOK113_2 Erdos23Certificate89H8Core.tagsOK113_3 Erdos23Certificate89H8Core.labelsOK113_3 Erdos23Certificate89H8Core.tagsOK113_4 Erdos23Certificate89H8Core.labelsOK113_4 Erdos23Certificate89H8Core.tagsOK113_6 Erdos23Certificate89H8Core.labelsOK113_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score113_0, Erdos23Certificate89H8Core.score113_1, Erdos23Certificate89H8Core.score113_2, Erdos23Certificate89H8Core.score113_3, Erdos23Certificate89H8Core.score113_4, Erdos23Certificate89H8Core.score113_5, Erdos23Certificate89H8Core.score113_6, Erdos23Certificate89H8Core.score113_7, Erdos23Certificate89H8Core.score113_8, Erdos23Certificate89H8Core.score113_9, Erdos23Certificate89H8Core.score113_10, Erdos23Certificate89H8Core.score113_11, Erdos23Certificate89H8Core.score113_12, Erdos23Certificate89H8Core.score113_13, Erdos23Certificate89H8Core.score113_14, Erdos23Certificate89H8Core.score113_15, Erdos23Certificate89H8Core.score113_16, Erdos23Certificate89H8Core.score113_17, Erdos23Certificate89H8Core.score113_18, Erdos23Certificate89H8Core.score113_19, Erdos23Certificate89H8Core.score113_20, Erdos23Certificate89H8Core.score113_21, Erdos23Certificate89H8Core.score113_22, Erdos23Certificate89H8Core.score113_23, Erdos23Certificate89H8Core.score113_24, Erdos23Certificate89H8Core.score113_25, Erdos23Certificate89H8Core.score113_26, Erdos23Certificate89H8Core.score113_27]
  decide +kernel

end Erdos23Certificate89H8
