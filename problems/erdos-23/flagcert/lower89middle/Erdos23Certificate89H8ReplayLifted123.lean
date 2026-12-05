import Erdos23Certificate89H7SmallLookup123
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B123 : Matrix 8 := fromRows 8 #[38, 73, 145, 18, 12, 1, 2, 4]

def tags123_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK123_2 : checkFootprintTags B123 2 tags123_2 = true := by decide +kernel
theorem labelsOK123_2 : checkTagLabels models2 tags123_2 = true := by decide +kernel

def tags123_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (3, [2, 0, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [1, 6, 2]), (1, [2, 7, 1]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (1, [2, 7, 3]), (1, [2, 4, 5]), (1, [2, 4, 6]), (3, [2, 4, 7]), (0, [2, 5, 6]), (1, [2, 7, 5]), (1, [2, 7, 6]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK123_3 : checkFootprintTags B123 3 tags123_3 = true := by decide +kernel
theorem labelsOK123_3 : checkTagLabels models3 tags123_3 = true := by decide +kernel

def tags123_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (13, [0, 2, 7, 1]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (3, [1, 0, 6, 4]), (1, [0, 1, 4, 7]), (13, [0, 1, 6, 5]), (3, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (1, [0, 2, 3, 6]), (3, [2, 0, 7, 3]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (11, [2, 0, 4, 7]), (3, [0, 2, 5, 6]), (13, [0, 2, 7, 5]), (3, [2, 0, 7, 6]), (12, [0, 3, 4, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (1, [0, 5, 3, 6]), (1, [0, 5, 3, 7]), (0, [0, 3, 6, 7]), (1, [0, 5, 4, 6]), (1, [0, 5, 4, 7]), (0, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (3, [1, 3, 6, 2]), (12, [1, 2, 7, 3]), (1, [2, 4, 1, 5]), (12, [1, 2, 4, 6]), (3, [2, 4, 7, 1]), (1, [1, 6, 2, 5]), (1, [2, 7, 1, 5]), (12, [1, 2, 7, 6]), (3, [3, 1, 4, 5]), (13, [1, 3, 4, 6]), (3, [3, 1, 4, 7]), (3, [1, 3, 6, 5]), (1, [1, 3, 5, 7]), (3, [1, 3, 6, 7]), (1, [1, 6, 4, 5]), (0, [1, 4, 5, 7]), (1, [1, 6, 4, 7]), (1, [1, 6, 5, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (13, [2, 4, 3, 7]), (0, [2, 3, 5, 6]), (1, [2, 7, 3, 5]), (1, [2, 7, 3, 6]), (1, [2, 4, 5, 6]), (3, [2, 4, 7, 5]), (3, [2, 4, 7, 6]), (1, [2, 7, 5, 6]), (1, [3, 4, 5, 6]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK123_4 : checkFootprintTags B123 4 tags123_4 = true := by decide +kernel
theorem labelsOK123_4 : checkTagLabels models4 tags123_4 = true := by decide +kernel

def tags123_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [1, 2, 4, 3, 0, 6]), (1260, [2, 1, 3, 4, 0, 7]), (1109, [0, 1, 3, 6, 2, 5]), (1187, [0, 1, 2, 7, 3, 5]), (1110, [1, 2, 0, 7, 3, 6]), (1187, [0, 1, 2, 4, 6, 5]), (1109, [0, 2, 4, 7, 1, 5]), (1110, [2, 1, 0, 6, 4, 7]), (1187, [0, 1, 2, 7, 6, 5]), (1187, [1, 0, 3, 4, 5, 6]), (86, [0, 3, 1, 4, 5, 7]), (77, [1, 3, 4, 0, 6, 7]), (77, [1, 0, 5, 3, 6, 7]), (13, [0, 1, 6, 5, 4, 7]), (86, [0, 4, 2, 3, 5, 6]), (1187, [2, 0, 4, 3, 5, 7]), (77, [2, 4, 3, 0, 7, 6]), (13, [0, 2, 7, 5, 3, 6]), (77, [2, 0, 5, 4, 7, 6]), (12, [0, 3, 4, 5, 6, 7]), (86, [1, 4, 3, 2, 6, 5]), (86, [2, 3, 4, 1, 7, 5]), (1196, [1, 2, 4, 3, 7, 6]), (76, [1, 2, 7, 3, 6, 5]), (76, [2, 1, 6, 4, 7, 5]), (13, [1, 3, 4, 6, 5, 7]), (13, [2, 4, 3, 7, 5, 6])]
theorem tagsOK123_6 : checkFootprintTags B123 6 tags123_6 = true := by decide +kernel
theorem labelsOK123_6 : checkTagLabels models6 tags123_6 = true := by decide +kernel


theorem score123_0 : Erdos23Certificate89H8.block0 B123 = (3947430764153479680000000000000) := by decide +kernel


theorem score123_1 : fastTagged1 B123 tags123_4 + 0 = (5552319487092128660443063622400) := by decide +kernel


theorem score123_2 : Erdos23Certificate89H8.independentPairScore B123 + (tg3 B123 tags123_6 + 0) = (0) := by decide +kernel


theorem score123_3 : fastTagged4 B123 tags123_4 + 0 = (1662238717080495304859015476800) := by decide +kernel


theorem score123_4 : taggedBlock4 B123 tags123_6 = (0) := by decide +kernel


theorem score123_5 : Erdos23Certificate89H8.block5 B123 = (-275754322994008320000000000000) := by decide +kernel


theorem score123_6 : taggedBlock6 B123 tags123_6 = (-10101859728823908489140750592000) := by decide +kernel


theorem score123_7 : taggedBlock7 B123 tags123_6 = (0) := by decide +kernel


theorem score123_8 : fastTagged15 B123 tags123_4 + 0 = (0) := by decide +kernel


theorem score123_9 : taggedBlock9 B123 tags123_6 = (-29833911857298225600000000000000) := by decide +kernel


theorem score123_10 : fastTagged21 B123 tags123_4 + 0 = (-408905701117124380032256968960) := by decide +kernel


theorem score123_11 : taggedBlock11 B123 tags123_6 = (0) := by decide +kernel


theorem score123_12 : taggedBlock12 B123 tags123_6 = (6006086444690083377357998112000) := by decide +kernel


theorem score123_13 : memoGram29 B123 tags123_3 + 0 = (317438151324509737224108806400) := by
  have symm : Symmetric B123 := by
    change ∀ a b : Fin 8, B123 a b = B123 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B123 tags123_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B123 symm tags123_3 tagsOK123_3 labelsOK123_3,
    ← Erdos23Certificate89H8.coreBlock13 B123 symm]
  have same : B123 = Erdos23Enumeration.matrix 8 0x810713 := packedMatrix_eq 8 0x810713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_123


theorem score123_14 : fusedGram30 B123 tags123_4 + 0 = (-2002867479168987943164610298880) := by decide +kernel


theorem score123_15 : fastTagged31 B123 tags123_4 + 0 = (2120639180968721306120354561280) := by decide +kernel


theorem score123_16 : taggedBlock16 B123 tags123_6 = (-8254433895838099200000000000000) := by decide +kernel


theorem score123_17 : memoGram37 B123 tags123_3 + 0 = (8249342663689140991062658003200) := by
  have symm : Symmetric B123 := by
    change ∀ a b : Fin 8, B123 a b = B123 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B123 tags123_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B123 symm tags123_3 tagsOK123_3 labelsOK123_3,
    ← Erdos23Certificate89H8.coreBlock17 B123 symm]
  have same : B123 = Erdos23Enumeration.matrix 8 0x810713 := packedMatrix_eq 8 0x810713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_123


theorem score123_18 : taggedBlock18 B123 tags123_6 = (-7749794093381524800000000000000) := by decide +kernel


theorem score123_19 : fastTagged43 B123 tags123_4 + 0 = (7942745995818113839116464340480) := by decide +kernel


theorem score123_20 : taggedBlock20 B123 tags123_6 = (8718191857944455040000000000000) := by decide +kernel


theorem score123_21 : memoGram48 B123 tags123_3 + 0 = (2563572910516758780047838460800) := by
  have symm : Symmetric B123 := by
    change ∀ a b : Fin 8, B123 a b = B123 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B123 tags123_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B123 symm tags123_3 tagsOK123_3 labelsOK123_3,
    ← Erdos23Certificate89H8.coreBlock21 B123 symm]
  have same : B123 = Erdos23Enumeration.matrix 8 0x810713 := packedMatrix_eq 8 0x810713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_123


theorem score123_22 : quadFast49 B123 tags123_2 + 0 = (936263677389603839858314656000) := by
  have symm : Symmetric B123 := by
    change ∀ a b : Fin 8, B123 a b = B123 b a
    decide +kernel
  rw [quadFast_eq49 B123 symm tags123_2 tagsOK123_2]
  change taggedBlock22 B123 tags123_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B123 symm tags123_2 tagsOK123_2 labelsOK123_2,
    ← Erdos23Certificate89H8.coreBlock22 B123 symm]
  have same : B123 = Erdos23Enumeration.matrix 8 0x810713 := packedMatrix_eq 8 0x810713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_123


theorem score123_23 : taggedBlock23 B123 tags123_6 = (0) := by decide +kernel


theorem score123_24 : memoGram51 B123 tags123_2 + 0 = (2589182718206936821026126854400) := by
  have symm : Symmetric B123 := by
    change ∀ a b : Fin 8, B123 a b = B123 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B123 tags123_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B123 symm tags123_2 tagsOK123_2 labelsOK123_2,
    ← Erdos23Certificate89H8.coreBlock24 B123 symm]
  have same : B123 = Erdos23Enumeration.matrix 8 0x810713 := packedMatrix_eq 8 0x810713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_123


theorem score123_25 : Erdos23Certificate89H8.block25 B123 = (1649501550980591616000000000000) := by decide +kernel


theorem score123_26 : taggedBlock26 B123 tags123_6 = (0) := by decide +kernel


theorem score123_27 : Erdos23Certificate89H8.compressedBlock27 B123 = (6260468355942514560000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked123 : score (Erdos23Enumeration.matrix 8 0x810713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B123 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B123 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B123 x y = Erdos23Certificate89H8Core.B123 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B123 symmetric Erdos23Certificate89H8Core.tags123_2  Erdos23Certificate89H8Core.tags123_3  Erdos23Certificate89H8Core.tags123_4  Erdos23Certificate89H8Core.tags123_6
    Erdos23Certificate89H8Core.tagsOK123_2 Erdos23Certificate89H8Core.labelsOK123_2 Erdos23Certificate89H8Core.tagsOK123_3 Erdos23Certificate89H8Core.labelsOK123_3 Erdos23Certificate89H8Core.tagsOK123_4 Erdos23Certificate89H8Core.labelsOK123_4 Erdos23Certificate89H8Core.tagsOK123_6 Erdos23Certificate89H8Core.labelsOK123_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score123_0, Erdos23Certificate89H8Core.score123_1, Erdos23Certificate89H8Core.score123_2, Erdos23Certificate89H8Core.score123_3, Erdos23Certificate89H8Core.score123_4, Erdos23Certificate89H8Core.score123_5, Erdos23Certificate89H8Core.score123_6, Erdos23Certificate89H8Core.score123_7, Erdos23Certificate89H8Core.score123_8, Erdos23Certificate89H8Core.score123_9, Erdos23Certificate89H8Core.score123_10, Erdos23Certificate89H8Core.score123_11, Erdos23Certificate89H8Core.score123_12, Erdos23Certificate89H8Core.score123_13, Erdos23Certificate89H8Core.score123_14, Erdos23Certificate89H8Core.score123_15, Erdos23Certificate89H8Core.score123_16, Erdos23Certificate89H8Core.score123_17, Erdos23Certificate89H8Core.score123_18, Erdos23Certificate89H8Core.score123_19, Erdos23Certificate89H8Core.score123_20, Erdos23Certificate89H8Core.score123_21, Erdos23Certificate89H8Core.score123_22, Erdos23Certificate89H8Core.score123_23, Erdos23Certificate89H8Core.score123_24, Erdos23Certificate89H8Core.score123_25, Erdos23Certificate89H8Core.score123_26, Erdos23Certificate89H8Core.score123_27]
  decide +kernel

end Erdos23Certificate89H8
