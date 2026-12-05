import Erdos23Certificate89H7SmallLookup110
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B110 : Matrix 8 := fromRows 8 #[134, 9, 81, 98, 36, 24, 140, 65]

def tags110_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (1, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK110_2 : checkFootprintTags B110 2 tags110_2 = true := by decide +kernel
theorem labelsOK110_2 : checkTagLabels models2 tags110_2 = true := by decide +kernel

def tags110_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (1, [3, 6, 0]), (1, [0, 7, 3]), (1, [4, 5, 0]), (0, [0, 4, 6]), (1, [0, 7, 4]), (0, [0, 5, 6]), (1, [0, 7, 5]), (3, [7, 0, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [2, 6, 1]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (1, [6, 7, 1]), (1, [2, 4, 3]), (1, [3, 5, 2]), (3, [6, 2, 3]), (0, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (3, [6, 2, 7]), (3, [5, 3, 4]), (1, [3, 6, 4]), (0, [3, 4, 7]), (3, [3, 5, 6]), (1, [3, 5, 7]), (3, [6, 3, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK110_3 : checkFootprintTags B110 3 tags110_3 = true := by decide +kernel
theorem labelsOK110_3 : checkTagLabels models3 tags110_3 = true := by decide +kernel

def tags110_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (13, [0, 2, 6, 1]), (11, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (13, [1, 3, 6, 0]), (13, [0, 1, 3, 7]), (12, [0, 4, 5, 1]), (1, [0, 1, 4, 6]), (3, [0, 1, 7, 4]), (1, [0, 1, 5, 6]), (3, [0, 1, 7, 5]), (13, [0, 7, 6, 1]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (13, [2, 6, 3, 0]), (3, [0, 2, 7, 3]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (3, [2, 0, 6, 5]), (3, [0, 2, 7, 5]), (30, [0, 6, 2, 7]), (3, [5, 3, 4, 0]), (1, [3, 6, 0, 4]), (1, [0, 7, 3, 4]), (3, [3, 5, 6, 0]), (12, [0, 3, 5, 7]), (13, [6, 7, 0, 3]), (1, [4, 5, 0, 6]), (12, [0, 4, 5, 7]), (3, [7, 0, 6, 4]), (3, [7, 0, 6, 5]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [3, 6, 2, 1]), (1, [1, 3, 2, 7]), (3, [4, 2, 5, 1]), (3, [2, 4, 6, 1]), (1, [2, 4, 1, 7]), (1, [2, 6, 1, 5]), (0, [1, 2, 5, 7]), (3, [6, 2, 7, 1]), (13, [3, 5, 4, 1]), (3, [3, 1, 6, 4]), (1, [1, 3, 4, 7]), (11, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (13, [3, 6, 7, 1]), (1, [4, 5, 1, 6]), (1, [4, 5, 1, 7]), (1, [6, 7, 1, 4]), (1, [6, 7, 1, 5]), (13, [4, 5, 3, 2]), (13, [2, 6, 3, 4]), (1, [2, 4, 3, 7]), (13, [3, 6, 2, 5]), (1, [3, 5, 2, 7]), (11, [6, 2, 3, 7]), (13, [2, 4, 5, 6]), (3, [4, 2, 5, 7]), (13, [2, 6, 7, 4]), (3, [6, 2, 7, 5]), (13, [3, 5, 4, 6]), (3, [5, 3, 4, 7]), (3, [6, 3, 7, 4]), (13, [3, 6, 7, 5]), (12, [4, 6, 7, 5])]
theorem tagsOK110_4 : checkFootprintTags B110 4 tags110_4 = true := by decide +kernel
theorem labelsOK110_4 : checkTagLabels models4 tags110_4 = true := by decide +kernel

def tags110_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1260, [2, 1, 3, 6, 0, 4]), (1187, [0, 1, 2, 4, 3, 7]), (1260, [3, 0, 2, 6, 1, 5]), (1110, [0, 3, 1, 5, 2, 7]), (3308, [0, 6, 3, 1, 2, 7]), (1187, [2, 0, 4, 5, 1, 6]), (1110, [0, 4, 2, 5, 1, 7]), (1197, [0, 2, 6, 7, 4, 1]), (94, [0, 6, 2, 7, 1, 5]), (1187, [3, 1, 5, 4, 0, 6]), (1196, [0, 5, 3, 1, 4, 7]), (236, [0, 3, 6, 7, 1, 4]), (1260, [3, 0, 7, 6, 1, 5]), (1185, [0, 7, 4, 5, 6, 1]), (1260, [2, 3, 5, 4, 6, 0]), (1196, [0, 5, 4, 2, 3, 7]), (1197, [2, 6, 7, 0, 3, 4]), (3298, [6, 0, 3, 5, 2, 7]), (3298, [2, 7, 4, 5, 0, 6]), (1196, [5, 7, 6, 3, 0, 4]), (1260, [3, 2, 4, 5, 6, 1]), (86, [3, 4, 5, 2, 1, 7]), (1187, [6, 2, 3, 1, 4, 7]), (1109, [3, 6, 2, 7, 1, 5]), (86, [4, 6, 2, 7, 5, 1]), (1187, [3, 5, 6, 7, 4, 1]), (1260, [6, 4, 5, 3, 2, 7])]
theorem tagsOK110_6 : checkFootprintTags B110 6 tags110_6 = true := by decide +kernel
theorem labelsOK110_6 : checkTagLabels models6 tags110_6 = true := by decide +kernel


theorem score110_0 : Erdos23Certificate89H8.block0 B110 = (-21796682915108344320000000000000) := by decide +kernel


theorem score110_1 : fastTagged1 B110 tags110_4 + 0 = (9353431011264261532709507861760) := by decide +kernel


theorem score110_2 : Erdos23Certificate89H8.independentPairScore B110 + (tg3 B110 tags110_6 + 0) = (0) := by decide +kernel


theorem score110_3 : fastTagged4 B110 tags110_4 + 0 = (-393636227397778087408779804480) := by decide +kernel


theorem score110_4 : taggedBlock4 B110 tags110_6 = (0) := by decide +kernel


theorem score110_5 : Erdos23Certificate89H8.block5 B110 = (-90333312704933760000000000000) := by decide +kernel


theorem score110_6 : taggedBlock6 B110 tags110_6 = (-5383974025016848800000000000000) := by decide +kernel


theorem score110_7 : taggedBlock7 B110 tags110_6 = (8725533210063256416276053376000) := by decide +kernel


theorem score110_8 : fastTagged15 B110 tags110_4 + 0 = (-4559378375096947302303219505920) := by decide +kernel


theorem score110_9 : taggedBlock9 B110 tags110_6 = (-3607624311536820960000000000000) := by decide +kernel


theorem score110_10 : fastTagged21 B110 tags110_4 + 0 = (-245937486155038486410978351360) := by decide +kernel


theorem score110_11 : taggedBlock11 B110 tags110_6 = (26318558463759006197761628928000) := by decide +kernel


theorem score110_12 : taggedBlock12 B110 tags110_6 = (-7742377444789993865082277824000) := by decide +kernel


theorem score110_13 : memoGram29 B110 tags110_3 + 0 = (2939876716986339203243938521600) := by
  have symm : Symmetric B110 := by
    change ∀ a b : Fin 8, B110 a b = B110 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B110 tags110_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B110 symm tags110_3 tagsOK110_3 labelsOK110_3,
    ← Erdos23Certificate89H8.coreBlock13 B110 symm]
  have same : B110 = Erdos23Enumeration.matrix 8 0x8266113 := packedMatrix_eq 8 0x8266113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_110


theorem score110_14 : fusedGram30 B110 tags110_4 + 0 = (5334892763037890129037945895680) := by decide +kernel


theorem score110_15 : fastTagged31 B110 tags110_4 + 0 = (1749143277452530944362662986240) := by decide +kernel


theorem score110_16 : taggedBlock16 B110 tags110_6 = (-930823987535924495893143264000) := by decide +kernel


theorem score110_17 : memoGram37 B110 tags110_3 + 0 = (4951487348890301604081866400000) := by
  have symm : Symmetric B110 := by
    change ∀ a b : Fin 8, B110 a b = B110 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B110 tags110_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B110 symm tags110_3 tagsOK110_3 labelsOK110_3,
    ← Erdos23Certificate89H8.coreBlock17 B110 symm]
  have same : B110 = Erdos23Enumeration.matrix 8 0x8266113 := packedMatrix_eq 8 0x8266113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_110


theorem score110_18 : taggedBlock18 B110 tags110_6 = (15272713049054963040000000000000) := by decide +kernel


theorem score110_19 : fastTagged43 B110 tags110_4 + 0 = (-552488267619206554712179783680) := by decide +kernel


theorem score110_20 : taggedBlock20 B110 tags110_6 = (-3673613412776926080000000000000) := by decide +kernel


theorem score110_21 : memoGram48 B110 tags110_3 + 0 = (-306510893370061817945638099200) := by
  have symm : Symmetric B110 := by
    change ∀ a b : Fin 8, B110 a b = B110 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B110 tags110_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B110 symm tags110_3 tagsOK110_3 labelsOK110_3,
    ← Erdos23Certificate89H8.coreBlock21 B110 symm]
  have same : B110 = Erdos23Enumeration.matrix 8 0x8266113 := packedMatrix_eq 8 0x8266113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_110


theorem score110_22 : quadFast49 B110 tags110_2 + 0 = (1954548919263558598470772128000) := by
  have symm : Symmetric B110 := by
    change ∀ a b : Fin 8, B110 a b = B110 b a
    decide +kernel
  rw [quadFast_eq49 B110 symm tags110_2 tagsOK110_2]
  change taggedBlock22 B110 tags110_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B110 symm tags110_2 tagsOK110_2 labelsOK110_2,
    ← Erdos23Certificate89H8.coreBlock22 B110 symm]
  have same : B110 = Erdos23Enumeration.matrix 8 0x8266113 := packedMatrix_eq 8 0x8266113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_110


theorem score110_23 : taggedBlock23 B110 tags110_6 = (0) := by decide +kernel


theorem score110_24 : memoGram51 B110 tags110_2 + 0 = (-423655484858991419909292633600) := by
  have symm : Symmetric B110 := by
    change ∀ a b : Fin 8, B110 a b = B110 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B110 tags110_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B110 symm tags110_2 tagsOK110_2 labelsOK110_2,
    ← Erdos23Certificate89H8.coreBlock24 B110 symm]
  have same : B110 = Erdos23Enumeration.matrix 8 0x8266113 := packedMatrix_eq 8 0x8266113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_110


theorem score110_25 : Erdos23Certificate89H8.block25 B110 = (-16532851022066865024000000000000) := by decide +kernel


theorem score110_26 : taggedBlock26 B110 tags110_6 = (0) := by decide +kernel


theorem score110_27 : Erdos23Certificate89H8.compressedBlock27 B110 = (-10482254519144063040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked110 : score (Erdos23Enumeration.matrix 8 0x8266113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B110 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B110 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B110 x y = Erdos23Certificate89H8Core.B110 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B110 symmetric Erdos23Certificate89H8Core.tags110_2  Erdos23Certificate89H8Core.tags110_3  Erdos23Certificate89H8Core.tags110_4  Erdos23Certificate89H8Core.tags110_6
    Erdos23Certificate89H8Core.tagsOK110_2 Erdos23Certificate89H8Core.labelsOK110_2 Erdos23Certificate89H8Core.tagsOK110_3 Erdos23Certificate89H8Core.labelsOK110_3 Erdos23Certificate89H8Core.tagsOK110_4 Erdos23Certificate89H8Core.labelsOK110_4 Erdos23Certificate89H8Core.tagsOK110_6 Erdos23Certificate89H8Core.labelsOK110_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score110_0, Erdos23Certificate89H8Core.score110_1, Erdos23Certificate89H8Core.score110_2, Erdos23Certificate89H8Core.score110_3, Erdos23Certificate89H8Core.score110_4, Erdos23Certificate89H8Core.score110_5, Erdos23Certificate89H8Core.score110_6, Erdos23Certificate89H8Core.score110_7, Erdos23Certificate89H8Core.score110_8, Erdos23Certificate89H8Core.score110_9, Erdos23Certificate89H8Core.score110_10, Erdos23Certificate89H8Core.score110_11, Erdos23Certificate89H8Core.score110_12, Erdos23Certificate89H8Core.score110_13, Erdos23Certificate89H8Core.score110_14, Erdos23Certificate89H8Core.score110_15, Erdos23Certificate89H8Core.score110_16, Erdos23Certificate89H8Core.score110_17, Erdos23Certificate89H8Core.score110_18, Erdos23Certificate89H8Core.score110_19, Erdos23Certificate89H8Core.score110_20, Erdos23Certificate89H8Core.score110_21, Erdos23Certificate89H8Core.score110_22, Erdos23Certificate89H8Core.score110_23, Erdos23Certificate89H8Core.score110_24, Erdos23Certificate89H8Core.score110_25, Erdos23Certificate89H8Core.score110_26, Erdos23Certificate89H8Core.score110_27]
  decide +kernel

end Erdos23Certificate89H8
