import Erdos23Certificate89H7SmallLookup193
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B193 : Matrix 8 := fromRows 8 #[70, 41, 49, 146, 12, 70, 33, 8]

def tags193_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK193_2 : checkFootprintTags B193 2 tags193_2 = true := by decide +kernel
theorem labelsOK193_2 : checkTagLabels models2 tags193_2 = true := by decide +kernel

def tags193_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [0, 6, 3]), (1, [3, 7, 0]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [6, 0, 5]), (0, [0, 5, 7]), (1, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [3, 1, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (3, [5, 1, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (1, [3, 7, 2]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (3, [5, 2, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (3, [3, 4, 7]), (1, [5, 6, 3]), (1, [3, 7, 5]), (1, [3, 7, 6]), (1, [5, 6, 4]), (0, [4, 5, 7]), (0, [4, 6, 7]), (1, [5, 6, 7])]
theorem tagsOK193_3 : checkFootprintTags B193 3 tags193_3 = true := by decide +kernel
theorem labelsOK193_3 : checkTagLabels models3 tags193_3 = true := by decide +kernel

def tags193_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [0, 1, 3, 6]), (13, [1, 3, 7, 0]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (1, [0, 1, 4, 7]), (30, [0, 5, 1, 6]), (3, [1, 0, 5, 7]), (3, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [0, 2, 6, 3]), (12, [0, 3, 7, 2]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (30, [0, 5, 2, 6]), (3, [2, 0, 5, 7]), (3, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (12, [0, 3, 4, 6]), (3, [3, 4, 7, 0]), (3, [6, 0, 5, 3]), (1, [3, 7, 0, 5]), (12, [0, 3, 7, 6]), (3, [6, 0, 5, 4]), (0, [0, 4, 5, 7]), (1, [0, 6, 4, 7]), (3, [6, 0, 5, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (1, [1, 3, 2, 6]), (3, [3, 1, 7, 2]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (11, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 4, 5]), (3, [3, 1, 4, 6]), (11, [3, 1, 4, 7]), (13, [1, 5, 6, 3]), (13, [1, 3, 7, 5]), (3, [3, 1, 7, 6]), (3, [5, 1, 6, 4]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (3, [5, 1, 6, 7]), (13, [2, 4, 3, 5]), (3, [4, 2, 3, 6]), (13, [3, 4, 2, 7]), (3, [5, 2, 6, 3]), (12, [2, 3, 7, 5]), (1, [3, 7, 2, 6]), (13, [2, 5, 6, 4]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (3, [5, 2, 6, 7]), (12, [3, 5, 6, 4]), (3, [3, 4, 7, 5]), (3, [3, 4, 7, 6]), (12, [3, 5, 6, 7]), (1, [5, 6, 4, 7])]
theorem tagsOK193_4 : checkFootprintTags B193 4 tags193_4 = true := by decide +kernel
theorem labelsOK193_4 : checkTagLabels models4 tags193_4 = true := by decide +kernel

def tags193_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (1260, [0, 3, 4, 2, 1, 6]), (1260, [3, 0, 2, 4, 1, 7]), (3302, [0, 5, 1, 3, 2, 6]), (3298, [1, 2, 3, 7, 0, 5]), (1110, [0, 3, 1, 7, 2, 6]), (3302, [0, 5, 2, 4, 1, 6]), (94, [2, 1, 0, 5, 4, 7]), (77, [0, 2, 4, 1, 6, 7]), (222, [0, 5, 1, 2, 6, 7]), (3298, [1, 6, 3, 4, 0, 5]), (1109, [1, 3, 4, 7, 0, 5]), (1110, [3, 0, 1, 6, 4, 7]), (3298, [1, 6, 3, 7, 0, 5]), (30, [0, 5, 1, 6, 4, 7]), (3298, [2, 6, 4, 3, 0, 5]), (1110, [2, 3, 4, 7, 0, 5]), (1196, [0, 3, 4, 2, 7, 6]), (3296, [0, 5, 3, 7, 2, 6]), (94, [2, 6, 0, 5, 4, 7]), (1108, [3, 6, 0, 5, 4, 7]), (1260, [5, 3, 4, 2, 1, 6]), (1260, [3, 2, 5, 1, 4, 7]), (77, [3, 4, 2, 1, 7, 6]), (1110, [5, 3, 1, 7, 2, 6]), (77, [5, 2, 4, 1, 6, 7]), (1110, [3, 5, 1, 6, 4, 7]), (1196, [3, 5, 2, 4, 6, 7])]
theorem tagsOK193_6 : checkFootprintTags B193 6 tags193_6 = true := by decide +kernel
theorem labelsOK193_6 : checkTagLabels models6 tags193_6 = true := by decide +kernel


theorem score193_0 : Erdos23Certificate89H8.block0 B193 = (-21796682915108344320000000000000) := by decide +kernel


theorem score193_1 : fastTagged1 B193 tags193_4 + 0 = (11898880171486939604103688293120) := by decide +kernel


theorem score193_2 : Erdos23Certificate89H8.independentPairScore B193 + (tg3 B193 tags193_6 + 0) = (0) := by decide +kernel


theorem score193_3 : fastTagged4 B193 tags193_4 + 0 = (930296037275528989546204268160) := by decide +kernel


theorem score193_4 : taggedBlock4 B193 tags193_6 = (17295554404984173671150404992000) := by decide +kernel


theorem score193_5 : Erdos23Certificate89H8.block5 B193 = (96457273475270400000000000000) := by decide +kernel


theorem score193_6 : taggedBlock6 B193 tags193_6 = (-5955307205597318558908638720000) := by decide +kernel


theorem score193_7 : taggedBlock7 B193 tags193_6 = (0) := by decide +kernel


theorem score193_8 : fastTagged15 B193 tags193_4 + 0 = (6343986671218796867713006323840) := by decide +kernel


theorem score193_9 : taggedBlock9 B193 tags193_6 = (-10467893537657075520000000000000) := by decide +kernel


theorem score193_10 : fastTagged21 B193 tags193_4 + 0 = (5845343104364798003344678195200) := by decide +kernel


theorem score193_11 : taggedBlock11 B193 tags193_6 = (-9278849609881596468817942464000) := by decide +kernel


theorem score193_12 : taggedBlock12 B193 tags193_6 = (-12121075915300037357273714112000) := by decide +kernel


theorem score193_13 : memoGram29 B193 tags193_3 + 0 = (11842437672219734404427757369600) := by
  have symm : Symmetric B193 := by
    change ∀ a b : Fin 8, B193 a b = B193 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B193 tags193_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B193 symm tags193_3 tagsOK193_3 labelsOK193_3,
    ← Erdos23Certificate89H8.coreBlock13 B193 symm]
  have same : B193 = Erdos23Enumeration.matrix 8 0x1109b13 := packedMatrix_eq 8 0x1109b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_193


theorem score193_14 : fusedGram30 B193 tags193_4 + 0 = (425065763046982199190325643520) := by decide +kernel


theorem score193_15 : fastTagged31 B193 tags193_4 + 0 = (3911821554190219315204324846080) := by decide +kernel


theorem score193_16 : taggedBlock16 B193 tags193_6 = (-803513055627097200000000000000) := by decide +kernel


theorem score193_17 : memoGram37 B193 tags193_3 + 0 = (5629746952231640833510870416000) := by
  have symm : Symmetric B193 := by
    change ∀ a b : Fin 8, B193 a b = B193 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B193 tags193_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B193 symm tags193_3 tagsOK193_3 labelsOK193_3,
    ← Erdos23Certificate89H8.coreBlock17 B193 symm]
  have same : B193 = Erdos23Enumeration.matrix 8 0x1109b13 := packedMatrix_eq 8 0x1109b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_193


theorem score193_18 : taggedBlock18 B193 tags193_6 = (19961549047844046720000000000000) := by decide +kernel


theorem score193_19 : fastTagged43 B193 tags193_4 + 0 = (-1606970308641480021378445447680) := by decide +kernel


theorem score193_20 : taggedBlock20 B193 tags193_6 = (-4147848630450423360000000000000) := by decide +kernel


theorem score193_21 : memoGram48 B193 tags193_3 + 0 = (-2378829472019493766233525734400) := by
  have symm : Symmetric B193 := by
    change ∀ a b : Fin 8, B193 a b = B193 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B193 tags193_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B193 symm tags193_3 tagsOK193_3 labelsOK193_3,
    ← Erdos23Certificate89H8.coreBlock21 B193 symm]
  have same : B193 = Erdos23Enumeration.matrix 8 0x1109b13 := packedMatrix_eq 8 0x1109b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_193


theorem score193_22 : quadFast49 B193 tags193_2 + 0 = (1797135905853135299941118784000) := by
  have symm : Symmetric B193 := by
    change ∀ a b : Fin 8, B193 a b = B193 b a
    decide +kernel
  rw [quadFast_eq49 B193 symm tags193_2 tagsOK193_2]
  change taggedBlock22 B193 tags193_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B193 symm tags193_2 tagsOK193_2 labelsOK193_2,
    ← Erdos23Certificate89H8.coreBlock22 B193 symm]
  have same : B193 = Erdos23Enumeration.matrix 8 0x1109b13 := packedMatrix_eq 8 0x1109b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_193


theorem score193_23 : taggedBlock23 B193 tags193_6 = (0) := by decide +kernel


theorem score193_24 : memoGram51 B193 tags193_2 + 0 = (2363027692894266064246919539200) := by
  have symm : Symmetric B193 := by
    change ∀ a b : Fin 8, B193 a b = B193 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B193 tags193_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B193 symm tags193_2 tagsOK193_2 labelsOK193_2,
    ← Erdos23Certificate89H8.coreBlock24 B193 symm]
  have same : B193 = Erdos23Enumeration.matrix 8 0x1109b13 := packedMatrix_eq 8 0x1109b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_193


theorem score193_25 : Erdos23Certificate89H8.block25 B193 = (-19136978273756585088000000000000) := by decide +kernel


theorem score193_26 : taggedBlock26 B193 tags193_6 = (0) := by decide +kernel


theorem score193_27 : Erdos23Certificate89H8.compressedBlock27 B193 = (-745323199952728320000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked193 : score (Erdos23Enumeration.matrix 8 0x1109b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B193 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B193 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B193 x y = Erdos23Certificate89H8Core.B193 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B193 symmetric Erdos23Certificate89H8Core.tags193_2  Erdos23Certificate89H8Core.tags193_3  Erdos23Certificate89H8Core.tags193_4  Erdos23Certificate89H8Core.tags193_6
    Erdos23Certificate89H8Core.tagsOK193_2 Erdos23Certificate89H8Core.labelsOK193_2 Erdos23Certificate89H8Core.tagsOK193_3 Erdos23Certificate89H8Core.labelsOK193_3 Erdos23Certificate89H8Core.tagsOK193_4 Erdos23Certificate89H8Core.labelsOK193_4 Erdos23Certificate89H8Core.tagsOK193_6 Erdos23Certificate89H8Core.labelsOK193_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score193_0, Erdos23Certificate89H8Core.score193_1, Erdos23Certificate89H8Core.score193_2, Erdos23Certificate89H8Core.score193_3, Erdos23Certificate89H8Core.score193_4, Erdos23Certificate89H8Core.score193_5, Erdos23Certificate89H8Core.score193_6, Erdos23Certificate89H8Core.score193_7, Erdos23Certificate89H8Core.score193_8, Erdos23Certificate89H8Core.score193_9, Erdos23Certificate89H8Core.score193_10, Erdos23Certificate89H8Core.score193_11, Erdos23Certificate89H8Core.score193_12, Erdos23Certificate89H8Core.score193_13, Erdos23Certificate89H8Core.score193_14, Erdos23Certificate89H8Core.score193_15, Erdos23Certificate89H8Core.score193_16, Erdos23Certificate89H8Core.score193_17, Erdos23Certificate89H8Core.score193_18, Erdos23Certificate89H8Core.score193_19, Erdos23Certificate89H8Core.score193_20, Erdos23Certificate89H8Core.score193_21, Erdos23Certificate89H8Core.score193_22, Erdos23Certificate89H8Core.score193_23, Erdos23Certificate89H8Core.score193_24, Erdos23Certificate89H8Core.score193_25, Erdos23Certificate89H8Core.score193_26, Erdos23Certificate89H8Core.score193_27]
  decide +kernel

end Erdos23Certificate89H8
