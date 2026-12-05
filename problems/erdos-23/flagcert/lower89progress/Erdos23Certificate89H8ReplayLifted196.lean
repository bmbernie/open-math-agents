import Erdos23Certificate89H7SmallLookup196
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B196 : Matrix 8 := fromRows 8 #[70, 169, 49, 18, 12, 70, 161, 66]

def tags196_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK196_2 : checkFootprintTags B196 2 tags196_2 = true := by decide +kernel
theorem labelsOK196_2 : checkTagLabels models2 tags196_2 = true := by decide +kernel

def tags196_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [0, 6, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [6, 0, 5]), (0, [0, 5, 7]), (3, [6, 0, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (1, [1, 7, 2]), (3, [3, 1, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (1, [1, 7, 4]), (3, [5, 1, 6]), (3, [1, 5, 7]), (3, [7, 1, 6]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (0, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (3, [5, 2, 6]), (1, [2, 5, 7]), (1, [6, 7, 2]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (1, [6, 7, 3]), (1, [5, 6, 4]), (0, [4, 5, 7]), (1, [6, 7, 4]), (3, [6, 5, 7])]
theorem tagsOK196_3 : checkFootprintTags B196 3 tags196_3 = true := by decide +kernel
theorem labelsOK196_3 : checkTagLabels models3 tags196_3 = true := by decide +kernel

def tags196_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (13, [0, 1, 7, 2]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [0, 1, 3, 6]), (11, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (3, [1, 0, 7, 4]), (30, [0, 5, 1, 6]), (11, [1, 0, 5, 7]), (30, [0, 7, 1, 6]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [0, 2, 6, 3]), (1, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (30, [0, 5, 2, 6]), (3, [2, 0, 5, 7]), (13, [0, 6, 7, 2]), (1, [3, 4, 0, 5]), (12, [0, 3, 4, 6]), (1, [3, 4, 0, 7]), (3, [6, 0, 5, 3]), (0, [0, 3, 5, 7]), (3, [6, 0, 7, 3]), (3, [6, 0, 5, 4]), (0, [0, 4, 5, 7]), (3, [6, 0, 7, 4]), (11, [6, 0, 5, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (1, [1, 3, 2, 6]), (3, [1, 3, 7, 2]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (12, [1, 2, 4, 7]), (11, [5, 1, 2, 6]), (13, [1, 5, 2, 7]), (3, [7, 1, 6, 2]), (13, [1, 3, 4, 5]), (3, [3, 1, 4, 6]), (13, [1, 3, 4, 7]), (13, [1, 5, 6, 3]), (11, [1, 3, 5, 7]), (13, [1, 7, 6, 3]), (3, [5, 1, 6, 4]), (3, [1, 5, 7, 4]), (3, [7, 1, 6, 4]), (30, [1, 6, 5, 7]), (13, [2, 4, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (3, [5, 2, 6, 3]), (1, [2, 5, 3, 7]), (1, [6, 7, 2, 3]), (13, [2, 5, 6, 4]), (3, [2, 4, 5, 7]), (12, [2, 6, 7, 4]), (13, [5, 6, 7, 2]), (12, [3, 5, 6, 4]), (1, [3, 4, 5, 7]), (12, [3, 6, 7, 4]), (3, [6, 5, 7, 3]), (3, [6, 5, 7, 4])]
theorem tagsOK196_4 : checkFootprintTags B196 4 tags196_4 = true := by decide +kernel
theorem labelsOK196_4 : checkTagLabels models4 tags196_4 = true := by decide +kernel

def tags196_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (1260, [0, 3, 4, 2, 1, 6]), (1260, [1, 2, 4, 3, 0, 7]), (3302, [0, 5, 1, 3, 2, 6]), (1118, [1, 2, 0, 5, 3, 7]), (1197, [0, 1, 7, 6, 3, 2]), (3302, [0, 5, 2, 4, 1, 6]), (1182, [1, 2, 0, 5, 4, 7]), (3298, [0, 7, 2, 4, 1, 6]), (3576, [0, 5, 7, 1, 6, 2]), (3298, [1, 6, 3, 4, 0, 5]), (1101, [1, 3, 4, 0, 5, 7]), (3298, [1, 6, 3, 4, 0, 7]), (1246, [1, 6, 0, 5, 7, 3]), (222, [1, 6, 0, 5, 7, 4]), (3298, [2, 6, 4, 3, 0, 5]), (77, [2, 4, 3, 0, 5, 7]), (1196, [4, 6, 0, 2, 7, 3]), (94, [6, 2, 0, 5, 7, 3]), (1182, [2, 6, 0, 5, 7, 4]), (1100, [6, 3, 4, 0, 5, 7]), (1260, [5, 3, 4, 2, 1, 6]), (1260, [1, 2, 4, 3, 5, 7]), (1196, [4, 7, 1, 3, 6, 2]), (1197, [1, 5, 6, 7, 2, 3]), (3298, [5, 7, 2, 4, 1, 6]), (3298, [1, 6, 3, 4, 5, 7]), (1196, [4, 6, 5, 2, 7, 3])]
theorem tagsOK196_6 : checkFootprintTags B196 6 tags196_6 = true := by decide +kernel
theorem labelsOK196_6 : checkTagLabels models6 tags196_6 = true := by decide +kernel


theorem score196_0 : Erdos23Certificate89H8.block0 B196 = (-34668739754739256320000000000000) := by decide +kernel


theorem score196_1 : fastTagged1 B196 tags196_4 + 0 = (-10082975666879456902663418352960) := by decide +kernel


theorem score196_2 : Erdos23Certificate89H8.independentPairScore B196 + (tg3 B196 tags196_6 + 0) = (0) := by decide +kernel


theorem score196_3 : fastTagged4 B196 tags196_4 + 0 = (-326266602763483286399861963520) := by decide +kernel


theorem score196_4 : taggedBlock4 B196 tags196_6 = (22517798352606718136915851296000) := by decide +kernel


theorem score196_5 : Erdos23Certificate89H8.block5 B196 = (887054739314768640000000000000) := by decide +kernel


theorem score196_6 : taggedBlock6 B196 tags196_6 = (17278609191885095921246007936000) := by decide +kernel


theorem score196_7 : taggedBlock7 B196 tags196_6 = (0) := by decide +kernel


theorem score196_8 : fastTagged15 B196 tags196_4 + 0 = (11849959649839316652196071540480) := by decide +kernel


theorem score196_9 : taggedBlock9 B196 tags196_6 = (-10322708710512401280000000000000) := by decide +kernel


theorem score196_10 : fastTagged21 B196 tags196_4 + 0 = (39549300932974008431425927680) := by decide +kernel


theorem score196_11 : taggedBlock11 B196 tags196_6 = (16849245637556248405360975488000) := by decide +kernel


theorem score196_12 : taggedBlock12 B196 tags196_6 = (-18708669874599201084847444416000) := by decide +kernel


theorem score196_13 : memoGram29 B196 tags196_3 + 0 = (-1185617919400159682413215993600) := by
  have symm : Symmetric B196 := by
    change ∀ a b : Fin 8, B196 a b = B196 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B196 tags196_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B196 symm tags196_3 tagsOK196_3 labelsOK196_3,
    ← Erdos23Certificate89H8.coreBlock13 B196 symm]
  have same : B196 = Erdos23Enumeration.matrix 8 0x8509b13 := packedMatrix_eq 8 0x8509b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_196


theorem score196_14 : fusedGram30 B196 tags196_4 + 0 = (1186668342359400286630902873600) := by decide +kernel


theorem score196_15 : fastTagged31 B196 tags196_4 + 0 = (-4377610449081932167229527603200) := by decide +kernel


theorem score196_16 : taggedBlock16 B196 tags196_6 = (-1627650170909158185852733440000) := by decide +kernel


theorem score196_17 : memoGram37 B196 tags196_3 + 0 = (20024590995080598968320145328000) := by
  have symm : Symmetric B196 := by
    change ∀ a b : Fin 8, B196 a b = B196 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B196 tags196_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B196 symm tags196_3 tagsOK196_3 labelsOK196_3,
    ← Erdos23Certificate89H8.coreBlock17 B196 symm]
  have same : B196 = Erdos23Enumeration.matrix 8 0x8509b13 := packedMatrix_eq 8 0x8509b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_196


theorem score196_18 : taggedBlock18 B196 tags196_6 = (33631579497756683520000000000000) := by decide +kernel


theorem score196_19 : fastTagged43 B196 tags196_4 + 0 = (-1424922031637657601980694174720) := by decide +kernel


theorem score196_20 : taggedBlock20 B196 tags196_6 = (-5937991929691113600000000000000) := by decide +kernel


theorem score196_21 : memoGram48 B196 tags196_3 + 0 = (-1864906449513406713612138864000) := by
  have symm : Symmetric B196 := by
    change ∀ a b : Fin 8, B196 a b = B196 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B196 tags196_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B196 symm tags196_3 tagsOK196_3 labelsOK196_3,
    ← Erdos23Certificate89H8.coreBlock21 B196 symm]
  have same : B196 = Erdos23Enumeration.matrix 8 0x8509b13 := packedMatrix_eq 8 0x8509b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_196


theorem score196_22 : quadFast49 B196 tags196_2 + 0 = (-1385020594819608360985236096000) := by
  have symm : Symmetric B196 := by
    change ∀ a b : Fin 8, B196 a b = B196 b a
    decide +kernel
  rw [quadFast_eq49 B196 symm tags196_2 tagsOK196_2]
  change taggedBlock22 B196 tags196_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B196 symm tags196_2 tagsOK196_2 labelsOK196_2,
    ← Erdos23Certificate89H8.coreBlock22 B196 symm]
  have same : B196 = Erdos23Enumeration.matrix 8 0x8509b13 := packedMatrix_eq 8 0x8509b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_196


theorem score196_23 : taggedBlock23 B196 tags196_6 = (-783681107589293760000000000000) := by decide +kernel


theorem score196_24 : memoGram51 B196 tags196_2 + 0 = (337958959419146930171062694400) := by
  have symm : Symmetric B196 := by
    change ∀ a b : Fin 8, B196 a b = B196 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B196 tags196_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B196 symm tags196_2 tagsOK196_2 labelsOK196_2,
    ← Erdos23Certificate89H8.coreBlock24 B196 symm]
  have same : B196 = Erdos23Enumeration.matrix 8 0x8509b13 := packedMatrix_eq 8 0x8509b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_196


theorem score196_25 : Erdos23Certificate89H8.block25 B196 = (-20794728584675751552000000000000) := by decide +kernel


theorem score196_26 : taggedBlock26 B196 tags196_6 = (0) := by decide +kernel


theorem score196_27 : Erdos23Certificate89H8.compressedBlock27 B196 = (-11218127645447997120000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked196 : score (Erdos23Enumeration.matrix 8 0x8509b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B196 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B196 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B196 x y = Erdos23Certificate89H8Core.B196 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B196 symmetric Erdos23Certificate89H8Core.tags196_2  Erdos23Certificate89H8Core.tags196_3  Erdos23Certificate89H8Core.tags196_4  Erdos23Certificate89H8Core.tags196_6
    Erdos23Certificate89H8Core.tagsOK196_2 Erdos23Certificate89H8Core.labelsOK196_2 Erdos23Certificate89H8Core.tagsOK196_3 Erdos23Certificate89H8Core.labelsOK196_3 Erdos23Certificate89H8Core.tagsOK196_4 Erdos23Certificate89H8Core.labelsOK196_4 Erdos23Certificate89H8Core.tagsOK196_6 Erdos23Certificate89H8Core.labelsOK196_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score196_0, Erdos23Certificate89H8Core.score196_1, Erdos23Certificate89H8Core.score196_2, Erdos23Certificate89H8Core.score196_3, Erdos23Certificate89H8Core.score196_4, Erdos23Certificate89H8Core.score196_5, Erdos23Certificate89H8Core.score196_6, Erdos23Certificate89H8Core.score196_7, Erdos23Certificate89H8Core.score196_8, Erdos23Certificate89H8Core.score196_9, Erdos23Certificate89H8Core.score196_10, Erdos23Certificate89H8Core.score196_11, Erdos23Certificate89H8Core.score196_12, Erdos23Certificate89H8Core.score196_13, Erdos23Certificate89H8Core.score196_14, Erdos23Certificate89H8Core.score196_15, Erdos23Certificate89H8Core.score196_16, Erdos23Certificate89H8Core.score196_17, Erdos23Certificate89H8Core.score196_18, Erdos23Certificate89H8Core.score196_19, Erdos23Certificate89H8Core.score196_20, Erdos23Certificate89H8Core.score196_21, Erdos23Certificate89H8Core.score196_22, Erdos23Certificate89H8Core.score196_23, Erdos23Certificate89H8Core.score196_24, Erdos23Certificate89H8Core.score196_25, Erdos23Certificate89H8Core.score196_26, Erdos23Certificate89H8Core.score196_27]
  decide +kernel

end Erdos23Certificate89H8
