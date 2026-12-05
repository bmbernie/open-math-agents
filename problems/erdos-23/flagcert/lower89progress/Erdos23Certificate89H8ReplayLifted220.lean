import Erdos23Certificate89H7SmallLookup220
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B220 : Matrix 8 := fromRows 8 #[54, 73, 9, 134, 1, 1, 2, 8]

def tags220_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK220_2 : checkFootprintTags B220 2 tags220_2 = true := by decide +kernel
theorem labelsOK220_2 : checkTagLabels models2 tags220_2 = true := by decide +kernel

def tags220_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [0, 4, 3]), (1, [0, 5, 3]), (0, [0, 3, 6]), (1, [3, 7, 0]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [1, 6, 2]), (0, [1, 2, 7]), (1, [1, 3, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (3, [3, 1, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (3, [3, 2, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (1, [3, 7, 4]), (0, [3, 5, 6]), (1, [3, 7, 5]), (1, [3, 7, 6]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK220_3 : checkFootprintTags B220 3 tags220_3 = true := by decide +kernel
theorem labelsOK220_3 : checkTagLabels models3 tags220_3 = true := by decide +kernel

def tags220_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (11, [0, 1, 2, 4]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (3, [0, 1, 2, 7]), (13, [0, 1, 3, 4]), (13, [0, 1, 3, 5]), (11, [1, 0, 3, 6]), (13, [1, 3, 7, 0]), (11, [0, 1, 4, 5]), (13, [0, 1, 6, 4]), (3, [0, 1, 4, 7]), (13, [0, 1, 6, 5]), (3, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (13, [0, 2, 3, 4]), (13, [0, 2, 3, 5]), (3, [2, 0, 3, 6]), (13, [2, 3, 7, 0]), (11, [0, 2, 4, 5]), (3, [0, 2, 4, 6]), (3, [0, 2, 4, 7]), (3, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (3, [0, 4, 5, 3]), (1, [0, 4, 3, 6]), (12, [0, 3, 7, 4]), (1, [0, 5, 3, 6]), (12, [0, 3, 7, 5]), (1, [3, 7, 0, 6]), (3, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (3, [3, 1, 2, 4]), (3, [3, 1, 2, 5]), (13, [1, 3, 2, 6]), (11, [3, 1, 2, 7]), (0, [1, 2, 4, 5]), (1, [1, 6, 2, 4]), (0, [1, 2, 4, 7]), (1, [1, 6, 2, 5]), (0, [1, 2, 5, 7]), (1, [1, 6, 2, 7]), (1, [1, 3, 4, 5]), (3, [1, 3, 6, 4]), (3, [3, 1, 7, 4]), (3, [1, 3, 6, 5]), (3, [3, 1, 7, 5]), (13, [1, 3, 7, 6]), (1, [1, 6, 4, 5]), (0, [1, 4, 5, 7]), (1, [1, 6, 4, 7]), (1, [1, 6, 5, 7]), (1, [2, 3, 4, 5]), (1, [2, 3, 4, 6]), (3, [3, 2, 7, 4]), (1, [2, 3, 5, 6]), (3, [3, 2, 7, 5]), (3, [3, 2, 7, 6]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (1, [3, 7, 4, 5]), (1, [3, 7, 4, 6]), (1, [3, 7, 5, 6]), (0, [4, 5, 6, 7])]
theorem tagsOK220_4 : checkFootprintTags B220 4 tags220_4 = true := by decide +kernel
theorem labelsOK220_4 : checkTagLabels models4 tags220_4 = true := by decide +kernel

def tags220_6 : List (RootTag 8) := [(1118, [0, 3, 1, 2, 4, 5]), (1197, [0, 1, 3, 2, 6, 4]), (1182, [0, 3, 1, 2, 7, 4]), (1197, [0, 1, 3, 2, 6, 5]), (1182, [0, 3, 1, 2, 7, 5]), (1197, [1, 3, 2, 0, 7, 6]), (1101, [0, 1, 6, 2, 4, 5]), (75, [0, 1, 2, 4, 5, 7]), (77, [0, 1, 6, 2, 4, 7]), (77, [0, 1, 6, 2, 5, 7]), (1109, [0, 1, 3, 6, 4, 5]), (1110, [0, 3, 1, 7, 4, 5]), (1187, [1, 0, 3, 7, 4, 6]), (1187, [1, 0, 3, 7, 5, 6]), (77, [0, 1, 6, 4, 5, 7]), (77, [0, 2, 3, 4, 5, 6]), (1110, [0, 3, 2, 7, 4, 5]), (86, [0, 3, 2, 7, 4, 6]), (86, [0, 3, 2, 7, 5, 6]), (11, [0, 2, 4, 5, 6, 7]), (76, [0, 3, 7, 4, 5, 6]), (13, [1, 3, 2, 6, 4, 5]), (11, [3, 1, 2, 7, 4, 5]), (77, [3, 1, 6, 2, 7, 4]), (77, [3, 1, 6, 2, 7, 5]), (1, [1, 6, 2, 4, 5, 7]), (13, [1, 3, 7, 6, 4, 5]), (3, [3, 2, 7, 4, 5, 6])]
theorem tagsOK220_6 : checkFootprintTags B220 6 tags220_6 = true := by decide +kernel
theorem labelsOK220_6 : checkTagLabels models6 tags220_6 = true := by decide +kernel


theorem score220_0 : Erdos23Certificate89H8.block0 B220 = (3947430764153479680000000000000) := by decide +kernel


theorem score220_1 : fastTagged1 B220 tags220_4 + 0 = (-19593465291708984517743095040) := by decide +kernel


theorem score220_2 : Erdos23Certificate89H8.independentPairScore B220 + (tg3 B220 tags220_6 + 0) = (0) := by decide +kernel


theorem score220_3 : fastTagged4 B220 tags220_4 + 0 = (-3506012683749476960150898280320) := by decide +kernel


theorem score220_4 : taggedBlock4 B220 tags220_6 = (0) := by decide +kernel


theorem score220_5 : Erdos23Certificate89H8.block5 B220 = (532491106471188480000000000000) := by decide +kernel


theorem score220_6 : taggedBlock6 B220 tags220_6 = (49973398161454817280000000000000) := by decide +kernel


theorem score220_7 : taggedBlock7 B220 tags220_6 = (0) := by decide +kernel


theorem score220_8 : fastTagged15 B220 tags220_4 + 0 = (-635221291199074560706686428160) := by decide +kernel


theorem score220_9 : taggedBlock9 B220 tags220_6 = (-33106836277755313920000000000000) := by decide +kernel


theorem score220_10 : fastTagged21 B220 tags220_4 + 0 = (-2777740312234594541931588602880) := by decide +kernel


theorem score220_11 : taggedBlock11 B220 tags220_6 = (-24114210759283296960000000000000) := by decide +kernel


theorem score220_12 : taggedBlock12 B220 tags220_6 = (0) := by decide +kernel


theorem score220_13 : memoGram29 B220 tags220_3 + 0 = (1927324737829682417211567120000) := by
  have symm : Symmetric B220 := by
    change ∀ a b : Fin 8, B220 a b = B220 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B220 tags220_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B220 symm tags220_3 tagsOK220_3 labelsOK220_3,
    ← Erdos23Certificate89H8.coreBlock13 B220 symm]
  have same : B220 = Erdos23Enumeration.matrix 8 0x1010473 := packedMatrix_eq 8 0x1010473
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_220


theorem score220_14 : fusedGram30 B220 tags220_4 + 0 = (-6760691278289810478110707234560) := by decide +kernel


theorem score220_15 : fastTagged31 B220 tags220_4 + 0 = (-5688804226651672179633700391040) := by decide +kernel


theorem score220_16 : taggedBlock16 B220 tags220_6 = (-5244526742587513920000000000000) := by decide +kernel


theorem score220_17 : memoGram37 B220 tags220_3 + 0 = (2760381519785048727940318531200) := by
  have symm : Symmetric B220 := by
    change ∀ a b : Fin 8, B220 a b = B220 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B220 tags220_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B220 symm tags220_3 tagsOK220_3 labelsOK220_3,
    ← Erdos23Certificate89H8.coreBlock17 B220 symm]
  have same : B220 = Erdos23Enumeration.matrix 8 0x1010473 := packedMatrix_eq 8 0x1010473
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_220


theorem score220_18 : taggedBlock18 B220 tags220_6 = (1483955043408794880000000000000) := by decide +kernel


theorem score220_19 : fastTagged43 B220 tags220_4 + 0 = (-4438778135871210130540139639040) := by decide +kernel


theorem score220_20 : taggedBlock20 B220 tags220_6 = (22323040278124259520000000000000) := by decide +kernel


theorem score220_21 : memoGram48 B220 tags220_3 + 0 = (-1419466584843160293524640124800) := by
  have symm : Symmetric B220 := by
    change ∀ a b : Fin 8, B220 a b = B220 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B220 tags220_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B220 symm tags220_3 tagsOK220_3 labelsOK220_3,
    ← Erdos23Certificate89H8.coreBlock21 B220 symm]
  have same : B220 = Erdos23Enumeration.matrix 8 0x1010473 := packedMatrix_eq 8 0x1010473
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_220


theorem score220_22 : quadFast49 B220 tags220_2 + 0 = (-519052533620571077430752064000) := by
  have symm : Symmetric B220 := by
    change ∀ a b : Fin 8, B220 a b = B220 b a
    decide +kernel
  rw [quadFast_eq49 B220 symm tags220_2 tagsOK220_2]
  change taggedBlock22 B220 tags220_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B220 symm tags220_2 tagsOK220_2 labelsOK220_2,
    ← Erdos23Certificate89H8.coreBlock22 B220 symm]
  have same : B220 = Erdos23Enumeration.matrix 8 0x1010473 := packedMatrix_eq 8 0x1010473
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_220


theorem score220_23 : taggedBlock23 B220 tags220_6 = (-1129958806291539840000000000000) := by decide +kernel


theorem score220_24 : memoGram51 B220 tags220_2 + 0 = (2644894172362048918830620640000) := by
  have symm : Symmetric B220 := by
    change ∀ a b : Fin 8, B220 a b = B220 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B220 tags220_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B220 symm tags220_2 tagsOK220_2 labelsOK220_2,
    ← Erdos23Certificate89H8.coreBlock24 B220 symm]
  have same : B220 = Erdos23Enumeration.matrix 8 0x1010473 := packedMatrix_eq 8 0x1010473
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_220


theorem score220_25 : Erdos23Certificate89H8.block25 B220 = (8581680359264605824000000000000) := by decide +kernel


theorem score220_26 : taggedBlock26 B220 tags220_6 = (0) := by decide +kernel


theorem score220_27 : Erdos23Certificate89H8.compressedBlock27 B220 = (-4925542734858493440000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked220 : score (Erdos23Enumeration.matrix 8 0x1010473) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B220 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B220 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B220 x y = Erdos23Certificate89H8Core.B220 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B220 symmetric Erdos23Certificate89H8Core.tags220_2  Erdos23Certificate89H8Core.tags220_3  Erdos23Certificate89H8Core.tags220_4  Erdos23Certificate89H8Core.tags220_6
    Erdos23Certificate89H8Core.tagsOK220_2 Erdos23Certificate89H8Core.labelsOK220_2 Erdos23Certificate89H8Core.tagsOK220_3 Erdos23Certificate89H8Core.labelsOK220_3 Erdos23Certificate89H8Core.tagsOK220_4 Erdos23Certificate89H8Core.labelsOK220_4 Erdos23Certificate89H8Core.tagsOK220_6 Erdos23Certificate89H8Core.labelsOK220_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score220_0, Erdos23Certificate89H8Core.score220_1, Erdos23Certificate89H8Core.score220_2, Erdos23Certificate89H8Core.score220_3, Erdos23Certificate89H8Core.score220_4, Erdos23Certificate89H8Core.score220_5, Erdos23Certificate89H8Core.score220_6, Erdos23Certificate89H8Core.score220_7, Erdos23Certificate89H8Core.score220_8, Erdos23Certificate89H8Core.score220_9, Erdos23Certificate89H8Core.score220_10, Erdos23Certificate89H8Core.score220_11, Erdos23Certificate89H8Core.score220_12, Erdos23Certificate89H8Core.score220_13, Erdos23Certificate89H8Core.score220_14, Erdos23Certificate89H8Core.score220_15, Erdos23Certificate89H8Core.score220_16, Erdos23Certificate89H8Core.score220_17, Erdos23Certificate89H8Core.score220_18, Erdos23Certificate89H8Core.score220_19, Erdos23Certificate89H8Core.score220_20, Erdos23Certificate89H8Core.score220_21, Erdos23Certificate89H8Core.score220_22, Erdos23Certificate89H8Core.score220_23, Erdos23Certificate89H8Core.score220_24, Erdos23Certificate89H8Core.score220_25, Erdos23Certificate89H8Core.score220_26, Erdos23Certificate89H8Core.score220_27]
  decide +kernel

end Erdos23Certificate89H8
