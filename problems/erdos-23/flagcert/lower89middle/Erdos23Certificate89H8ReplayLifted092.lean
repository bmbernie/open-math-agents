import Erdos23Certificate89H7SmallLookup092
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B92 : Matrix 8 := fromRows 8 #[6, 73, 81, 34, 36, 24, 6, 0]

def tags92_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK92_2 : checkFootprintTags B92 2 tags92_2 = true := by decide +kernel
theorem labelsOK92_2 : checkTagLabels models2 tags92_2 = true := by decide +kernel

def tags92_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (3, [6, 1, 2]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (1, [4, 5, 1]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (1, [2, 6, 3]), (0, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK92_3 : checkFootprintTags B92 3 tags92_3 = true := by decide +kernel
theorem labelsOK92_3 : checkTagLabels models3 tags92_3 = true := by decide +kernel

def tags92_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (3, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (12, [0, 4, 5, 1]), (3, [1, 0, 6, 4]), (1, [0, 1, 4, 7]), (3, [1, 0, 6, 5]), (1, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (3, [2, 0, 6, 3]), (1, [0, 2, 3, 7]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [2, 0, 6, 5]), (1, [0, 2, 5, 7]), (3, [2, 0, 6, 7]), (3, [5, 3, 4, 0]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (1, [3, 5, 0, 6]), (1, [3, 5, 0, 7]), (0, [0, 3, 6, 7]), (1, [4, 5, 0, 6]), (1, [4, 5, 0, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [1, 6, 2, 3]), (1, [1, 3, 2, 7]), (3, [4, 2, 5, 1]), (13, [2, 6, 1, 4]), (1, [2, 4, 1, 7]), (3, [6, 1, 2, 5]), (0, [1, 2, 5, 7]), (3, [6, 1, 2, 7]), (13, [3, 5, 4, 1]), (3, [1, 3, 6, 4]), (1, [1, 3, 4, 7]), (13, [1, 3, 5, 6]), (3, [3, 1, 5, 7]), (3, [1, 3, 6, 7]), (12, [1, 4, 5, 6]), (1, [4, 5, 1, 7]), (1, [1, 6, 4, 7]), (1, [1, 6, 5, 7]), (13, [4, 5, 3, 2]), (3, [2, 4, 6, 3]), (1, [2, 4, 3, 7]), (12, [2, 3, 5, 6]), (1, [3, 5, 2, 7]), (1, [2, 6, 3, 7]), (13, [2, 4, 5, 6]), (3, [4, 2, 5, 7]), (3, [2, 4, 6, 7]), (1, [2, 6, 5, 7]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (0, [3, 4, 6, 7]), (1, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK92_4 : checkFootprintTags B92 4 tags92_4 = true := by decide +kernel
theorem labelsOK92_4 : checkTagLabels models4 tags92_4 = true := by decide +kernel

def tags92_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1182, [1, 2, 0, 6, 4, 3]), (86, [1, 2, 0, 4, 3, 7]), (3298, [1, 2, 3, 5, 0, 6]), (86, [0, 3, 1, 5, 2, 7]), (94, [1, 2, 0, 6, 3, 7]), (3298, [2, 1, 4, 5, 0, 6]), (86, [0, 4, 2, 5, 1, 7]), (94, [2, 1, 0, 6, 4, 7]), (30, [0, 6, 1, 2, 5, 7]), (1110, [1, 5, 3, 4, 0, 6]), (86, [1, 5, 3, 4, 0, 7]), (11, [1, 0, 3, 6, 4, 7]), (77, [1, 3, 5, 0, 6, 7]), (76, [1, 4, 5, 0, 6, 7]), (1110, [2, 5, 4, 3, 0, 6]), (86, [2, 5, 4, 3, 0, 7]), (11, [2, 0, 4, 6, 3, 7]), (76, [2, 3, 5, 0, 6, 7]), (77, [2, 4, 5, 0, 6, 7]), (3, [5, 3, 4, 0, 6, 7]), (3440, [1, 2, 5, 4, 3, 6]), (86, [3, 4, 5, 2, 1, 7]), (86, [1, 2, 6, 4, 3, 7]), (86, [3, 6, 1, 2, 5, 7]), (86, [4, 6, 2, 1, 5, 7]), (86, [1, 5, 3, 4, 6, 7]), (86, [2, 5, 4, 3, 6, 7])]
theorem tagsOK92_6 : checkFootprintTags B92 6 tags92_6 = true := by decide +kernel
theorem labelsOK92_6 : checkTagLabels models6 tags92_6 = true := by decide +kernel


theorem score92_0 : Erdos23Certificate89H8.block0 B92 = (3947430764153479680000000000000) := by decide +kernel


theorem score92_1 : fastTagged1 B92 tags92_4 + 0 = (-10160922945520841918466566240640) := by decide +kernel


theorem score92_2 : Erdos23Certificate89H8.independentPairScore B92 + (tg3 B92 tags92_6 + 0) = (0) := by decide +kernel


theorem score92_3 : fastTagged4 B92 tags92_4 + 0 = (2980104852176521317162323418240) := by decide +kernel


theorem score92_4 : taggedBlock4 B92 tags92_6 = (0) := by decide +kernel


theorem score92_5 : Erdos23Certificate89H8.block5 B92 = (1350245305694799360000000000000) := by decide +kernel


theorem score92_6 : taggedBlock6 B92 tags92_6 = (-7113909789814988160000000000000) := by decide +kernel


theorem score92_7 : taggedBlock7 B92 tags92_6 = (-8698193416970757797032393920000) := by decide +kernel


theorem score92_8 : fastTagged15 B92 tags92_4 + 0 = (9207571043771004620800811422080) := by decide +kernel


theorem score92_9 : taggedBlock9 B92 tags92_6 = (4164841154185367040000000000000) := by decide +kernel


theorem score92_10 : fastTagged21 B92 tags92_4 + 0 = (3401288587057908635595561922560) := by decide +kernel


theorem score92_11 : taggedBlock11 B92 tags92_6 = (-6284946779340542753432154624000) := by decide +kernel


theorem score92_12 : taggedBlock12 B92 tags92_6 = (0) := by decide +kernel


theorem score92_13 : memoGram29 B92 tags92_3 + 0 = (3183728480331647965019334662400) := by
  have symm : Symmetric B92 := by
    change ∀ a b : Fin 8, B92 a b = B92 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B92 tags92_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B92 symm tags92_3 tagsOK92_3 labelsOK92_3,
    ← Erdos23Certificate89H8.coreBlock13 B92 symm]
  have same : B92 = Erdos23Enumeration.matrix 8 0x36113 := packedMatrix_eq 8 0x36113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_92


theorem score92_14 : fusedGram30 B92 tags92_4 + 0 = (-7308651452842413824781909358080) := by decide +kernel


theorem score92_15 : fastTagged31 B92 tags92_4 + 0 = (-2601575602397951148422110479360) := by decide +kernel


theorem score92_16 : taggedBlock16 B92 tags92_6 = (-10139782284882169920000000000000) := by decide +kernel


theorem score92_17 : memoGram37 B92 tags92_3 + 0 = (-1896189277361287645610862912000) := by
  have symm : Symmetric B92 := by
    change ∀ a b : Fin 8, B92 a b = B92 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B92 tags92_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B92 symm tags92_3 tagsOK92_3 labelsOK92_3,
    ← Erdos23Certificate89H8.coreBlock17 B92 symm]
  have same : B92 = Erdos23Enumeration.matrix 8 0x36113 := packedMatrix_eq 8 0x36113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_92


theorem score92_18 : taggedBlock18 B92 tags92_6 = (-7279139338394837760000000000000) := by decide +kernel


theorem score92_19 : fastTagged43 B92 tags92_4 + 0 = (-11208714197958735615451011674880) := by decide +kernel


theorem score92_20 : taggedBlock20 B92 tags92_6 = (42341906077012080000000000000000) := by decide +kernel


theorem score92_21 : memoGram48 B92 tags92_3 + 0 = (-4250527174845867998975855424000) := by
  have symm : Symmetric B92 := by
    change ∀ a b : Fin 8, B92 a b = B92 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B92 tags92_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B92 symm tags92_3 tagsOK92_3 labelsOK92_3,
    ← Erdos23Certificate89H8.coreBlock21 B92 symm]
  have same : B92 = Erdos23Enumeration.matrix 8 0x36113 := packedMatrix_eq 8 0x36113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_92


theorem score92_22 : quadFast49 B92 tags92_2 + 0 = (-1673641358772505766759697120000) := by
  have symm : Symmetric B92 := by
    change ∀ a b : Fin 8, B92 a b = B92 b a
    decide +kernel
  rw [quadFast_eq49 B92 symm tags92_2 tagsOK92_2]
  change taggedBlock22 B92 tags92_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B92 symm tags92_2 tagsOK92_2 labelsOK92_2,
    ← Erdos23Certificate89H8.coreBlock22 B92 symm]
  have same : B92 = Erdos23Enumeration.matrix 8 0x36113 := packedMatrix_eq 8 0x36113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_92


theorem score92_23 : taggedBlock23 B92 tags92_6 = (0) := by decide +kernel


theorem score92_24 : memoGram51 B92 tags92_2 + 0 = (-2281202912059304831279594035200) := by
  have symm : Symmetric B92 := by
    change ∀ a b : Fin 8, B92 a b = B92 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B92 tags92_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B92 symm tags92_2 tagsOK92_2 labelsOK92_2,
    ← Erdos23Certificate89H8.coreBlock24 B92 symm]
  have same : B92 = Erdos23Enumeration.matrix 8 0x36113 := packedMatrix_eq 8 0x36113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_92


theorem score92_25 : Erdos23Certificate89H8.block25 B92 = (7179328560523287168000000000000) := by decide +kernel


theorem score92_26 : taggedBlock26 B92 tags92_6 = (0) := by decide +kernel


theorem score92_27 : Erdos23Certificate89H8.compressedBlock27 B92 = (3017293080377748480000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked92 : score (Erdos23Enumeration.matrix 8 0x36113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B92 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B92 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B92 x y = Erdos23Certificate89H8Core.B92 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B92 symmetric Erdos23Certificate89H8Core.tags92_2  Erdos23Certificate89H8Core.tags92_3  Erdos23Certificate89H8Core.tags92_4  Erdos23Certificate89H8Core.tags92_6
    Erdos23Certificate89H8Core.tagsOK92_2 Erdos23Certificate89H8Core.labelsOK92_2 Erdos23Certificate89H8Core.tagsOK92_3 Erdos23Certificate89H8Core.labelsOK92_3 Erdos23Certificate89H8Core.tagsOK92_4 Erdos23Certificate89H8Core.labelsOK92_4 Erdos23Certificate89H8Core.tagsOK92_6 Erdos23Certificate89H8Core.labelsOK92_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score92_0, Erdos23Certificate89H8Core.score92_1, Erdos23Certificate89H8Core.score92_2, Erdos23Certificate89H8Core.score92_3, Erdos23Certificate89H8Core.score92_4, Erdos23Certificate89H8Core.score92_5, Erdos23Certificate89H8Core.score92_6, Erdos23Certificate89H8Core.score92_7, Erdos23Certificate89H8Core.score92_8, Erdos23Certificate89H8Core.score92_9, Erdos23Certificate89H8Core.score92_10, Erdos23Certificate89H8Core.score92_11, Erdos23Certificate89H8Core.score92_12, Erdos23Certificate89H8Core.score92_13, Erdos23Certificate89H8Core.score92_14, Erdos23Certificate89H8Core.score92_15, Erdos23Certificate89H8Core.score92_16, Erdos23Certificate89H8Core.score92_17, Erdos23Certificate89H8Core.score92_18, Erdos23Certificate89H8Core.score92_19, Erdos23Certificate89H8Core.score92_20, Erdos23Certificate89H8Core.score92_21, Erdos23Certificate89H8Core.score92_22, Erdos23Certificate89H8Core.score92_23, Erdos23Certificate89H8Core.score92_24, Erdos23Certificate89H8Core.score92_25, Erdos23Certificate89H8Core.score92_26, Erdos23Certificate89H8Core.score92_27]
  decide +kernel

end Erdos23Certificate89H8
