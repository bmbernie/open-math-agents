import Erdos23Certificate89H7SmallLookup132
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B132 : Matrix 8 := fromRows 8 #[38, 9, 17, 18, 12, 65, 160, 64]

def tags132_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK132_2 : checkFootprintTags B132 2 tags132_2 = true := by decide +kernel
theorem labelsOK132_2 : checkTagLabels models2 tags132_2 = true := by decide +kernel

def tags132_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (3, [5, 0, 6]), (1, [0, 5, 7]), (1, [6, 7, 0]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [5, 6, 1]), (0, [1, 5, 7]), (1, [6, 7, 1]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [5, 6, 2]), (0, [2, 5, 7]), (1, [6, 7, 2]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (1, [6, 7, 3]), (1, [5, 6, 4]), (0, [4, 5, 7]), (1, [6, 7, 4]), (3, [6, 5, 7])]
theorem tagsOK132_3 : checkFootprintTags B132 3 tags132_3 = true := by decide +kernel
theorem labelsOK132_3 : checkTagLabels models3 tags132_3 = true := by decide +kernel

def tags132_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (13, [0, 5, 6, 1]), (3, [0, 1, 5, 7]), (12, [0, 6, 7, 1]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 5, 6, 2]), (3, [0, 2, 5, 7]), (12, [0, 6, 7, 2]), (12, [0, 3, 4, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (3, [5, 0, 6, 3]), (1, [0, 5, 3, 7]), (1, [6, 7, 0, 3]), (3, [5, 0, 6, 4]), (1, [0, 5, 4, 7]), (1, [6, 7, 0, 4]), (13, [5, 6, 7, 0]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (1, [5, 6, 1, 2]), (0, [1, 2, 5, 7]), (1, [6, 7, 1, 2]), (3, [3, 1, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (12, [1, 5, 6, 3]), (1, [1, 3, 5, 7]), (12, [1, 6, 7, 3]), (1, [5, 6, 1, 4]), (0, [1, 4, 5, 7]), (1, [6, 7, 1, 4]), (3, [6, 5, 7, 1]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (1, [5, 6, 2, 3]), (0, [2, 3, 5, 7]), (1, [6, 7, 2, 3]), (12, [2, 5, 6, 4]), (1, [2, 4, 5, 7]), (12, [2, 6, 7, 4]), (3, [6, 5, 7, 2]), (12, [3, 5, 6, 4]), (1, [3, 4, 5, 7]), (12, [3, 6, 7, 4]), (3, [6, 5, 7, 3]), (3, [6, 5, 7, 4])]
theorem tagsOK132_4 : checkFootprintTags B132 4 tags132_4 = true := by decide +kernel
theorem labelsOK132_4 : checkTagLabels models4 tags132_4 = true := by decide +kernel

def tags132_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (236, [0, 3, 4, 2, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (1187, [0, 1, 5, 6, 3, 2]), (77, [0, 1, 3, 2, 5, 7]), (1185, [0, 1, 6, 7, 3, 2]), (1187, [0, 2, 5, 6, 4, 1]), (77, [0, 2, 4, 1, 5, 7]), (1185, [0, 2, 6, 7, 4, 1]), (1110, [0, 6, 5, 7, 1, 2]), (1196, [3, 5, 0, 1, 6, 4]), (86, [0, 3, 1, 4, 5, 7]), (1185, [1, 3, 6, 7, 4, 0]), (1196, [1, 6, 5, 0, 7, 3]), (86, [0, 6, 5, 7, 1, 4]), (1196, [4, 5, 0, 2, 6, 3]), (86, [0, 4, 2, 3, 5, 7]), (1185, [2, 4, 6, 7, 3, 0]), (86, [0, 6, 5, 7, 2, 3]), (1196, [2, 6, 5, 0, 7, 4]), (1185, [5, 6, 3, 4, 7, 0]), (1185, [3, 4, 5, 6, 2, 1]), (13, [3, 4, 2, 1, 5, 7]), (1185, [3, 4, 6, 7, 2, 1]), (76, [6, 1, 3, 5, 7, 2]), (76, [6, 2, 4, 5, 7, 1]), (1108, [3, 6, 5, 7, 1, 4]), (1108, [4, 6, 5, 7, 2, 3])]
theorem tagsOK132_6 : checkFootprintTags B132 6 tags132_6 = true := by decide +kernel
theorem labelsOK132_6 : checkTagLabels models6 tags132_6 = true := by decide +kernel


theorem score132_0 : Erdos23Certificate89H8.block0 B132 = (3947430764153479680000000000000) := by decide +kernel


theorem score132_1 : fastTagged1 B132 tags132_4 + 0 = (10022791817008044274614954059520) := by decide +kernel


theorem score132_2 : Erdos23Certificate89H8.independentPairScore B132 + (tg3 B132 tags132_6 + 0) = (0) := by decide +kernel


theorem score132_3 : fastTagged4 B132 tags132_4 + 0 = (542811110179756509640387312320) := by decide +kernel


theorem score132_4 : taggedBlock4 B132 tags132_6 = (0) := by decide +kernel


theorem score132_5 : Erdos23Certificate89H8.block5 B132 = (313789402027664640000000000000) := by decide +kernel


theorem score132_6 : taggedBlock6 B132 tags132_6 = (0) := by decide +kernel


theorem score132_7 : taggedBlock7 B132 tags132_6 = (0) := by decide +kernel


theorem score132_8 : fastTagged15 B132 tags132_4 + 0 = (0) := by decide +kernel


theorem score132_9 : taggedBlock9 B132 tags132_6 = (5574052571604257664000000000000) := by decide +kernel


theorem score132_10 : fastTagged21 B132 tags132_4 + 0 = (5498982097096788519125121895680) := by decide +kernel


theorem score132_11 : taggedBlock11 B132 tags132_6 = (-14423350514781556642339406592000) := by decide +kernel


theorem score132_12 : taggedBlock12 B132 tags132_6 = (3160861864315865882419439808000) := by decide +kernel


theorem score132_13 : memoGram29 B132 tags132_3 + 0 = (-4332738977118501131861417692800) := by
  have symm : Symmetric B132 := by
    change ∀ a b : Fin 8, B132 a b = B132 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B132 tags132_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B132 symm tags132_3 tagsOK132_3 labelsOK132_3,
    ← Erdos23Certificate89H8.coreBlock13 B132 symm]
  have same : B132 = Erdos23Enumeration.matrix 8 0x8100713 := packedMatrix_eq 8 0x8100713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_132


theorem score132_14 : fusedGram30 B132 tags132_4 + 0 = (2744315002432168735600971198720) := by decide +kernel


theorem score132_15 : fastTagged31 B132 tags132_4 + 0 = (-2318847112780921724544447717120) := by decide +kernel


theorem score132_16 : taggedBlock16 B132 tags132_6 = (-13367239372678927550992309440000) := by decide +kernel


theorem score132_17 : memoGram37 B132 tags132_3 + 0 = (3754476492348013606927379088000) := by
  have symm : Symmetric B132 := by
    change ∀ a b : Fin 8, B132 a b = B132 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B132 tags132_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B132 symm tags132_3 tagsOK132_3 labelsOK132_3,
    ← Erdos23Certificate89H8.coreBlock17 B132 symm]
  have same : B132 = Erdos23Enumeration.matrix 8 0x8100713 := packedMatrix_eq 8 0x8100713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_132


theorem score132_18 : taggedBlock18 B132 tags132_6 = (26169924606498953280000000000000) := by decide +kernel


theorem score132_19 : fastTagged43 B132 tags132_4 + 0 = (771709734772720770726130717440) := by decide +kernel


theorem score132_20 : taggedBlock20 B132 tags132_6 = (-7853187290476872960000000000000) := by decide +kernel


theorem score132_21 : memoGram48 B132 tags132_3 + 0 = (5074696096053524770926912076800) := by
  have symm : Symmetric B132 := by
    change ∀ a b : Fin 8, B132 a b = B132 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B132 tags132_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B132 symm tags132_3 tagsOK132_3 labelsOK132_3,
    ← Erdos23Certificate89H8.coreBlock21 B132 symm]
  have same : B132 = Erdos23Enumeration.matrix 8 0x8100713 := packedMatrix_eq 8 0x8100713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_132


theorem score132_22 : quadFast49 B132 tags132_2 + 0 = (2542469914783273729762569600000) := by
  have symm : Symmetric B132 := by
    change ∀ a b : Fin 8, B132 a b = B132 b a
    decide +kernel
  rw [quadFast_eq49 B132 symm tags132_2 tagsOK132_2]
  change taggedBlock22 B132 tags132_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B132 symm tags132_2 tagsOK132_2 labelsOK132_2,
    ← Erdos23Certificate89H8.coreBlock22 B132 symm]
  have same : B132 = Erdos23Enumeration.matrix 8 0x8100713 := packedMatrix_eq 8 0x8100713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_132


theorem score132_23 : taggedBlock23 B132 tags132_6 = (0) := by decide +kernel


theorem score132_24 : memoGram51 B132 tags132_2 + 0 = (-3399295718989692495792172569600) := by
  have symm : Symmetric B132 := by
    change ∀ a b : Fin 8, B132 a b = B132 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B132 tags132_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B132 symm tags132_2 tagsOK132_2 labelsOK132_2,
    ← Erdos23Certificate89H8.coreBlock24 B132 symm]
  have same : B132 = Erdos23Enumeration.matrix 8 0x8100713 := packedMatrix_eq 8 0x8100713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_132


theorem score132_25 : Erdos23Certificate89H8.block25 B132 = (-20829762335970846720000000000000) := by decide +kernel


theorem score132_26 : taggedBlock26 B132 tags132_6 = (0) := by decide +kernel


theorem score132_27 : Erdos23Certificate89H8.compressedBlock27 B132 = (-3716960489731177920000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked132 : score (Erdos23Enumeration.matrix 8 0x8100713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B132 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B132 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B132 x y = Erdos23Certificate89H8Core.B132 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B132 symmetric Erdos23Certificate89H8Core.tags132_2  Erdos23Certificate89H8Core.tags132_3  Erdos23Certificate89H8Core.tags132_4  Erdos23Certificate89H8Core.tags132_6
    Erdos23Certificate89H8Core.tagsOK132_2 Erdos23Certificate89H8Core.labelsOK132_2 Erdos23Certificate89H8Core.tagsOK132_3 Erdos23Certificate89H8Core.labelsOK132_3 Erdos23Certificate89H8Core.tagsOK132_4 Erdos23Certificate89H8Core.labelsOK132_4 Erdos23Certificate89H8Core.tagsOK132_6 Erdos23Certificate89H8Core.labelsOK132_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score132_0, Erdos23Certificate89H8Core.score132_1, Erdos23Certificate89H8Core.score132_2, Erdos23Certificate89H8Core.score132_3, Erdos23Certificate89H8Core.score132_4, Erdos23Certificate89H8Core.score132_5, Erdos23Certificate89H8Core.score132_6, Erdos23Certificate89H8Core.score132_7, Erdos23Certificate89H8Core.score132_8, Erdos23Certificate89H8Core.score132_9, Erdos23Certificate89H8Core.score132_10, Erdos23Certificate89H8Core.score132_11, Erdos23Certificate89H8Core.score132_12, Erdos23Certificate89H8Core.score132_13, Erdos23Certificate89H8Core.score132_14, Erdos23Certificate89H8Core.score132_15, Erdos23Certificate89H8Core.score132_16, Erdos23Certificate89H8Core.score132_17, Erdos23Certificate89H8Core.score132_18, Erdos23Certificate89H8Core.score132_19, Erdos23Certificate89H8Core.score132_20, Erdos23Certificate89H8Core.score132_21, Erdos23Certificate89H8Core.score132_22, Erdos23Certificate89H8Core.score132_23, Erdos23Certificate89H8Core.score132_24, Erdos23Certificate89H8Core.score132_25, Erdos23Certificate89H8Core.score132_26, Erdos23Certificate89H8Core.score132_27]
  decide +kernel

end Erdos23Certificate89H8
