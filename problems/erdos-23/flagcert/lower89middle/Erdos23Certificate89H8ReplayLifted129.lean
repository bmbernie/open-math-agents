import Erdos23Certificate89H7SmallLookup129
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B129 : Matrix 8 := fromRows 8 #[38, 9, 17, 82, 12, 129, 8, 32]

def tags129_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK129_2 : checkFootprintTags B129 2 tags129_2 = true := by decide +kernel
theorem labelsOK129_2 : checkTagLabels models2 tags129_2 = true := by decide +kernel

def tags129_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (1, [3, 6, 0]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [0, 5, 6]), (3, [5, 0, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (1, [5, 7, 1]), (0, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (1, [3, 6, 2]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (0, [2, 6, 7]), (1, [3, 4, 5]), (3, [3, 4, 6]), (1, [3, 4, 7]), (1, [3, 6, 5]), (1, [5, 7, 3]), (1, [3, 6, 7]), (0, [4, 5, 6]), (1, [5, 7, 4]), (0, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK129_3 : checkFootprintTags B129 3 tags129_3 = true := by decide +kernel
theorem labelsOK129_3 : checkTagLabels models3 tags129_3 = true := by decide +kernel

def tags129_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (13, [1, 3, 6, 0]), (3, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (3, [0, 1, 5, 6]), (13, [0, 5, 7, 1]), (1, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (12, [0, 3, 6, 2]), (1, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [0, 2, 5, 6]), (13, [0, 5, 7, 2]), (1, [0, 2, 6, 7]), (12, [0, 3, 4, 5]), (3, [3, 4, 6, 0]), (1, [3, 4, 0, 7]), (12, [0, 3, 6, 5]), (3, [5, 0, 7, 3]), (1, [3, 6, 0, 7]), (1, [0, 5, 4, 6]), (3, [5, 0, 7, 4]), (0, [0, 4, 6, 7]), (3, [5, 0, 7, 6]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (3, [3, 1, 6, 2]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (0, [1, 2, 5, 6]), (1, [5, 7, 1, 2]), (0, [1, 2, 6, 7]), (3, [3, 1, 4, 5]), (11, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (3, [3, 1, 6, 5]), (12, [1, 5, 7, 3]), (3, [3, 1, 6, 7]), (0, [1, 4, 5, 6]), (1, [5, 7, 1, 4]), (0, [1, 4, 6, 7]), (1, [5, 7, 1, 6]), (3, [4, 2, 3, 5]), (13, [3, 4, 2, 6]), (3, [4, 2, 3, 7]), (1, [3, 6, 2, 5]), (1, [5, 7, 2, 3]), (1, [3, 6, 2, 7]), (1, [2, 4, 5, 6]), (12, [2, 5, 7, 4]), (1, [2, 4, 6, 7]), (1, [5, 7, 2, 6]), (3, [3, 4, 6, 5]), (12, [3, 5, 7, 4]), (3, [3, 4, 6, 7]), (12, [3, 5, 7, 6]), (1, [5, 7, 4, 6])]
theorem tagsOK129_4 : checkFootprintTags B129 4 tags129_4 = true := by decide +kernel
theorem labelsOK129_4 : checkTagLabels models4 tags129_4 = true := by decide +kernel

def tags129_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [3, 0, 2, 4, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (1110, [0, 3, 1, 6, 2, 5]), (1187, [0, 1, 5, 7, 3, 2]), (86, [0, 3, 1, 6, 2, 7]), (77, [0, 2, 4, 1, 5, 6]), (1187, [0, 2, 5, 7, 4, 1]), (13, [0, 2, 4, 1, 6, 7]), (77, [0, 5, 7, 1, 2, 6]), (1110, [3, 0, 1, 5, 4, 6]), (1196, [3, 5, 0, 1, 7, 4]), (77, [3, 1, 0, 4, 6, 7]), (1196, [3, 5, 0, 1, 7, 6]), (13, [0, 5, 7, 1, 4, 6]), (1196, [0, 3, 4, 2, 6, 5]), (1196, [4, 5, 0, 2, 7, 3]), (86, [2, 3, 4, 6, 0, 7]), (1185, [0, 5, 3, 6, 7, 2]), (86, [2, 5, 0, 7, 4, 6]), (1108, [3, 5, 0, 7, 4, 6]), (77, [3, 4, 2, 1, 6, 5]), (1185, [3, 4, 5, 7, 2, 1]), (77, [3, 4, 2, 1, 6, 7]), (76, [3, 5, 7, 1, 6, 2]), (12, [2, 5, 7, 4, 1, 6]), (1100, [3, 5, 7, 1, 4, 6]), (1185, [3, 4, 5, 7, 2, 6])]
theorem tagsOK129_6 : checkFootprintTags B129 6 tags129_6 = true := by decide +kernel
theorem labelsOK129_6 : checkTagLabels models6 tags129_6 = true := by decide +kernel


theorem score129_0 : Erdos23Certificate89H8.block0 B129 = (3947430764153479680000000000000) := by decide +kernel


theorem score129_1 : fastTagged1 B129 tags129_4 + 0 = (3288320980724228307490890498240) := by decide +kernel


theorem score129_2 : Erdos23Certificate89H8.independentPairScore B129 + (tg3 B129 tags129_6 + 0) = (0) := by decide +kernel


theorem score129_3 : fastTagged4 B129 tags129_4 + 0 = (1346280740008112926207805704320) := by decide +kernel


theorem score129_4 : taggedBlock4 B129 tags129_6 = (0) := by decide +kernel


theorem score129_5 : Erdos23Certificate89H8.block5 B129 = (-9508769758414080000000000000) := by decide +kernel


theorem score129_6 : taggedBlock6 B129 tags129_6 = (-11909574933357597194264493312000) := by decide +kernel


theorem score129_7 : taggedBlock7 B129 tags129_6 = (0) := by decide +kernel


theorem score129_8 : fastTagged15 B129 tags129_4 + 0 = (0) := by decide +kernel


theorem score129_9 : taggedBlock9 B129 tags129_6 = (-5007752505992041344000000000000) := by decide +kernel


theorem score129_10 : fastTagged21 B129 tags129_4 + 0 = (-3087157544353540102666027403520) := by decide +kernel


theorem score129_11 : taggedBlock11 B129 tags129_6 = (-4803091203187000319987825280000) := by decide +kernel


theorem score129_12 : taggedBlock12 B129 tags129_6 = (-5625651964040670434424773760000) := by decide +kernel


theorem score129_13 : memoGram29 B129 tags129_3 + 0 = (2493351843511589635298162947200) := by
  have symm : Symmetric B129 := by
    change ∀ a b : Fin 8, B129 a b = B129 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B129 tags129_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B129 symm tags129_3 tagsOK129_3 labelsOK129_3,
    ← Erdos23Certificate89H8.coreBlock13 B129 symm]
  have same : B129 = Erdos23Enumeration.matrix 8 0x4040713 := packedMatrix_eq 8 0x4040713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_129


theorem score129_14 : fusedGram30 B129 tags129_4 + 0 = (811342191347457989586741158400) := by decide +kernel


theorem score129_15 : fastTagged31 B129 tags129_4 + 0 = (958107611320298022640534705920) := by decide +kernel


theorem score129_16 : taggedBlock16 B129 tags129_6 = (5399137309429777946213389824000) := by decide +kernel


theorem score129_17 : memoGram37 B129 tags129_3 + 0 = (-635211956445913632461545900800) := by
  have symm : Symmetric B129 := by
    change ∀ a b : Fin 8, B129 a b = B129 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B129 tags129_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B129 symm tags129_3 tagsOK129_3 labelsOK129_3,
    ← Erdos23Certificate89H8.coreBlock17 B129 symm]
  have same : B129 = Erdos23Enumeration.matrix 8 0x4040713 := packedMatrix_eq 8 0x4040713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_129


theorem score129_18 : taggedBlock18 B129 tags129_6 = (4426258952404729440000000000000) := by decide +kernel


theorem score129_19 : fastTagged43 B129 tags129_4 + 0 = (-689080716062489651808285100800) := by decide +kernel


theorem score129_20 : taggedBlock20 B129 tags129_6 = (8229840225907386240000000000000) := by decide +kernel


theorem score129_21 : memoGram48 B129 tags129_3 + 0 = (661763028809682276441848822400) := by
  have symm : Symmetric B129 := by
    change ∀ a b : Fin 8, B129 a b = B129 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B129 tags129_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B129 symm tags129_3 tagsOK129_3 labelsOK129_3,
    ← Erdos23Certificate89H8.coreBlock21 B129 symm]
  have same : B129 = Erdos23Enumeration.matrix 8 0x4040713 := packedMatrix_eq 8 0x4040713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_129


theorem score129_22 : quadFast49 B129 tags129_2 + 0 = (-221106254932671680955198816000) := by
  have symm : Symmetric B129 := by
    change ∀ a b : Fin 8, B129 a b = B129 b a
    decide +kernel
  rw [quadFast_eq49 B129 symm tags129_2 tagsOK129_2]
  change taggedBlock22 B129 tags129_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B129 symm tags129_2 tagsOK129_2 labelsOK129_2,
    ← Erdos23Certificate89H8.coreBlock22 B129 symm]
  have same : B129 = Erdos23Enumeration.matrix 8 0x4040713 := packedMatrix_eq 8 0x4040713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_129


theorem score129_23 : taggedBlock23 B129 tags129_6 = (0) := by decide +kernel


theorem score129_24 : memoGram51 B129 tags129_2 + 0 = (-367624333597141151465022950400) := by
  have symm : Symmetric B129 := by
    change ∀ a b : Fin 8, B129 a b = B129 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B129 tags129_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B129 symm tags129_2 tagsOK129_2 labelsOK129_2,
    ← Erdos23Certificate89H8.coreBlock24 B129 symm]
  have same : B129 = Erdos23Enumeration.matrix 8 0x4040713 := packedMatrix_eq 8 0x4040713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_129


theorem score129_25 : Erdos23Certificate89H8.block25 B129 = (-721915191436336128000000000000) := by decide +kernel


theorem score129_26 : taggedBlock26 B129 tags129_6 = (0) := by decide +kernel


theorem score129_27 : Erdos23Certificate89H8.compressedBlock27 B129 = (1381970552944322880000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked129 : score (Erdos23Enumeration.matrix 8 0x4040713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B129 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B129 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B129 x y = Erdos23Certificate89H8Core.B129 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B129 symmetric Erdos23Certificate89H8Core.tags129_2  Erdos23Certificate89H8Core.tags129_3  Erdos23Certificate89H8Core.tags129_4  Erdos23Certificate89H8Core.tags129_6
    Erdos23Certificate89H8Core.tagsOK129_2 Erdos23Certificate89H8Core.labelsOK129_2 Erdos23Certificate89H8Core.tagsOK129_3 Erdos23Certificate89H8Core.labelsOK129_3 Erdos23Certificate89H8Core.tagsOK129_4 Erdos23Certificate89H8Core.labelsOK129_4 Erdos23Certificate89H8Core.tagsOK129_6 Erdos23Certificate89H8Core.labelsOK129_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score129_0, Erdos23Certificate89H8Core.score129_1, Erdos23Certificate89H8Core.score129_2, Erdos23Certificate89H8Core.score129_3, Erdos23Certificate89H8Core.score129_4, Erdos23Certificate89H8Core.score129_5, Erdos23Certificate89H8Core.score129_6, Erdos23Certificate89H8Core.score129_7, Erdos23Certificate89H8Core.score129_8, Erdos23Certificate89H8Core.score129_9, Erdos23Certificate89H8Core.score129_10, Erdos23Certificate89H8Core.score129_11, Erdos23Certificate89H8Core.score129_12, Erdos23Certificate89H8Core.score129_13, Erdos23Certificate89H8Core.score129_14, Erdos23Certificate89H8Core.score129_15, Erdos23Certificate89H8Core.score129_16, Erdos23Certificate89H8Core.score129_17, Erdos23Certificate89H8Core.score129_18, Erdos23Certificate89H8Core.score129_19, Erdos23Certificate89H8Core.score129_20, Erdos23Certificate89H8Core.score129_21, Erdos23Certificate89H8Core.score129_22, Erdos23Certificate89H8Core.score129_23, Erdos23Certificate89H8Core.score129_24, Erdos23Certificate89H8Core.score129_25, Erdos23Certificate89H8Core.score129_26, Erdos23Certificate89H8Core.score129_27]
  decide +kernel

end Erdos23Certificate89H8
