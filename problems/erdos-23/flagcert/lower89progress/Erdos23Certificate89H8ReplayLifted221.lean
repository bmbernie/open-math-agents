import Erdos23Certificate89H7SmallLookup221
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B221 : Matrix 8 := fromRows 8 #[54, 73, 9, 6, 129, 1, 2, 16]

def tags221_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (1, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK221_2 : checkFootprintTags B221 2 tags221_2 = true := by decide +kernel
theorem labelsOK221_2 : checkTagLabels models2 tags221_2 = true := by decide +kernel

def tags221_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [0, 4, 3]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [0, 4, 5]), (1, [0, 4, 6]), (3, [4, 0, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [1, 6, 2]), (0, [1, 2, 7]), (1, [1, 3, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (1, [4, 7, 1]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (1, [4, 7, 2]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (1, [4, 7, 3]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (1, [4, 7, 5]), (1, [4, 7, 6]), (0, [5, 6, 7])]
theorem tagsOK221_3 : checkFootprintTags B221 3 tags221_3 = true := by decide +kernel
theorem labelsOK221_3 : checkTagLabels models3 tags221_3 = true := by decide +kernel

def tags221_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (11, [0, 1, 2, 4]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (3, [0, 1, 2, 7]), (13, [0, 1, 3, 4]), (13, [0, 1, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (11, [0, 1, 4, 5]), (13, [0, 1, 6, 4]), (13, [0, 4, 7, 1]), (13, [0, 1, 6, 5]), (3, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (13, [0, 2, 3, 4]), (13, [0, 2, 3, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (11, [0, 2, 4, 5]), (3, [0, 2, 4, 6]), (13, [0, 4, 7, 2]), (3, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (3, [0, 4, 5, 3]), (1, [0, 4, 3, 6]), (3, [4, 0, 7, 3]), (1, [0, 5, 3, 6]), (1, [0, 5, 3, 7]), (0, [0, 3, 6, 7]), (3, [0, 4, 5, 6]), (13, [0, 4, 7, 5]), (3, [4, 0, 7, 6]), (1, [0, 5, 6, 7]), (3, [3, 1, 2, 4]), (3, [3, 1, 2, 5]), (13, [1, 3, 2, 6]), (3, [3, 1, 2, 7]), (0, [1, 2, 4, 5]), (1, [1, 6, 2, 4]), (1, [4, 7, 1, 2]), (1, [1, 6, 2, 5]), (0, [1, 2, 5, 7]), (1, [1, 6, 2, 7]), (1, [1, 3, 4, 5]), (3, [1, 3, 6, 4]), (12, [1, 4, 7, 3]), (3, [1, 3, 6, 5]), (1, [1, 3, 5, 7]), (3, [1, 3, 6, 7]), (1, [1, 6, 4, 5]), (1, [4, 7, 1, 5]), (12, [1, 4, 7, 6]), (1, [1, 6, 5, 7]), (1, [2, 3, 4, 5]), (1, [2, 3, 4, 6]), (12, [2, 4, 7, 3]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (1, [4, 7, 2, 5]), (1, [4, 7, 2, 6]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (1, [4, 7, 3, 5]), (1, [4, 7, 3, 6]), (0, [3, 5, 6, 7]), (1, [4, 7, 5, 6])]
theorem tagsOK221_4 : checkFootprintTags B221 4 tags221_4 = true := by decide +kernel
theorem labelsOK221_4 : checkTagLabels models4 tags221_4 = true := by decide +kernel

def tags221_6 : List (RootTag 8) := [(1118, [0, 3, 1, 2, 4, 5]), (1197, [0, 1, 3, 2, 6, 4]), (3298, [0, 3, 4, 7, 1, 2]), (1197, [0, 1, 3, 2, 6, 5]), (94, [0, 3, 1, 2, 5, 7]), (94, [1, 2, 0, 3, 6, 7]), (1101, [0, 1, 6, 2, 4, 5]), (1101, [0, 4, 7, 1, 2, 5]), (1187, [0, 1, 4, 7, 6, 2]), (77, [0, 1, 6, 2, 5, 7]), (1109, [0, 1, 3, 6, 4, 5]), (1187, [0, 1, 4, 7, 3, 5]), (1110, [1, 4, 0, 7, 3, 6]), (77, [1, 0, 5, 3, 6, 7]), (1187, [0, 1, 4, 7, 6, 5]), (77, [0, 2, 3, 4, 5, 6]), (1187, [0, 2, 4, 7, 3, 5]), (86, [2, 4, 0, 7, 3, 6]), (13, [0, 2, 3, 5, 6, 7]), (77, [0, 4, 7, 2, 5, 6]), (13, [0, 4, 7, 5, 3, 6]), (13, [1, 3, 2, 6, 4, 5]), (76, [3, 4, 7, 1, 2, 5]), (1185, [1, 3, 4, 7, 2, 6]), (13, [1, 3, 2, 6, 5, 7]), (12, [1, 4, 7, 6, 2, 5]), (76, [1, 4, 7, 3, 6, 5]), (12, [2, 4, 7, 3, 5, 6])]
theorem tagsOK221_6 : checkFootprintTags B221 6 tags221_6 = true := by decide +kernel
theorem labelsOK221_6 : checkTagLabels models6 tags221_6 = true := by decide +kernel


theorem score221_0 : Erdos23Certificate89H8.block0 B221 = (3947430764153479680000000000000) := by decide +kernel


theorem score221_1 : fastTagged1 B221 tags221_4 + 0 = (-6837136458304076519322971738880) := by decide +kernel


theorem score221_2 : Erdos23Certificate89H8.independentPairScore B221 + (tg3 B221 tags221_6 + 0) = (0) := by decide +kernel


theorem score221_3 : fastTagged4 B221 tags221_4 + 0 = (1049712166306592044121659295040) := by decide +kernel


theorem score221_4 : taggedBlock4 B221 tags221_6 = (0) := by decide +kernel


theorem score221_5 : Erdos23Certificate89H8.block5 B221 = (-508719182075153280000000000000) := by decide +kernel


theorem score221_6 : taggedBlock6 B221 tags221_6 = (53744559277656994271325795456000) := by decide +kernel


theorem score221_7 : taggedBlock7 B221 tags221_6 = (0) := by decide +kernel


theorem score221_8 : fastTagged15 B221 tags221_4 + 0 = (-970115216918875756665971126400) := by decide +kernel


theorem score221_9 : taggedBlock9 B221 tags221_6 = (2043578426551754400000000000000) := by decide +kernel


theorem score221_10 : fastTagged21 B221 tags221_4 + 0 = (-6259305533481314749968938254080) := by decide +kernel


theorem score221_11 : taggedBlock11 B221 tags221_6 = (-5194774895838930463637245824000) := by decide +kernel


theorem score221_12 : taggedBlock12 B221 tags221_6 = (0) := by decide +kernel


theorem score221_13 : memoGram29 B221 tags221_3 + 0 = (-4033421842159592643630725856000) := by
  have symm : Symmetric B221 := by
    change ∀ a b : Fin 8, B221 a b = B221 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B221 tags221_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B221 symm tags221_3 tagsOK221_3 labelsOK221_3,
    ← Erdos23Certificate89H8.coreBlock13 B221 symm]
  have same : B221 = Erdos23Enumeration.matrix 8 0x2010473 := packedMatrix_eq 8 0x2010473
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_221


theorem score221_14 : fusedGram30 B221 tags221_4 + 0 = (-7038707310821554984174148916480) := by decide +kernel


theorem score221_15 : fastTagged31 B221 tags221_4 + 0 = (-883086768382851450981990725760) := by decide +kernel


theorem score221_16 : taggedBlock16 B221 tags221_6 = (-2517026662358368654718103264000) := by decide +kernel


theorem score221_17 : memoGram37 B221 tags221_3 + 0 = (-11795202274750922905474992595200) := by
  have symm : Symmetric B221 := by
    change ∀ a b : Fin 8, B221 a b = B221 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B221 tags221_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B221 symm tags221_3 tagsOK221_3 labelsOK221_3,
    ← Erdos23Certificate89H8.coreBlock17 B221 symm]
  have same : B221 = Erdos23Enumeration.matrix 8 0x2010473 := packedMatrix_eq 8 0x2010473
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_221


theorem score221_18 : taggedBlock18 B221 tags221_6 = (-1889237006306385120000000000000) := by decide +kernel


theorem score221_19 : fastTagged43 B221 tags221_4 + 0 = (-4780796866020829863614207658240) := by decide +kernel


theorem score221_20 : taggedBlock20 B221 tags221_6 = (-18848142544465301760000000000000) := by decide +kernel


theorem score221_21 : memoGram48 B221 tags221_3 + 0 = (-5386312657739300073311534486400) := by
  have symm : Symmetric B221 := by
    change ∀ a b : Fin 8, B221 a b = B221 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B221 tags221_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B221 symm tags221_3 tagsOK221_3 labelsOK221_3,
    ← Erdos23Certificate89H8.coreBlock21 B221 symm]
  have same : B221 = Erdos23Enumeration.matrix 8 0x2010473 := packedMatrix_eq 8 0x2010473
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_221


theorem score221_22 : quadFast49 B221 tags221_2 + 0 = (-2777579891338700858610128544000) := by
  have symm : Symmetric B221 := by
    change ∀ a b : Fin 8, B221 a b = B221 b a
    decide +kernel
  rw [quadFast_eq49 B221 symm tags221_2 tagsOK221_2]
  change taggedBlock22 B221 tags221_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B221 symm tags221_2 tagsOK221_2 labelsOK221_2,
    ← Erdos23Certificate89H8.coreBlock22 B221 symm]
  have same : B221 = Erdos23Enumeration.matrix 8 0x2010473 := packedMatrix_eq 8 0x2010473
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_221


theorem score221_23 : taggedBlock23 B221 tags221_6 = (-1822514203696032000000000000000) := by decide +kernel


theorem score221_24 : memoGram51 B221 tags221_2 + 0 = (301011372999683106784100985600) := by
  have symm : Symmetric B221 := by
    change ∀ a b : Fin 8, B221 a b = B221 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B221 tags221_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B221 symm tags221_2 tagsOK221_2 labelsOK221_2,
    ← Erdos23Certificate89H8.coreBlock24 B221 symm]
  have same : B221 = Erdos23Enumeration.matrix 8 0x2010473 := packedMatrix_eq 8 0x2010473
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_221


theorem score221_25 : Erdos23Certificate89H8.block25 B221 = (19616067659695643136000000000000) := by decide +kernel


theorem score221_26 : taggedBlock26 B221 tags221_6 = (0) := by decide +kernel


theorem score221_27 : Erdos23Certificate89H8.compressedBlock27 B221 = (704372880807953280000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked221 : score (Erdos23Enumeration.matrix 8 0x2010473) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B221 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B221 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B221 x y = Erdos23Certificate89H8Core.B221 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B221 symmetric Erdos23Certificate89H8Core.tags221_2  Erdos23Certificate89H8Core.tags221_3  Erdos23Certificate89H8Core.tags221_4  Erdos23Certificate89H8Core.tags221_6
    Erdos23Certificate89H8Core.tagsOK221_2 Erdos23Certificate89H8Core.labelsOK221_2 Erdos23Certificate89H8Core.tagsOK221_3 Erdos23Certificate89H8Core.labelsOK221_3 Erdos23Certificate89H8Core.tagsOK221_4 Erdos23Certificate89H8Core.labelsOK221_4 Erdos23Certificate89H8Core.tagsOK221_6 Erdos23Certificate89H8Core.labelsOK221_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score221_0, Erdos23Certificate89H8Core.score221_1, Erdos23Certificate89H8Core.score221_2, Erdos23Certificate89H8Core.score221_3, Erdos23Certificate89H8Core.score221_4, Erdos23Certificate89H8Core.score221_5, Erdos23Certificate89H8Core.score221_6, Erdos23Certificate89H8Core.score221_7, Erdos23Certificate89H8Core.score221_8, Erdos23Certificate89H8Core.score221_9, Erdos23Certificate89H8Core.score221_10, Erdos23Certificate89H8Core.score221_11, Erdos23Certificate89H8Core.score221_12, Erdos23Certificate89H8Core.score221_13, Erdos23Certificate89H8Core.score221_14, Erdos23Certificate89H8Core.score221_15, Erdos23Certificate89H8Core.score221_16, Erdos23Certificate89H8Core.score221_17, Erdos23Certificate89H8Core.score221_18, Erdos23Certificate89H8Core.score221_19, Erdos23Certificate89H8Core.score221_20, Erdos23Certificate89H8Core.score221_21, Erdos23Certificate89H8Core.score221_22, Erdos23Certificate89H8Core.score221_23, Erdos23Certificate89H8Core.score221_24, Erdos23Certificate89H8Core.score221_25, Erdos23Certificate89H8Core.score221_26, Erdos23Certificate89H8Core.score221_27]
  decide +kernel

end Erdos23Certificate89H8
