import Erdos23Certificate89H7SmallLookup145
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B145 : Matrix 8 := fromRows 8 #[70, 41, 49, 18, 12, 6, 1, 0]

def tags145_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK145_2 : checkFootprintTags B145 2 tags145_2 = true := by decide +kernel
theorem labelsOK145_2 : checkTagLabels models2 tags145_2 = true := by decide +kernel

def tags145_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [0, 6, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (0, [0, 5, 7]), (1, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (0, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK145_3 : checkFootprintTags B145 3 tags145_3 = true := by decide +kernel
theorem labelsOK145_3 : checkTagLabels models3 tags145_3 = true := by decide +kernel

def tags145_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [0, 1, 3, 6]), (3, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (1, [0, 1, 4, 7]), (13, [0, 1, 5, 6]), (3, [1, 0, 5, 7]), (3, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [0, 2, 6, 3]), (1, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 5, 6]), (3, [2, 0, 5, 7]), (3, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (12, [0, 3, 4, 6]), (1, [3, 4, 0, 7]), (1, [0, 6, 3, 5]), (0, [0, 3, 5, 7]), (1, [0, 6, 3, 7]), (1, [0, 6, 4, 5]), (0, [0, 4, 5, 7]), (1, [0, 6, 4, 7]), (1, [0, 6, 5, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (3, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (1, [1, 5, 4, 6]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (1, [2, 5, 3, 6]), (1, [2, 5, 3, 7]), (0, [2, 3, 6, 7]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK145_4 : checkFootprintTags B145 4 tags145_4 = true := by decide +kernel
theorem labelsOK145_4 : checkTagLabels models4 tags145_4 = true := by decide +kernel

def tags145_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (1260, [0, 3, 4, 2, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (1197, [0, 1, 5, 2, 3, 6]), (94, [1, 2, 0, 5, 3, 7]), (77, [0, 1, 3, 2, 6, 7]), (1197, [0, 2, 5, 1, 4, 6]), (94, [2, 1, 0, 5, 4, 7]), (77, [0, 2, 4, 1, 6, 7]), (94, [0, 5, 1, 2, 6, 7]), (1187, [1, 0, 3, 4, 6, 5]), (77, [1, 3, 4, 0, 5, 7]), (86, [0, 3, 1, 4, 6, 7]), (77, [1, 0, 6, 3, 5, 7]), (13, [0, 1, 5, 6, 4, 7]), (1187, [2, 0, 4, 3, 6, 5]), (77, [2, 4, 3, 0, 5, 7]), (86, [0, 4, 2, 3, 6, 7]), (13, [0, 2, 5, 6, 3, 7]), (77, [2, 0, 6, 4, 5, 7]), (12, [0, 3, 4, 6, 5, 7]), (236, [1, 2, 4, 3, 5, 6]), (236, [1, 2, 4, 3, 5, 7]), (13, [3, 4, 2, 1, 6, 7]), (13, [1, 5, 2, 3, 6, 7]), (13, [2, 5, 1, 4, 6, 7]), (13, [1, 3, 4, 5, 6, 7]), (13, [2, 4, 3, 5, 6, 7])]
theorem tagsOK145_6 : checkFootprintTags B145 6 tags145_6 = true := by decide +kernel
theorem labelsOK145_6 : checkTagLabels models6 tags145_6 = true := by decide +kernel


theorem score145_0 : Erdos23Certificate89H8.block0 B145 = (3947430764153479680000000000000) := by decide +kernel


theorem score145_1 : fastTagged1 B145 tags145_4 + 0 = (-761297446341403957861695388800) := by decide +kernel


theorem score145_2 : Erdos23Certificate89H8.independentPairScore B145 + (tg3 B145 tags145_6 + 0) = (0) := by decide +kernel


theorem score145_3 : fastTagged4 B145 tags145_4 + 0 = (-2678233751046254107980850167360) := by decide +kernel


theorem score145_4 : taggedBlock4 B145 tags145_6 = (0) := by decide +kernel


theorem score145_5 : Erdos23Certificate89H8.block5 B145 = (798736659706782720000000000000) := by decide +kernel


theorem score145_6 : taggedBlock6 B145 tags145_6 = (-19950456881419396841997556992000) := by decide +kernel


theorem score145_7 : taggedBlock7 B145 tags145_6 = (0) := by decide +kernel


theorem score145_8 : fastTagged15 B145 tags145_4 + 0 = (4221455063351179296578172652800) := by decide +kernel


theorem score145_9 : taggedBlock9 B145 tags145_6 = (-16856184411518715648000000000000) := by decide +kernel


theorem score145_10 : fastTagged21 B145 tags145_4 + 0 = (17077064007841077576578205680640) := by decide +kernel


theorem score145_11 : taggedBlock11 B145 tags145_6 = (0) := by decide +kernel


theorem score145_12 : taggedBlock12 B145 tags145_6 = (0) := by decide +kernel


theorem score145_13 : memoGram29 B145 tags145_3 + 0 = (-1658946347160030515942260012800) := by
  have symm : Symmetric B145 := by
    change ∀ a b : Fin 8, B145 a b = B145 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B145 tags145_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B145 symm tags145_3 tagsOK145_3 labelsOK145_3,
    ← Erdos23Certificate89H8.coreBlock13 B145 symm]
  have same : B145 = Erdos23Enumeration.matrix 8 0x9b13 := packedMatrix_eq 8 0x9b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_145


theorem score145_14 : fusedGram30 B145 tags145_4 + 0 = (2462870589482023367391454913280) := by decide +kernel


theorem score145_15 : fastTagged31 B145 tags145_4 + 0 = (26269644484295630966882315520) := by decide +kernel


theorem score145_16 : taggedBlock16 B145 tags145_6 = (0) := by decide +kernel


theorem score145_17 : memoGram37 B145 tags145_3 + 0 = (6638288872123150342601812819200) := by
  have symm : Symmetric B145 := by
    change ∀ a b : Fin 8, B145 a b = B145 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B145 tags145_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B145 symm tags145_3 tagsOK145_3 labelsOK145_3,
    ← Erdos23Certificate89H8.coreBlock17 B145 symm]
  have same : B145 = Erdos23Enumeration.matrix 8 0x9b13 := packedMatrix_eq 8 0x9b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_145


theorem score145_18 : taggedBlock18 B145 tags145_6 = (-6484980975238402560000000000000) := by decide +kernel


theorem score145_19 : fastTagged43 B145 tags145_4 + 0 = (-1946620510473683680885688947200) := by decide +kernel


theorem score145_20 : taggedBlock20 B145 tags145_6 = (4903062124874094720000000000000) := by decide +kernel


theorem score145_21 : memoGram48 B145 tags145_3 + 0 = (1498927958449271025373371273600) := by
  have symm : Symmetric B145 := by
    change ∀ a b : Fin 8, B145 a b = B145 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B145 tags145_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B145 symm tags145_3 tagsOK145_3 labelsOK145_3,
    ← Erdos23Certificate89H8.coreBlock21 B145 symm]
  have same : B145 = Erdos23Enumeration.matrix 8 0x9b13 := packedMatrix_eq 8 0x9b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_145


theorem score145_22 : quadFast49 B145 tags145_2 + 0 = (1363306572494917053272482752000) := by
  have symm : Symmetric B145 := by
    change ∀ a b : Fin 8, B145 a b = B145 b a
    decide +kernel
  rw [quadFast_eq49 B145 symm tags145_2 tagsOK145_2]
  change taggedBlock22 B145 tags145_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B145 symm tags145_2 tagsOK145_2 labelsOK145_2,
    ← Erdos23Certificate89H8.coreBlock22 B145 symm]
  have same : B145 = Erdos23Enumeration.matrix 8 0x9b13 := packedMatrix_eq 8 0x9b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_145


theorem score145_23 : taggedBlock23 B145 tags145_6 = (0) := by decide +kernel


theorem score145_24 : memoGram51 B145 tags145_2 + 0 = (455435790983868066314400057600) := by
  have symm : Symmetric B145 := by
    change ∀ a b : Fin 8, B145 a b = B145 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B145 tags145_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B145 symm tags145_2 tagsOK145_2 labelsOK145_2,
    ← Erdos23Certificate89H8.coreBlock24 B145 symm]
  have same : B145 = Erdos23Enumeration.matrix 8 0x9b13 := packedMatrix_eq 8 0x9b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_145


theorem score145_25 : Erdos23Certificate89H8.block25 B145 = (2480321504205578880000000000000) := by decide +kernel


theorem score145_26 : taggedBlock26 B145 tags145_6 = (0) := by decide +kernel


theorem score145_27 : Erdos23Certificate89H8.compressedBlock27 B145 = (4353676321517328960000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked145 : score (Erdos23Enumeration.matrix 8 0x9b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B145 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B145 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B145 x y = Erdos23Certificate89H8Core.B145 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B145 symmetric Erdos23Certificate89H8Core.tags145_2  Erdos23Certificate89H8Core.tags145_3  Erdos23Certificate89H8Core.tags145_4  Erdos23Certificate89H8Core.tags145_6
    Erdos23Certificate89H8Core.tagsOK145_2 Erdos23Certificate89H8Core.labelsOK145_2 Erdos23Certificate89H8Core.tagsOK145_3 Erdos23Certificate89H8Core.labelsOK145_3 Erdos23Certificate89H8Core.tagsOK145_4 Erdos23Certificate89H8Core.labelsOK145_4 Erdos23Certificate89H8Core.tagsOK145_6 Erdos23Certificate89H8Core.labelsOK145_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score145_0, Erdos23Certificate89H8Core.score145_1, Erdos23Certificate89H8Core.score145_2, Erdos23Certificate89H8Core.score145_3, Erdos23Certificate89H8Core.score145_4, Erdos23Certificate89H8Core.score145_5, Erdos23Certificate89H8Core.score145_6, Erdos23Certificate89H8Core.score145_7, Erdos23Certificate89H8Core.score145_8, Erdos23Certificate89H8Core.score145_9, Erdos23Certificate89H8Core.score145_10, Erdos23Certificate89H8Core.score145_11, Erdos23Certificate89H8Core.score145_12, Erdos23Certificate89H8Core.score145_13, Erdos23Certificate89H8Core.score145_14, Erdos23Certificate89H8Core.score145_15, Erdos23Certificate89H8Core.score145_16, Erdos23Certificate89H8Core.score145_17, Erdos23Certificate89H8Core.score145_18, Erdos23Certificate89H8Core.score145_19, Erdos23Certificate89H8Core.score145_20, Erdos23Certificate89H8Core.score145_21, Erdos23Certificate89H8Core.score145_22, Erdos23Certificate89H8Core.score145_23, Erdos23Certificate89H8Core.score145_24, Erdos23Certificate89H8Core.score145_25, Erdos23Certificate89H8Core.score145_26, Erdos23Certificate89H8Core.score145_27]
  decide +kernel

end Erdos23Certificate89H8
