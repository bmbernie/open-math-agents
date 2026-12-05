import Erdos23Certificate89H7SmallLookup189
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B189 : Matrix 8 := fromRows 8 #[134, 41, 113, 82, 12, 134, 12, 33]

def tags189_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK189_2 : checkFootprintTags B189 2 tags189_2 = true := by decide +kernel
theorem labelsOK189_2 : checkTagLabels models2 tags189_2 = true := by decide +kernel

def tags189_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (3, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [3, 6, 0]), (1, [0, 7, 3]), (0, [0, 4, 5]), (0, [0, 4, 6]), (1, [0, 7, 4]), (0, [0, 5, 6]), (3, [7, 0, 5]), (1, [0, 7, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (1, [2, 6, 1]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (3, [5, 1, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (3, [6, 2, 3]), (0, [2, 3, 7]), (3, [2, 4, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (3, [2, 5, 6]), (3, [5, 2, 7]), (1, [2, 6, 7]), (1, [3, 4, 5]), (3, [3, 4, 6]), (1, [3, 4, 7]), (1, [3, 6, 5]), (1, [5, 7, 3]), (1, [3, 6, 7]), (0, [4, 5, 6]), (1, [5, 7, 4]), (0, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK189_3 : checkFootprintTags B189 3 tags189_3 = true := by decide +kernel
theorem labelsOK189_3 : checkTagLabels models3 tags189_3 = true := by decide +kernel

def tags189_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (13, [0, 2, 6, 1]), (11, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [1, 3, 6, 0]), (13, [0, 1, 3, 7]), (3, [1, 0, 5, 4]), (1, [0, 1, 4, 6]), (3, [0, 1, 7, 4]), (3, [1, 0, 5, 6]), (30, [0, 5, 1, 7]), (3, [0, 1, 7, 6]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (13, [2, 6, 3, 0]), (3, [0, 2, 7, 3]), (11, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (11, [2, 0, 5, 6]), (30, [0, 5, 2, 7]), (13, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (3, [3, 4, 6, 0]), (12, [0, 3, 4, 7]), (1, [3, 6, 0, 5]), (3, [7, 0, 5, 3]), (12, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (3, [7, 0, 5, 4]), (1, [0, 7, 4, 6]), (3, [7, 0, 5, 6]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (13, [3, 6, 2, 1]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (3, [2, 4, 6, 1]), (1, [2, 4, 1, 7]), (13, [2, 5, 1, 6]), (11, [5, 1, 2, 7]), (1, [2, 6, 1, 7]), (13, [1, 3, 4, 5]), (11, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (13, [1, 3, 6, 5]), (13, [1, 5, 7, 3]), (3, [3, 1, 6, 7]), (1, [1, 5, 4, 6]), (3, [5, 1, 7, 4]), (0, [1, 4, 6, 7]), (3, [5, 1, 7, 6]), (13, [2, 4, 3, 5]), (30, [2, 3, 4, 6]), (3, [4, 2, 3, 7]), (13, [2, 6, 3, 5]), (3, [5, 2, 7, 3]), (3, [6, 2, 3, 7]), (11, [2, 4, 5, 6]), (13, [2, 5, 7, 4]), (3, [2, 4, 6, 7]), (13, [2, 5, 7, 6]), (3, [3, 4, 6, 5]), (12, [3, 5, 7, 4]), (3, [3, 4, 6, 7]), (12, [3, 5, 7, 6]), (1, [5, 7, 4, 6])]
theorem tagsOK189_4 : checkFootprintTags B189 4 tags189_4 = true := by decide +kernel
theorem labelsOK189_4 : checkTagLabels models4 tags189_4 = true := by decide +kernel

def tags189_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [2, 3, 1, 0, 4, 6]), (1260, [0, 3, 4, 2, 1, 7]), (3308, [1, 2, 6, 3, 0, 5]), (3302, [0, 5, 1, 3, 2, 7]), (1260, [0, 3, 6, 2, 1, 7]), (1118, [2, 1, 0, 5, 4, 6]), (3302, [0, 5, 2, 4, 1, 7]), (1109, [0, 2, 4, 6, 1, 7]), (3302, [0, 5, 2, 6, 1, 7]), (1109, [1, 3, 4, 6, 0, 5]), (3298, [1, 7, 3, 4, 0, 5]), (1110, [3, 0, 1, 7, 4, 6]), (3298, [1, 7, 3, 6, 0, 5]), (30, [0, 5, 1, 7, 4, 6]), (1118, [2, 3, 4, 6, 0, 5]), (3298, [2, 7, 4, 3, 0, 5]), (3298, [2, 3, 0, 7, 4, 6]), (3298, [2, 7, 6, 3, 0, 5]), (1118, [2, 7, 0, 5, 4, 6]), (1108, [3, 7, 0, 5, 4, 6]), (3308, [2, 3, 1, 5, 4, 6]), (1260, [5, 3, 4, 2, 1, 7]), (94, [3, 2, 4, 6, 1, 7]), (1260, [5, 3, 6, 2, 1, 7]), (1109, [2, 5, 1, 7, 4, 6]), (1110, [3, 5, 1, 7, 4, 6]), (3298, [2, 3, 5, 7, 4, 6])]
theorem tagsOK189_6 : checkFootprintTags B189 6 tags189_6 = true := by decide +kernel
theorem labelsOK189_6 : checkTagLabels models6 tags189_6 = true := by decide +kernel


theorem score189_0 : Erdos23Certificate89H8.block0 B189 = (-34668739754739256320000000000000) := by decide +kernel


theorem score189_1 : fastTagged1 B189 tags189_4 + 0 = (23683435325353241974932169213440) := by decide +kernel


theorem score189_2 : Erdos23Certificate89H8.independentPairScore B189 + (tg3 B189 tags189_6 + 0) = (0) := by decide +kernel


theorem score189_3 : fastTagged4 B189 tags189_4 + 0 = (-357665047018079771960087978880) := by decide +kernel


theorem score189_4 : taggedBlock4 B189 tags189_6 = (0) := by decide +kernel


theorem score189_5 : Erdos23Certificate89H8.block5 B189 = (1528661913569239680000000000000) := by decide +kernel


theorem score189_6 : taggedBlock6 B189 tags189_6 = (23633548317606427200000000000000) := by decide +kernel


theorem score189_7 : taggedBlock7 B189 tags189_6 = (0) := by decide +kernel


theorem score189_8 : fastTagged15 B189 tags189_4 + 0 = (23254140370423553892727000122240) := by decide +kernel


theorem score189_9 : taggedBlock9 B189 tags189_6 = (-24931466041575139200000000000000) := by decide +kernel


theorem score189_10 : fastTagged21 B189 tags189_4 + 0 = (5420256647533238642295076577280) := by decide +kernel


theorem score189_11 : taggedBlock11 B189 tags189_6 = (9728183677723198396353824256000) := by decide +kernel


theorem score189_12 : taggedBlock12 B189 tags189_6 = (-44003534244240130560000000000000) := by decide +kernel


theorem score189_13 : memoGram29 B189 tags189_3 + 0 = (5310400821735173246630731814400) := by
  have symm : Symmetric B189 := by
    change ∀ a b : Fin 8, B189 a b = B189 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B189 tags189_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B189 symm tags189_3 tagsOK189_3 labelsOK189_3,
    ← Erdos23Certificate89H8.coreBlock13 B189 symm]
  have same : B189 = Erdos23Enumeration.matrix 8 0x4261b13 := packedMatrix_eq 8 0x4261b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_189


theorem score189_14 : fusedGram30 B189 tags189_4 + 0 = (6948320697857526952009632491520) := by decide +kernel


theorem score189_15 : fastTagged31 B189 tags189_4 + 0 = (8320610491863092439920774196480) := by decide +kernel


theorem score189_16 : taggedBlock16 B189 tags189_6 = (-579213209728581120000000000000) := by decide +kernel


theorem score189_17 : memoGram37 B189 tags189_3 + 0 = (15042153185737324769895549638400) := by
  have symm : Symmetric B189 := by
    change ∀ a b : Fin 8, B189 a b = B189 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B189 tags189_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B189 symm tags189_3 tagsOK189_3 labelsOK189_3,
    ← Erdos23Certificate89H8.coreBlock17 B189 symm]
  have same : B189 = Erdos23Enumeration.matrix 8 0x4261b13 := packedMatrix_eq 8 0x4261b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_189


theorem score189_18 : taggedBlock18 B189 tags189_6 = (7667942368516657920000000000000) := by decide +kernel


theorem score189_19 : fastTagged43 B189 tags189_4 + 0 = (1196578961506994665316107184640) := by decide +kernel


theorem score189_20 : taggedBlock20 B189 tags189_6 = (-3467296587463188480000000000000) := by decide +kernel


theorem score189_21 : memoGram48 B189 tags189_3 + 0 = (3468242912148331529775853382400) := by
  have symm : Symmetric B189 := by
    change ∀ a b : Fin 8, B189 a b = B189 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B189 tags189_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B189 symm tags189_3 tagsOK189_3 labelsOK189_3,
    ← Erdos23Certificate89H8.coreBlock21 B189 symm]
  have same : B189 = Erdos23Enumeration.matrix 8 0x4261b13 := packedMatrix_eq 8 0x4261b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_189


theorem score189_22 : quadFast49 B189 tags189_2 + 0 = (3292248692150385609742619904000) := by
  have symm : Symmetric B189 := by
    change ∀ a b : Fin 8, B189 a b = B189 b a
    decide +kernel
  rw [quadFast_eq49 B189 symm tags189_2 tagsOK189_2]
  change taggedBlock22 B189 tags189_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B189 symm tags189_2 tagsOK189_2 labelsOK189_2,
    ← Erdos23Certificate89H8.coreBlock22 B189 symm]
  have same : B189 = Erdos23Enumeration.matrix 8 0x4261b13 := packedMatrix_eq 8 0x4261b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_189


theorem score189_23 : taggedBlock23 B189 tags189_6 = (-2697321021470127360000000000000) := by decide +kernel


theorem score189_24 : memoGram51 B189 tags189_2 + 0 = (680465215090068512016159878400) := by
  have symm : Symmetric B189 := by
    change ∀ a b : Fin 8, B189 a b = B189 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B189 tags189_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B189 symm tags189_2 tagsOK189_2 labelsOK189_2,
    ← Erdos23Certificate89H8.coreBlock24 B189 symm]
  have same : B189 = Erdos23Enumeration.matrix 8 0x4261b13 := packedMatrix_eq 8 0x4261b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_189


theorem score189_25 : Erdos23Certificate89H8.block25 B189 = (-24365972069201702016000000000000) := by decide +kernel


theorem score189_26 : taggedBlock26 B189 tags189_6 = (0) := by decide +kernel


theorem score189_27 : Erdos23Certificate89H8.compressedBlock27 B189 = (-4234728655372723200000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked189 : score (Erdos23Enumeration.matrix 8 0x4261b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B189 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B189 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B189 x y = Erdos23Certificate89H8Core.B189 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B189 symmetric Erdos23Certificate89H8Core.tags189_2  Erdos23Certificate89H8Core.tags189_3  Erdos23Certificate89H8Core.tags189_4  Erdos23Certificate89H8Core.tags189_6
    Erdos23Certificate89H8Core.tagsOK189_2 Erdos23Certificate89H8Core.labelsOK189_2 Erdos23Certificate89H8Core.tagsOK189_3 Erdos23Certificate89H8Core.labelsOK189_3 Erdos23Certificate89H8Core.tagsOK189_4 Erdos23Certificate89H8Core.labelsOK189_4 Erdos23Certificate89H8Core.tagsOK189_6 Erdos23Certificate89H8Core.labelsOK189_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score189_0, Erdos23Certificate89H8Core.score189_1, Erdos23Certificate89H8Core.score189_2, Erdos23Certificate89H8Core.score189_3, Erdos23Certificate89H8Core.score189_4, Erdos23Certificate89H8Core.score189_5, Erdos23Certificate89H8Core.score189_6, Erdos23Certificate89H8Core.score189_7, Erdos23Certificate89H8Core.score189_8, Erdos23Certificate89H8Core.score189_9, Erdos23Certificate89H8Core.score189_10, Erdos23Certificate89H8Core.score189_11, Erdos23Certificate89H8Core.score189_12, Erdos23Certificate89H8Core.score189_13, Erdos23Certificate89H8Core.score189_14, Erdos23Certificate89H8Core.score189_15, Erdos23Certificate89H8Core.score189_16, Erdos23Certificate89H8Core.score189_17, Erdos23Certificate89H8Core.score189_18, Erdos23Certificate89H8Core.score189_19, Erdos23Certificate89H8Core.score189_20, Erdos23Certificate89H8Core.score189_21, Erdos23Certificate89H8Core.score189_22, Erdos23Certificate89H8Core.score189_23, Erdos23Certificate89H8Core.score189_24, Erdos23Certificate89H8Core.score189_25, Erdos23Certificate89H8Core.score189_26, Erdos23Certificate89H8Core.score189_27]
  decide +kernel

end Erdos23Certificate89H8
