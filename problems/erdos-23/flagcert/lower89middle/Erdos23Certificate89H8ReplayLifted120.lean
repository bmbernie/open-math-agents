import Erdos23Certificate89H7SmallLookup120
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B120 : Matrix 8 := fromRows 8 #[102, 9, 17, 18, 12, 129, 1, 32]

def tags120_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK120_2 : checkFootprintTags B120 2 tags120_2 = true := by decide +kernel
theorem labelsOK120_2 : checkTagLabels models2 tags120_2 = true := by decide +kernel

def tags120_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (1, [0, 5, 4]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (3, [5, 0, 7]), (1, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (1, [5, 7, 1]), (0, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (1, [5, 7, 3]), (0, [3, 6, 7]), (0, [4, 5, 6]), (1, [5, 7, 4]), (0, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK120_3 : checkFootprintTags B120 3 tags120_3 = true := by decide +kernel
theorem labelsOK120_3 : checkTagLabels models3 tags120_3 = true := by decide +kernel

def tags120_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (13, [0, 1, 3, 6]), (3, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (3, [0, 1, 6, 4]), (1, [0, 1, 4, 7]), (11, [0, 1, 5, 6]), (13, [0, 5, 7, 1]), (3, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (3, [0, 2, 6, 3]), (1, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (13, [0, 5, 7, 2]), (3, [0, 2, 6, 7]), (12, [0, 3, 4, 5]), (12, [0, 3, 4, 6]), (1, [3, 4, 0, 7]), (3, [0, 5, 6, 3]), (3, [5, 0, 7, 3]), (1, [0, 6, 3, 7]), (3, [0, 5, 6, 4]), (3, [5, 0, 7, 4]), (1, [0, 6, 4, 7]), (13, [0, 5, 7, 6]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (0, [1, 2, 5, 6]), (1, [5, 7, 1, 2]), (0, [1, 2, 6, 7]), (3, [3, 1, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (1, [1, 3, 5, 6]), (12, [1, 5, 7, 3]), (1, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (1, [5, 7, 1, 4]), (0, [1, 4, 6, 7]), (1, [5, 7, 1, 6]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (0, [2, 3, 5, 6]), (1, [5, 7, 2, 3]), (0, [2, 3, 6, 7]), (1, [2, 4, 5, 6]), (12, [2, 5, 7, 4]), (1, [2, 4, 6, 7]), (1, [5, 7, 2, 6]), (1, [3, 4, 5, 6]), (12, [3, 5, 7, 4]), (1, [3, 4, 6, 7]), (1, [5, 7, 3, 6]), (1, [5, 7, 4, 6])]
theorem tagsOK120_4 : checkFootprintTags B120 4 tags120_4 = true := by decide +kernel
theorem labelsOK120_4 : checkTagLabels models4 tags120_4 = true := by decide +kernel

def tags120_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [0, 3, 4, 2, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (1101, [0, 1, 3, 2, 5, 6]), (1187, [0, 1, 5, 7, 3, 2]), (77, [0, 1, 3, 2, 6, 7]), (1101, [0, 2, 4, 1, 5, 6]), (1187, [0, 2, 5, 7, 4, 1]), (77, [0, 2, 4, 1, 6, 7]), (1101, [0, 5, 7, 1, 2, 6]), (1110, [0, 3, 1, 4, 5, 6]), (1196, [3, 5, 0, 1, 7, 4]), (86, [0, 3, 1, 4, 6, 7]), (1187, [0, 1, 5, 7, 3, 6]), (77, [0, 5, 7, 1, 6, 4]), (1110, [0, 4, 2, 3, 5, 6]), (1196, [4, 5, 0, 2, 7, 3]), (86, [0, 4, 2, 3, 6, 7]), (77, [0, 5, 7, 2, 6, 3]), (1187, [0, 2, 5, 7, 4, 6]), (1185, [0, 5, 3, 4, 7, 6]), (13, [3, 4, 2, 1, 5, 6]), (1185, [3, 4, 5, 7, 2, 1]), (13, [3, 4, 2, 1, 6, 7]), (12, [1, 5, 7, 3, 2, 6]), (12, [2, 5, 7, 4, 1, 6]), (76, [3, 5, 7, 1, 4, 6]), (76, [4, 5, 7, 2, 3, 6])]
theorem tagsOK120_6 : checkFootprintTags B120 6 tags120_6 = true := by decide +kernel
theorem labelsOK120_6 : checkTagLabels models6 tags120_6 = true := by decide +kernel


theorem score120_0 : Erdos23Certificate89H8.block0 B120 = (3947430764153479680000000000000) := by decide +kernel


theorem score120_1 : fastTagged1 B120 tags120_4 + 0 = (-6274120343339143216291314510720) := by decide +kernel


theorem score120_2 : Erdos23Certificate89H8.independentPairScore B120 + (tg3 B120 tags120_6 + 0) = (0) := by decide +kernel


theorem score120_3 : fastTagged4 B120 tags120_4 + 0 = (2141907465384000241608774065280) := by decide +kernel


theorem score120_4 : taggedBlock4 B120 tags120_6 = (0) := by decide +kernel


theorem score120_5 : Erdos23Certificate89H8.block5 B120 = (-9508769758414080000000000000) := by decide +kernel


theorem score120_6 : taggedBlock6 B120 tags120_6 = (-23599763431222813427177367552000) := by decide +kernel


theorem score120_7 : taggedBlock7 B120 tags120_6 = (0) := by decide +kernel


theorem score120_8 : fastTagged15 B120 tags120_4 + 0 = (0) := by decide +kernel


theorem score120_9 : taggedBlock9 B120 tags120_6 = (3629468068731844416000000000000) := by decide +kernel


theorem score120_10 : fastTagged21 B120 tags120_4 + 0 = (1128470706395110081860516253440) := by decide +kernel


theorem score120_11 : taggedBlock11 B120 tags120_6 = (0) := by decide +kernel


theorem score120_12 : taggedBlock12 B120 tags120_6 = (2044016588737481227961990976000) := by decide +kernel


theorem score120_13 : memoGram29 B120 tags120_3 + 0 = (-2676074254386354095433851260800) := by
  have symm : Symmetric B120 := by
    change ∀ a b : Fin 8, B120 a b = B120 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B120 tags120_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B120 symm tags120_3 tagsOK120_3 labelsOK120_3,
    ← Erdos23Certificate89H8.coreBlock13 B120 symm]
  have same : B120 = Erdos23Enumeration.matrix 8 0x4008713 := packedMatrix_eq 8 0x4008713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_120


theorem score120_14 : fusedGram30 B120 tags120_4 + 0 = (353600610778630932344520963840) := by decide +kernel


theorem score120_15 : fastTagged31 B120 tags120_4 + 0 = (4103656420818925867160812289280) := by decide +kernel


theorem score120_16 : taggedBlock16 B120 tags120_6 = (4670809814948291696214441216000) := by decide +kernel


theorem score120_17 : memoGram37 B120 tags120_3 + 0 = (8260931934540746061486346137600) := by
  have symm : Symmetric B120 := by
    change ∀ a b : Fin 8, B120 a b = B120 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B120 tags120_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B120 symm tags120_3 tagsOK120_3 labelsOK120_3,
    ← Erdos23Certificate89H8.coreBlock17 B120 symm]
  have same : B120 = Erdos23Enumeration.matrix 8 0x4008713 := packedMatrix_eq 8 0x4008713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_120


theorem score120_18 : taggedBlock18 B120 tags120_6 = (4173792310902392640000000000000) := by decide +kernel


theorem score120_19 : fastTagged43 B120 tags120_4 + 0 = (-70142999646275782466427855360) := by decide +kernel


theorem score120_20 : taggedBlock20 B120 tags120_6 = (-11900753617641799680000000000000) := by decide +kernel


theorem score120_21 : memoGram48 B120 tags120_3 + 0 = (-273391195152805038837865814400) := by
  have symm : Symmetric B120 := by
    change ∀ a b : Fin 8, B120 a b = B120 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B120 tags120_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B120 symm tags120_3 tagsOK120_3 labelsOK120_3,
    ← Erdos23Certificate89H8.coreBlock21 B120 symm]
  have same : B120 = Erdos23Enumeration.matrix 8 0x4008713 := packedMatrix_eq 8 0x4008713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_120


theorem score120_22 : quadFast49 B120 tags120_2 + 0 = (-1083224568703419315225670464000) := by
  have symm : Symmetric B120 := by
    change ∀ a b : Fin 8, B120 a b = B120 b a
    decide +kernel
  rw [quadFast_eq49 B120 symm tags120_2 tagsOK120_2]
  change taggedBlock22 B120 tags120_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B120 symm tags120_2 tagsOK120_2 labelsOK120_2,
    ← Erdos23Certificate89H8.coreBlock22 B120 symm]
  have same : B120 = Erdos23Enumeration.matrix 8 0x4008713 := packedMatrix_eq 8 0x4008713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_120


theorem score120_23 : taggedBlock23 B120 tags120_6 = (0) := by decide +kernel


theorem score120_24 : memoGram51 B120 tags120_2 + 0 = (-2367481238796149462001517286400) := by
  have symm : Symmetric B120 := by
    change ∀ a b : Fin 8, B120 a b = B120 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B120 tags120_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B120 symm tags120_2 tagsOK120_2 labelsOK120_2,
    ← Erdos23Certificate89H8.coreBlock24 B120 symm]
  have same : B120 = Erdos23Enumeration.matrix 8 0x4008713 := packedMatrix_eq 8 0x4008713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_120


theorem score120_25 : Erdos23Certificate89H8.block25 B120 = (13526037153793245312000000000000) := by decide +kernel


theorem score120_26 : taggedBlock26 B120 tags120_6 = (0) := by decide +kernel


theorem score120_27 : Erdos23Certificate89H8.compressedBlock27 B120 = (163253446222648320000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked120 : score (Erdos23Enumeration.matrix 8 0x4008713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B120 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B120 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B120 x y = Erdos23Certificate89H8Core.B120 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B120 symmetric Erdos23Certificate89H8Core.tags120_2  Erdos23Certificate89H8Core.tags120_3  Erdos23Certificate89H8Core.tags120_4  Erdos23Certificate89H8Core.tags120_6
    Erdos23Certificate89H8Core.tagsOK120_2 Erdos23Certificate89H8Core.labelsOK120_2 Erdos23Certificate89H8Core.tagsOK120_3 Erdos23Certificate89H8Core.labelsOK120_3 Erdos23Certificate89H8Core.tagsOK120_4 Erdos23Certificate89H8Core.labelsOK120_4 Erdos23Certificate89H8Core.tagsOK120_6 Erdos23Certificate89H8Core.labelsOK120_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score120_0, Erdos23Certificate89H8Core.score120_1, Erdos23Certificate89H8Core.score120_2, Erdos23Certificate89H8Core.score120_3, Erdos23Certificate89H8Core.score120_4, Erdos23Certificate89H8Core.score120_5, Erdos23Certificate89H8Core.score120_6, Erdos23Certificate89H8Core.score120_7, Erdos23Certificate89H8Core.score120_8, Erdos23Certificate89H8Core.score120_9, Erdos23Certificate89H8Core.score120_10, Erdos23Certificate89H8Core.score120_11, Erdos23Certificate89H8Core.score120_12, Erdos23Certificate89H8Core.score120_13, Erdos23Certificate89H8Core.score120_14, Erdos23Certificate89H8Core.score120_15, Erdos23Certificate89H8Core.score120_16, Erdos23Certificate89H8Core.score120_17, Erdos23Certificate89H8Core.score120_18, Erdos23Certificate89H8Core.score120_19, Erdos23Certificate89H8Core.score120_20, Erdos23Certificate89H8Core.score120_21, Erdos23Certificate89H8Core.score120_22, Erdos23Certificate89H8Core.score120_23, Erdos23Certificate89H8Core.score120_24, Erdos23Certificate89H8Core.score120_25, Erdos23Certificate89H8Core.score120_26, Erdos23Certificate89H8Core.score120_27]
  decide +kernel

end Erdos23Certificate89H8
