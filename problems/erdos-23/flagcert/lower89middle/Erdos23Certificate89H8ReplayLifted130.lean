import Erdos23Certificate89H7SmallLookup130
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B130 : Matrix 8 := fromRows 8 #[38, 9, 17, 18, 12, 65, 32, 0]

def tags130_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK130_2 : checkFootprintTags B130 2 tags130_2 = true := by decide +kernel
theorem labelsOK130_2 : checkTagLabels models2 tags130_2 = true := by decide +kernel

def tags130_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (3, [5, 0, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [5, 6, 1]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [5, 6, 2]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [5, 6, 4]), (0, [4, 5, 7]), (0, [4, 6, 7]), (1, [5, 6, 7])]
theorem tagsOK130_3 : checkFootprintTags B130 3 tags130_3 = true := by decide +kernel
theorem labelsOK130_3 : checkTagLabels models3 tags130_3 = true := by decide +kernel

def tags130_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (13, [0, 5, 6, 1]), (3, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 5, 6, 2]), (3, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (12, [0, 3, 4, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (3, [5, 0, 6, 3]), (1, [0, 5, 3, 7]), (0, [0, 3, 6, 7]), (3, [5, 0, 6, 4]), (1, [0, 5, 4, 7]), (0, [0, 4, 6, 7]), (3, [5, 0, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (1, [5, 6, 1, 2]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (3, [3, 1, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (12, [1, 5, 6, 3]), (1, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (1, [5, 6, 1, 4]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (1, [5, 6, 1, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (1, [5, 6, 2, 3]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (12, [2, 5, 6, 4]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [5, 6, 2, 7]), (12, [3, 5, 6, 4]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (1, [5, 6, 3, 7]), (1, [5, 6, 4, 7])]
theorem tagsOK130_4 : checkFootprintTags B130 4 tags130_4 = true := by decide +kernel
theorem labelsOK130_4 : checkTagLabels models4 tags130_4 = true := by decide +kernel

def tags130_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (236, [0, 3, 4, 2, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (1187, [0, 1, 5, 6, 3, 2]), (77, [0, 1, 3, 2, 5, 7]), (13, [0, 1, 3, 2, 6, 7]), (1187, [0, 2, 5, 6, 4, 1]), (77, [0, 2, 4, 1, 5, 7]), (13, [0, 2, 4, 1, 6, 7]), (77, [0, 5, 6, 1, 2, 7]), (1196, [3, 5, 0, 1, 6, 4]), (86, [0, 3, 1, 4, 5, 7]), (13, [1, 3, 4, 0, 6, 7]), (86, [1, 5, 0, 6, 3, 7]), (13, [0, 5, 6, 1, 4, 7]), (1196, [4, 5, 0, 2, 6, 3]), (86, [0, 4, 2, 3, 5, 7]), (13, [2, 4, 3, 0, 6, 7]), (13, [0, 5, 6, 2, 3, 7]), (86, [2, 5, 0, 6, 4, 7]), (76, [5, 3, 4, 0, 6, 7]), (1185, [3, 4, 5, 6, 2, 1]), (13, [3, 4, 2, 1, 5, 7]), (13, [3, 4, 2, 1, 6, 7]), (12, [1, 5, 6, 3, 2, 7]), (12, [2, 5, 6, 4, 1, 7]), (76, [3, 5, 6, 1, 4, 7]), (76, [4, 5, 6, 2, 3, 7])]
theorem tagsOK130_6 : checkFootprintTags B130 6 tags130_6 = true := by decide +kernel
theorem labelsOK130_6 : checkTagLabels models6 tags130_6 = true := by decide +kernel


theorem score130_0 : Erdos23Certificate89H8.block0 B130 = (16819487603784391680000000000000) := by decide +kernel


theorem score130_1 : fastTagged1 B130 tags130_4 + 0 = (7217229923805613391737729499520) := by decide +kernel


theorem score130_2 : Erdos23Certificate89H8.independentPairScore B130 + (tg3 B130 tags130_6 + 0) = (0) := by decide +kernel


theorem score130_3 : fastTagged4 B130 tags130_4 + 0 = (2144998222427108152449883728960) := by decide +kernel


theorem score130_4 : taggedBlock4 B130 tags130_6 = (0) := by decide +kernel


theorem score130_5 : Erdos23Certificate89H8.block5 B130 = (266245553235594240000000000000) := by decide +kernel


theorem score130_6 : taggedBlock6 B130 tags130_6 = (-25333285996800996110171041536000) := by decide +kernel


theorem score130_7 : taggedBlock7 B130 tags130_6 = (0) := by decide +kernel


theorem score130_8 : fastTagged15 B130 tags130_4 + 0 = (0) := by decide +kernel


theorem score130_9 : taggedBlock9 B130 tags130_6 = (-4010757996822325056000000000000) := by decide +kernel


theorem score130_10 : fastTagged21 B130 tags130_4 + 0 = (-5948920318142252889987866634240) := by decide +kernel


theorem score130_11 : taggedBlock11 B130 tags130_6 = (0) := by decide +kernel


theorem score130_12 : taggedBlock12 B130 tags130_6 = (3298498626172599104084387712000) := by decide +kernel


theorem score130_13 : memoGram29 B130 tags130_3 + 0 = (-191970788028794305446141072000) := by
  have symm : Symmetric B130 := by
    change ∀ a b : Fin 8, B130 a b = B130 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B130 tags130_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B130 symm tags130_3 tagsOK130_3 labelsOK130_3,
    ← Erdos23Certificate89H8.coreBlock13 B130 symm]
  have same : B130 = Erdos23Enumeration.matrix 8 0x100713 := packedMatrix_eq 8 0x100713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_130


theorem score130_14 : fusedGram30 B130 tags130_4 + 0 = (5683322488735774707541033363200) := by decide +kernel


theorem score130_15 : fastTagged31 B130 tags130_4 + 0 = (-1569117238969765766713673472000) := by decide +kernel


theorem score130_16 : taggedBlock16 B130 tags130_6 = (-6516712027753333500091092480000) := by decide +kernel


theorem score130_17 : memoGram37 B130 tags130_3 + 0 = (5511388804434169818616687478400) := by
  have symm : Symmetric B130 := by
    change ∀ a b : Fin 8, B130 a b = B130 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B130 tags130_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B130 symm tags130_3 tagsOK130_3 labelsOK130_3,
    ← Erdos23Certificate89H8.coreBlock17 B130 symm]
  have same : B130 = Erdos23Enumeration.matrix 8 0x100713 := packedMatrix_eq 8 0x100713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_130


theorem score130_18 : taggedBlock18 B130 tags130_6 = (-6441487158010101120000000000000) := by decide +kernel


theorem score130_19 : fastTagged43 B130 tags130_4 + 0 = (7220350286695825297114509262080) := by decide +kernel


theorem score130_20 : taggedBlock20 B130 tags130_6 = (1888429934799112320000000000000) := by decide +kernel


theorem score130_21 : memoGram48 B130 tags130_3 + 0 = (-2804179093982139855056888736000) := by
  have symm : Symmetric B130 := by
    change ∀ a b : Fin 8, B130 a b = B130 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B130 tags130_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B130 symm tags130_3 tagsOK130_3 labelsOK130_3,
    ← Erdos23Certificate89H8.coreBlock21 B130 symm]
  have same : B130 = Erdos23Enumeration.matrix 8 0x100713 := packedMatrix_eq 8 0x100713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_130


theorem score130_22 : quadFast49 B130 tags130_2 + 0 = (3549193976543258335990908672000) := by
  have symm : Symmetric B130 := by
    change ∀ a b : Fin 8, B130 a b = B130 b a
    decide +kernel
  rw [quadFast_eq49 B130 symm tags130_2 tagsOK130_2]
  change taggedBlock22 B130 tags130_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B130 symm tags130_2 tagsOK130_2 labelsOK130_2,
    ← Erdos23Certificate89H8.coreBlock22 B130 symm]
  have same : B130 = Erdos23Enumeration.matrix 8 0x100713 := packedMatrix_eq 8 0x100713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_130


theorem score130_23 : taggedBlock23 B130 tags130_6 = (0) := by decide +kernel


theorem score130_24 : memoGram51 B130 tags130_2 + 0 = (-2578834583367783357311043148800) := by
  have symm : Symmetric B130 := by
    change ∀ a b : Fin 8, B130 a b = B130 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B130 tags130_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B130 symm tags130_2 tagsOK130_2 labelsOK130_2,
    ← Erdos23Certificate89H8.coreBlock24 B130 symm]
  have same : B130 = Erdos23Enumeration.matrix 8 0x100713 := packedMatrix_eq 8 0x100713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_130


theorem score130_25 : Erdos23Certificate89H8.block25 B130 = (761805067533979392000000000000) := by decide +kernel


theorem score130_26 : taggedBlock26 B130 tags130_6 = (0) := by decide +kernel


theorem score130_27 : Erdos23Certificate89H8.compressedBlock27 B130 = (902482033459849920000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked130 : score (Erdos23Enumeration.matrix 8 0x100713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B130 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B130 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B130 x y = Erdos23Certificate89H8Core.B130 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B130 symmetric Erdos23Certificate89H8Core.tags130_2  Erdos23Certificate89H8Core.tags130_3  Erdos23Certificate89H8Core.tags130_4  Erdos23Certificate89H8Core.tags130_6
    Erdos23Certificate89H8Core.tagsOK130_2 Erdos23Certificate89H8Core.labelsOK130_2 Erdos23Certificate89H8Core.tagsOK130_3 Erdos23Certificate89H8Core.labelsOK130_3 Erdos23Certificate89H8Core.tagsOK130_4 Erdos23Certificate89H8Core.labelsOK130_4 Erdos23Certificate89H8Core.tagsOK130_6 Erdos23Certificate89H8Core.labelsOK130_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score130_0, Erdos23Certificate89H8Core.score130_1, Erdos23Certificate89H8Core.score130_2, Erdos23Certificate89H8Core.score130_3, Erdos23Certificate89H8Core.score130_4, Erdos23Certificate89H8Core.score130_5, Erdos23Certificate89H8Core.score130_6, Erdos23Certificate89H8Core.score130_7, Erdos23Certificate89H8Core.score130_8, Erdos23Certificate89H8Core.score130_9, Erdos23Certificate89H8Core.score130_10, Erdos23Certificate89H8Core.score130_11, Erdos23Certificate89H8Core.score130_12, Erdos23Certificate89H8Core.score130_13, Erdos23Certificate89H8Core.score130_14, Erdos23Certificate89H8Core.score130_15, Erdos23Certificate89H8Core.score130_16, Erdos23Certificate89H8Core.score130_17, Erdos23Certificate89H8Core.score130_18, Erdos23Certificate89H8Core.score130_19, Erdos23Certificate89H8Core.score130_20, Erdos23Certificate89H8Core.score130_21, Erdos23Certificate89H8Core.score130_22, Erdos23Certificate89H8Core.score130_23, Erdos23Certificate89H8Core.score130_24, Erdos23Certificate89H8Core.score130_25, Erdos23Certificate89H8Core.score130_26, Erdos23Certificate89H8Core.score130_27]
  decide +kernel

end Erdos23Certificate89H8
