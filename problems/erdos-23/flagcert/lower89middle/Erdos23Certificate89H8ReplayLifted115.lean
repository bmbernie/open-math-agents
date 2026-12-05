import Erdos23Certificate89H7SmallLookup115
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B115 : Matrix 8 := fromRows 8 #[38, 9, 17, 18, 12, 1, 0, 0]

def tags115_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK115_2 : checkFootprintTags B115 2 tags115_2 = true := by decide +kernel
theorem labelsOK115_2 : checkTagLabels models2 tags115_2 = true := by decide +kernel

def tags115_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK115_3 : checkFootprintTags B115 3 tags115_3 = true := by decide +kernel
theorem labelsOK115_3 : checkTagLabels models3 tags115_3 = true := by decide +kernel

def tags115_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (3, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (12, [0, 3, 4, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (1, [0, 5, 3, 6]), (1, [0, 5, 3, 7]), (0, [0, 3, 6, 7]), (1, [0, 5, 4, 6]), (1, [0, 5, 4, 7]), (0, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (3, [3, 1, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (1, [1, 3, 5, 6]), (1, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (1, [2, 4, 5, 6]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK115_4 : checkFootprintTags B115 4 tags115_4 = true := by decide +kernel
theorem labelsOK115_4 : checkTagLabels models4 tags115_4 = true := by decide +kernel

def tags115_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (236, [0, 3, 4, 2, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (77, [0, 1, 3, 2, 5, 6]), (77, [0, 1, 3, 2, 5, 7]), (13, [0, 1, 3, 2, 6, 7]), (77, [0, 2, 4, 1, 5, 6]), (77, [0, 2, 4, 1, 5, 7]), (13, [0, 2, 4, 1, 6, 7]), (11, [0, 1, 2, 5, 6, 7]), (86, [0, 3, 1, 4, 5, 6]), (86, [0, 3, 1, 4, 5, 7]), (13, [1, 3, 4, 0, 6, 7]), (13, [0, 1, 3, 5, 6, 7]), (3, [0, 1, 5, 4, 6, 7]), (86, [0, 4, 2, 3, 5, 6]), (86, [0, 4, 2, 3, 5, 7]), (13, [2, 4, 3, 0, 6, 7]), (3, [0, 2, 5, 3, 6, 7]), (13, [0, 2, 4, 5, 6, 7]), (12, [0, 3, 4, 5, 6, 7]), (13, [3, 4, 2, 1, 5, 6]), (13, [3, 4, 2, 1, 5, 7]), (13, [3, 4, 2, 1, 6, 7]), (1, [1, 3, 2, 5, 6, 7]), (1, [2, 4, 1, 5, 6, 7]), (3, [3, 1, 4, 5, 6, 7]), (3, [4, 2, 3, 5, 6, 7])]
theorem tagsOK115_6 : checkFootprintTags B115 6 tags115_6 = true := by decide +kernel
theorem labelsOK115_6 : checkTagLabels models6 tags115_6 = true := by decide +kernel


theorem score115_0 : Erdos23Certificate89H8.block0 B115 = (29691544443415303680000000000000) := by decide +kernel


theorem score115_1 : fastTagged1 B115 tags115_4 + 0 = (5049633666294442793924908675200) := by decide +kernel


theorem score115_2 : Erdos23Certificate89H8.independentPairScore B115 + (tg3 B115 tags115_6 + 0) = (0) := by decide +kernel


theorem score115_3 : fastTagged4 B115 tags115_4 + 0 = (3399603193257984082096331404800) := by decide +kernel


theorem score115_4 : taggedBlock4 B115 tags115_6 = (0) := by decide +kernel


theorem score115_5 : Erdos23Certificate89H8.block5 B115 = (532491106471188480000000000000) := by decide +kernel


theorem score115_6 : taggedBlock6 B115 tags115_6 = (-16576940233127606816479564800000) := by decide +kernel


theorem score115_7 : taggedBlock7 B115 tags115_6 = (0) := by decide +kernel


theorem score115_8 : fastTagged15 B115 tags115_4 + 0 = (0) := by decide +kernel


theorem score115_9 : taggedBlock9 B115 tags115_6 = (-4254992508950479296000000000000) := by decide +kernel


theorem score115_10 : fastTagged21 B115 tags115_4 + 0 = (-4224181064722074059256548501760) := by decide +kernel


theorem score115_11 : taggedBlock11 B115 tags115_6 = (-57407377837026792960000000000000) := by decide +kernel


theorem score115_12 : taggedBlock12 B115 tags115_6 = (0) := by decide +kernel


theorem score115_13 : memoGram29 B115 tags115_3 + 0 = (-1695618585097813028361640377600) := by
  have symm : Symmetric B115 := by
    change ∀ a b : Fin 8, B115 a b = B115 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B115 tags115_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B115 symm tags115_3 tagsOK115_3 labelsOK115_3,
    ← Erdos23Certificate89H8.coreBlock13 B115 symm]
  have same : B115 = Erdos23Enumeration.matrix 8 0x713 := packedMatrix_eq 8 0x713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_115


theorem score115_14 : fusedGram30 B115 tags115_4 + 0 = (52589702983146184433691537177600) := by decide +kernel


theorem score115_15 : fastTagged31 B115 tags115_4 + 0 = (5014926823993767314984416281600) := by decide +kernel


theorem score115_16 : taggedBlock16 B115 tags115_6 = (0) := by decide +kernel


theorem score115_17 : memoGram37 B115 tags115_3 + 0 = (14478621005036972712073591353600) := by
  have symm : Symmetric B115 := by
    change ∀ a b : Fin 8, B115 a b = B115 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B115 tags115_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B115 symm tags115_3 tagsOK115_3 labelsOK115_3,
    ← Erdos23Certificate89H8.coreBlock17 B115 symm]
  have same : B115 = Erdos23Enumeration.matrix 8 0x713 := packedMatrix_eq 8 0x713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_115


theorem score115_18 : taggedBlock18 B115 tags115_6 = (-3375026303140800000000000000000) := by decide +kernel


theorem score115_19 : fastTagged43 B115 tags115_4 + 0 = (-8619919385719903995697896683520) := by decide +kernel


theorem score115_20 : taggedBlock20 B115 tags115_6 = (-22067624157113525760000000000000) := by decide +kernel


theorem score115_21 : memoGram48 B115 tags115_3 + 0 = (3095057209107921331837310563200) := by
  have symm : Symmetric B115 := by
    change ∀ a b : Fin 8, B115 a b = B115 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B115 tags115_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B115 symm tags115_3 tagsOK115_3 labelsOK115_3,
    ← Erdos23Certificate89H8.coreBlock21 B115 symm]
  have same : B115 = Erdos23Enumeration.matrix 8 0x713 := packedMatrix_eq 8 0x713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_115


theorem score115_22 : quadFast49 B115 tags115_2 + 0 = (4197248624832285862689873408000) := by
  have symm : Symmetric B115 := by
    change ∀ a b : Fin 8, B115 a b = B115 b a
    decide +kernel
  rw [quadFast_eq49 B115 symm tags115_2 tagsOK115_2]
  change taggedBlock22 B115 tags115_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B115 symm tags115_2 tagsOK115_2 labelsOK115_2,
    ← Erdos23Certificate89H8.coreBlock22 B115 symm]
  have same : B115 = Erdos23Enumeration.matrix 8 0x713 := packedMatrix_eq 8 0x713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_115


theorem score115_23 : taggedBlock23 B115 tags115_6 = (0) := by decide +kernel


theorem score115_24 : memoGram51 B115 tags115_2 + 0 = (-1708392500530718277632704300800) := by
  have symm : Symmetric B115 := by
    change ∀ a b : Fin 8, B115 a b = B115 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B115 tags115_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B115 symm tags115_2 tagsOK115_2 labelsOK115_2,
    ← Erdos23Certificate89H8.coreBlock24 B115 symm]
  have same : B115 = Erdos23Enumeration.matrix 8 0x713 := packedMatrix_eq 8 0x713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_115


theorem score115_25 : Erdos23Certificate89H8.block25 B115 = (-3207808912981825152000000000000) := by decide +kernel


theorem score115_26 : taggedBlock26 B115 tags115_6 = (0) := by decide +kernel


theorem score115_27 : Erdos23Certificate89H8.compressedBlock27 B115 = (4965593046989097600000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked115 : score (Erdos23Enumeration.matrix 8 0x713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B115 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B115 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B115 x y = Erdos23Certificate89H8Core.B115 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B115 symmetric Erdos23Certificate89H8Core.tags115_2  Erdos23Certificate89H8Core.tags115_3  Erdos23Certificate89H8Core.tags115_4  Erdos23Certificate89H8Core.tags115_6
    Erdos23Certificate89H8Core.tagsOK115_2 Erdos23Certificate89H8Core.labelsOK115_2 Erdos23Certificate89H8Core.tagsOK115_3 Erdos23Certificate89H8Core.labelsOK115_3 Erdos23Certificate89H8Core.tagsOK115_4 Erdos23Certificate89H8Core.labelsOK115_4 Erdos23Certificate89H8Core.tagsOK115_6 Erdos23Certificate89H8Core.labelsOK115_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score115_0, Erdos23Certificate89H8Core.score115_1, Erdos23Certificate89H8Core.score115_2, Erdos23Certificate89H8Core.score115_3, Erdos23Certificate89H8Core.score115_4, Erdos23Certificate89H8Core.score115_5, Erdos23Certificate89H8Core.score115_6, Erdos23Certificate89H8Core.score115_7, Erdos23Certificate89H8Core.score115_8, Erdos23Certificate89H8Core.score115_9, Erdos23Certificate89H8Core.score115_10, Erdos23Certificate89H8Core.score115_11, Erdos23Certificate89H8Core.score115_12, Erdos23Certificate89H8Core.score115_13, Erdos23Certificate89H8Core.score115_14, Erdos23Certificate89H8Core.score115_15, Erdos23Certificate89H8Core.score115_16, Erdos23Certificate89H8Core.score115_17, Erdos23Certificate89H8Core.score115_18, Erdos23Certificate89H8Core.score115_19, Erdos23Certificate89H8Core.score115_20, Erdos23Certificate89H8Core.score115_21, Erdos23Certificate89H8Core.score115_22, Erdos23Certificate89H8Core.score115_23, Erdos23Certificate89H8Core.score115_24, Erdos23Certificate89H8Core.score115_25, Erdos23Certificate89H8Core.score115_26, Erdos23Certificate89H8Core.score115_27]
  decide +kernel

end Erdos23Certificate89H8
