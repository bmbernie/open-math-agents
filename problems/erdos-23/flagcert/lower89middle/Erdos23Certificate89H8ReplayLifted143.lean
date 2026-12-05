import Erdos23Certificate89H7SmallLookup143
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B143 : Matrix 8 := fromRows 8 #[6, 41, 49, 18, 12, 6, 0, 0]

def tags143_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK143_2 : checkFootprintTags B143 2 tags143_2 = true := by decide +kernel
theorem labelsOK143_2 : checkTagLabels models2 tags143_2 = true := by decide +kernel

def tags143_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (0, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK143_3 : checkFootprintTags B143 3 tags143_3 = true := by decide +kernel
theorem labelsOK143_3 : checkTagLabels models3 tags143_3 = true := by decide +kernel

def tags143_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [2, 0, 5, 6]), (3, [2, 0, 5, 7]), (1, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (3, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (1, [1, 5, 4, 6]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (1, [2, 5, 3, 6]), (1, [2, 5, 3, 7]), (0, [2, 3, 6, 7]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK143_4 : checkFootprintTags B143 4 tags143_4 = true := by decide +kernel
theorem labelsOK143_4 : checkTagLabels models4 tags143_4 = true := by decide +kernel

def tags143_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (236, [0, 3, 4, 2, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (94, [1, 2, 0, 5, 3, 6]), (94, [1, 2, 0, 5, 3, 7]), (13, [0, 1, 3, 2, 6, 7]), (94, [2, 1, 0, 5, 4, 6]), (94, [2, 1, 0, 5, 4, 7]), (13, [0, 2, 4, 1, 6, 7]), (30, [0, 5, 1, 2, 6, 7]), (77, [1, 3, 4, 0, 5, 6]), (77, [1, 3, 4, 0, 5, 7]), (13, [1, 3, 4, 0, 6, 7]), (11, [1, 0, 3, 5, 6, 7]), (3, [1, 0, 5, 4, 6, 7]), (77, [2, 4, 3, 0, 5, 6]), (77, [2, 4, 3, 0, 5, 7]), (13, [2, 4, 3, 0, 6, 7]), (3, [2, 0, 5, 3, 6, 7]), (11, [2, 0, 4, 5, 6, 7]), (1, [3, 4, 0, 5, 6, 7]), (236, [1, 2, 4, 3, 5, 6]), (236, [1, 2, 4, 3, 5, 7]), (13, [3, 4, 2, 1, 6, 7]), (13, [1, 5, 2, 3, 6, 7]), (13, [2, 5, 1, 4, 6, 7]), (13, [1, 3, 4, 5, 6, 7]), (13, [2, 4, 3, 5, 6, 7])]
theorem tagsOK143_6 : checkFootprintTags B143 6 tags143_6 = true := by decide +kernel
theorem labelsOK143_6 : checkTagLabels models6 tags143_6 = true := by decide +kernel


theorem score143_0 : Erdos23Certificate89H8.block0 B143 = (16819487603784391680000000000000) := by decide +kernel


theorem score143_1 : fastTagged1 B143 tags143_4 + 0 = (0) := by decide +kernel


theorem score143_2 : Erdos23Certificate89H8.independentPairScore B143 + (tg3 B143 tags143_6 + 0) = (0) := by decide +kernel


theorem score143_3 : fastTagged4 B143 tags143_4 + 0 = (4405816255102965399443616925440) := by decide +kernel


theorem score143_4 : taggedBlock4 B143 tags143_6 = (0) := by decide +kernel


theorem score143_5 : Erdos23Certificate89H8.block5 B143 = (1064982212942376960000000000000) := by decide +kernel


theorem score143_6 : taggedBlock6 B143 tags143_6 = (-22653293938900289280000000000000) := by decide +kernel


theorem score143_7 : taggedBlock7 B143 tags143_6 = (0) := by decide +kernel


theorem score143_8 : fastTagged15 B143 tags143_4 + 0 = (-14027462266782113884749545879040) := by decide +kernel


theorem score143_9 : taggedBlock9 B143 tags143_6 = (-13702113743430841344000000000000) := by decide +kernel


theorem score143_10 : fastTagged21 B143 tags143_4 + 0 = (13540897440832061213188981896960) := by decide +kernel


theorem score143_11 : taggedBlock11 B143 tags143_6 = (-27173090033326702080000000000000) := by decide +kernel


theorem score143_12 : taggedBlock12 B143 tags143_6 = (0) := by decide +kernel


theorem score143_13 : memoGram29 B143 tags143_3 + 0 = (-2775866481281875936686909408000) := by
  have symm : Symmetric B143 := by
    change ∀ a b : Fin 8, B143 a b = B143 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B143 tags143_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B143 symm tags143_3 tagsOK143_3 labelsOK143_3,
    ← Erdos23Certificate89H8.coreBlock13 B143 symm]
  have same : B143 = Erdos23Enumeration.matrix 8 0x1b13 := packedMatrix_eq 8 0x1b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_143


theorem score143_14 : fusedGram30 B143 tags143_4 + 0 = (2401193600214900529165272794880) := by decide +kernel


theorem score143_15 : fastTagged31 B143 tags143_4 + 0 = (5463685674776072125404319503360) := by decide +kernel


theorem score143_16 : taggedBlock16 B143 tags143_6 = (5478694871915865600000000000000) := by decide +kernel


theorem score143_17 : memoGram37 B143 tags143_3 + 0 = (27923858528548193715025882483200) := by
  have symm : Symmetric B143 := by
    change ∀ a b : Fin 8, B143 a b = B143 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B143 tags143_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B143 symm tags143_3 tagsOK143_3 labelsOK143_3,
    ← Erdos23Certificate89H8.coreBlock17 B143 symm]
  have same : B143 = Erdos23Enumeration.matrix 8 0x1b13 := packedMatrix_eq 8 0x1b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_143


theorem score143_18 : taggedBlock18 B143 tags143_6 = (0) := by decide +kernel


theorem score143_19 : fastTagged43 B143 tags143_4 + 0 = (24365630606454989592040618053120) := by decide +kernel


theorem score143_20 : taggedBlock20 B143 tags143_6 = (-45179804281021724160000000000000) := by decide +kernel


theorem score143_21 : memoGram48 B143 tags143_3 + 0 = (9562211890977525496065444480000) := by
  have symm : Symmetric B143 := by
    change ∀ a b : Fin 8, B143 a b = B143 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B143 tags143_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B143 symm tags143_3 tagsOK143_3 labelsOK143_3,
    ← Erdos23Certificate89H8.coreBlock21 B143 symm]
  have same : B143 = Erdos23Enumeration.matrix 8 0x1b13 := packedMatrix_eq 8 0x1b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_143


theorem score143_22 : quadFast49 B143 tags143_2 + 0 = (2323253821083605845735918464000) := by
  have symm : Symmetric B143 := by
    change ∀ a b : Fin 8, B143 a b = B143 b a
    decide +kernel
  rw [quadFast_eq49 B143 symm tags143_2 tagsOK143_2]
  change taggedBlock22 B143 tags143_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B143 symm tags143_2 tagsOK143_2 labelsOK143_2,
    ← Erdos23Certificate89H8.coreBlock22 B143 symm]
  have same : B143 = Erdos23Enumeration.matrix 8 0x1b13 := packedMatrix_eq 8 0x1b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_143


theorem score143_23 : taggedBlock23 B143 tags143_6 = (0) := by decide +kernel


theorem score143_24 : memoGram51 B143 tags143_2 + 0 = (-1480636577071963360147837939200) := by
  have symm : Symmetric B143 := by
    change ∀ a b : Fin 8, B143 a b = B143 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B143 tags143_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B143 symm tags143_2 tagsOK143_2 labelsOK143_2,
    ← Erdos23Certificate89H8.coreBlock24 B143 symm]
  have same : B143 = Erdos23Enumeration.matrix 8 0x1b13 := packedMatrix_eq 8 0x1b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_143


theorem score143_25 : Erdos23Certificate89H8.block25 B143 = (6193222179688051200000000000000) := by decide +kernel


theorem score143_26 : taggedBlock26 B143 tags143_6 = (0) := by decide +kernel


theorem score143_27 : Erdos23Certificate89H8.compressedBlock27 B143 = (7328483201215249920000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked143 : score (Erdos23Enumeration.matrix 8 0x1b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B143 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B143 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B143 x y = Erdos23Certificate89H8Core.B143 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B143 symmetric Erdos23Certificate89H8Core.tags143_2  Erdos23Certificate89H8Core.tags143_3  Erdos23Certificate89H8Core.tags143_4  Erdos23Certificate89H8Core.tags143_6
    Erdos23Certificate89H8Core.tagsOK143_2 Erdos23Certificate89H8Core.labelsOK143_2 Erdos23Certificate89H8Core.tagsOK143_3 Erdos23Certificate89H8Core.labelsOK143_3 Erdos23Certificate89H8Core.tagsOK143_4 Erdos23Certificate89H8Core.labelsOK143_4 Erdos23Certificate89H8Core.tagsOK143_6 Erdos23Certificate89H8Core.labelsOK143_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score143_0, Erdos23Certificate89H8Core.score143_1, Erdos23Certificate89H8Core.score143_2, Erdos23Certificate89H8Core.score143_3, Erdos23Certificate89H8Core.score143_4, Erdos23Certificate89H8Core.score143_5, Erdos23Certificate89H8Core.score143_6, Erdos23Certificate89H8Core.score143_7, Erdos23Certificate89H8Core.score143_8, Erdos23Certificate89H8Core.score143_9, Erdos23Certificate89H8Core.score143_10, Erdos23Certificate89H8Core.score143_11, Erdos23Certificate89H8Core.score143_12, Erdos23Certificate89H8Core.score143_13, Erdos23Certificate89H8Core.score143_14, Erdos23Certificate89H8Core.score143_15, Erdos23Certificate89H8Core.score143_16, Erdos23Certificate89H8Core.score143_17, Erdos23Certificate89H8Core.score143_18, Erdos23Certificate89H8Core.score143_19, Erdos23Certificate89H8Core.score143_20, Erdos23Certificate89H8Core.score143_21, Erdos23Certificate89H8Core.score143_22, Erdos23Certificate89H8Core.score143_23, Erdos23Certificate89H8Core.score143_24, Erdos23Certificate89H8Core.score143_25, Erdos23Certificate89H8Core.score143_26, Erdos23Certificate89H8Core.score143_27]
  decide +kernel

end Erdos23Certificate89H8
