import Erdos23Certificate89H7SmallLookup185
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B185 : Matrix 8 := fromRows 8 #[6, 41, 113, 82, 12, 6, 12, 0]

def tags185_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK185_2 : checkFootprintTags B185 2 tags185_2 = true := by decide +kernel
theorem labelsOK185_2 : checkTagLabels models2 tags185_2 = true := by decide +kernel

def tags185_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [3, 6, 0]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (1, [2, 6, 1]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (3, [6, 2, 3]), (0, [2, 3, 7]), (3, [2, 4, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (3, [2, 5, 6]), (1, [2, 5, 7]), (1, [2, 6, 7]), (1, [3, 4, 5]), (3, [3, 4, 6]), (1, [3, 4, 7]), (1, [3, 6, 5]), (0, [3, 5, 7]), (1, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK185_3 : checkFootprintTags B185 3 tags185_3 = true := by decide +kernel
theorem labelsOK185_3 : checkTagLabels models3 tags185_3 = true := by decide +kernel

def tags185_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (13, [0, 2, 6, 1]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [1, 3, 6, 0]), (3, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (13, [2, 6, 3, 0]), (1, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (11, [2, 0, 5, 6]), (3, [2, 0, 5, 7]), (3, [2, 0, 6, 7]), (1, [3, 4, 0, 5]), (3, [3, 4, 6, 0]), (1, [3, 4, 0, 7]), (1, [3, 6, 0, 5]), (0, [0, 3, 5, 7]), (1, [3, 6, 0, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (13, [3, 6, 2, 1]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (3, [2, 4, 6, 1]), (1, [2, 4, 1, 7]), (13, [2, 5, 1, 6]), (3, [5, 1, 2, 7]), (1, [2, 6, 1, 7]), (13, [1, 3, 4, 5]), (11, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (13, [1, 3, 6, 5]), (3, [1, 3, 5, 7]), (3, [3, 1, 6, 7]), (1, [1, 5, 4, 6]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (30, [2, 3, 4, 6]), (3, [4, 2, 3, 7]), (13, [2, 6, 3, 5]), (1, [2, 5, 3, 7]), (3, [6, 2, 3, 7]), (11, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (3, [2, 4, 6, 7]), (3, [2, 5, 6, 7]), (3, [3, 4, 6, 5]), (1, [3, 4, 5, 7]), (3, [3, 4, 6, 7]), (1, [3, 6, 5, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK185_4 : checkFootprintTags B185 4 tags185_4 = true := by decide +kernel
theorem labelsOK185_4 : checkTagLabels models4 tags185_4 = true := by decide +kernel

def tags185_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [2, 3, 1, 0, 4, 6]), (236, [0, 3, 4, 2, 1, 7]), (3308, [1, 2, 6, 3, 0, 5]), (94, [1, 2, 0, 5, 3, 7]), (236, [0, 3, 6, 2, 1, 7]), (1118, [2, 1, 0, 5, 4, 6]), (94, [2, 1, 0, 5, 4, 7]), (77, [2, 0, 1, 4, 6, 7]), (94, [2, 1, 0, 5, 6, 7]), (1109, [1, 3, 4, 6, 0, 5]), (77, [1, 3, 4, 0, 5, 7]), (77, [3, 1, 0, 4, 6, 7]), (77, [1, 3, 6, 0, 5, 7]), (3, [1, 0, 5, 4, 6, 7]), (1118, [2, 3, 4, 6, 0, 5]), (77, [2, 4, 3, 0, 5, 7]), (94, [2, 3, 4, 6, 0, 7]), (77, [2, 6, 3, 0, 5, 7]), (75, [2, 0, 4, 5, 6, 7]), (3, [3, 4, 6, 0, 5, 7]), (3308, [2, 3, 1, 5, 4, 6]), (236, [1, 2, 4, 3, 5, 7]), (94, [3, 2, 4, 6, 1, 7]), (236, [1, 2, 6, 3, 5, 7]), (77, [2, 5, 1, 4, 6, 7]), (77, [3, 1, 5, 4, 6, 7]), (94, [2, 3, 4, 6, 5, 7])]
theorem tagsOK185_6 : checkFootprintTags B185 6 tags185_6 = true := by decide +kernel
theorem labelsOK185_6 : checkTagLabels models6 tags185_6 = true := by decide +kernel


theorem score185_0 : Erdos23Certificate89H8.block0 B185 = (-8924626075477432320000000000000) := by decide +kernel


theorem score185_1 : fastTagged1 B185 tags185_4 + 0 = (0) := by decide +kernel


theorem score185_2 : Erdos23Certificate89H8.independentPairScore B185 + (tg3 B185 tags185_6 + 0) = (0) := by decide +kernel


theorem score185_3 : fastTagged4 B185 tags185_4 + 0 = (-2964179543909476781366208192000) := by decide +kernel


theorem score185_4 : taggedBlock4 B185 tags185_6 = (0) := by decide +kernel


theorem score185_5 : Erdos23Certificate89H8.block5 B185 = (2500806446462903040000000000000) := by decide +kernel


theorem score185_6 : taggedBlock6 B185 tags185_6 = (-41121261781357887360000000000000) := by decide +kernel


theorem score185_7 : taggedBlock7 B185 tags185_6 = (0) := by decide +kernel


theorem score185_8 : fastTagged15 B185 tags185_4 + 0 = (-13083882114595254271018922741760) := by decide +kernel


theorem score185_9 : taggedBlock9 B185 tags185_6 = (-21172168047975170688000000000000) := by decide +kernel


theorem score185_10 : fastTagged21 B185 tags185_4 + 0 = (-22614558964412497439813105126400) := by decide +kernel


theorem score185_11 : taggedBlock11 B185 tags185_6 = (0) := by decide +kernel


theorem score185_12 : taggedBlock12 B185 tags185_6 = (0) := by decide +kernel


theorem score185_13 : memoGram29 B185 tags185_3 + 0 = (-3302564487352505551135314432000) := by
  have symm : Symmetric B185 := by
    change ∀ a b : Fin 8, B185 a b = B185 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B185 tags185_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B185 symm tags185_3 tagsOK185_3 labelsOK185_3,
    ← Erdos23Certificate89H8.coreBlock13 B185 symm]
  have same : B185 = Erdos23Enumeration.matrix 8 0x61b13 := packedMatrix_eq 8 0x61b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_185


theorem score185_14 : fusedGram30 B185 tags185_4 + 0 = (7179984270611300607769417282560) := by decide +kernel


theorem score185_15 : fastTagged31 B185 tags185_4 + 0 = (9654323813107847928322543080960) := by decide +kernel


theorem score185_16 : taggedBlock16 B185 tags185_6 = (0) := by decide +kernel


theorem score185_17 : memoGram37 B185 tags185_3 + 0 = (18631394468445226564031576256000) := by
  have symm : Symmetric B185 := by
    change ∀ a b : Fin 8, B185 a b = B185 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B185 tags185_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B185 symm tags185_3 tagsOK185_3 labelsOK185_3,
    ← Erdos23Certificate89H8.coreBlock17 B185 symm]
  have same : B185 = Erdos23Enumeration.matrix 8 0x61b13 := packedMatrix_eq 8 0x61b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_185


theorem score185_18 : taggedBlock18 B185 tags185_6 = (-1083089962760097600000000000000) := by decide +kernel


theorem score185_19 : fastTagged43 B185 tags185_4 + 0 = (-11905248900384349391479539110400) := by decide +kernel


theorem score185_20 : taggedBlock20 B185 tags185_6 = (80528831946254926080000000000000) := by decide +kernel


theorem score185_21 : memoGram48 B185 tags185_3 + 0 = (3101390757946732759486890912000) := by
  have symm : Symmetric B185 := by
    change ∀ a b : Fin 8, B185 a b = B185 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B185 tags185_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B185 symm tags185_3 tagsOK185_3 labelsOK185_3,
    ← Erdos23Certificate89H8.coreBlock21 B185 symm]
  have same : B185 = Erdos23Enumeration.matrix 8 0x61b13 := packedMatrix_eq 8 0x61b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_185


theorem score185_22 : quadFast49 B185 tags185_2 + 0 = (252584713536356287134905472000) := by
  have symm : Symmetric B185 := by
    change ∀ a b : Fin 8, B185 a b = B185 b a
    decide +kernel
  rw [quadFast_eq49 B185 symm tags185_2 tagsOK185_2]
  change taggedBlock22 B185 tags185_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B185 symm tags185_2 tagsOK185_2 labelsOK185_2,
    ← Erdos23Certificate89H8.coreBlock22 B185 symm]
  have same : B185 = Erdos23Enumeration.matrix 8 0x61b13 := packedMatrix_eq 8 0x61b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_185


theorem score185_23 : taggedBlock23 B185 tags185_6 = (-2259917612583079680000000000000) := by decide +kernel


theorem score185_24 : memoGram51 B185 tags185_2 + 0 = (-413041733006773672423027929600) := by
  have symm : Symmetric B185 := by
    change ∀ a b : Fin 8, B185 a b = B185 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B185 tags185_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B185 symm tags185_2 tagsOK185_2 labelsOK185_2,
    ← Erdos23Certificate89H8.coreBlock24 B185 symm]
  have same : B185 = Erdos23Enumeration.matrix 8 0x61b13 := packedMatrix_eq 8 0x61b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_185


theorem score185_25 : Erdos23Certificate89H8.block25 B185 = (-8877348315715638528000000000000) := by decide +kernel


theorem score185_26 : taggedBlock26 B185 tags185_6 = (0) := by decide +kernel


theorem score185_27 : Erdos23Certificate89H8.compressedBlock27 B185 = (15706149579200203200000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked185 : score (Erdos23Enumeration.matrix 8 0x61b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B185 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B185 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B185 x y = Erdos23Certificate89H8Core.B185 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B185 symmetric Erdos23Certificate89H8Core.tags185_2  Erdos23Certificate89H8Core.tags185_3  Erdos23Certificate89H8Core.tags185_4  Erdos23Certificate89H8Core.tags185_6
    Erdos23Certificate89H8Core.tagsOK185_2 Erdos23Certificate89H8Core.labelsOK185_2 Erdos23Certificate89H8Core.tagsOK185_3 Erdos23Certificate89H8Core.labelsOK185_3 Erdos23Certificate89H8Core.tagsOK185_4 Erdos23Certificate89H8Core.labelsOK185_4 Erdos23Certificate89H8Core.tagsOK185_6 Erdos23Certificate89H8Core.labelsOK185_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score185_0, Erdos23Certificate89H8Core.score185_1, Erdos23Certificate89H8Core.score185_2, Erdos23Certificate89H8Core.score185_3, Erdos23Certificate89H8Core.score185_4, Erdos23Certificate89H8Core.score185_5, Erdos23Certificate89H8Core.score185_6, Erdos23Certificate89H8Core.score185_7, Erdos23Certificate89H8Core.score185_8, Erdos23Certificate89H8Core.score185_9, Erdos23Certificate89H8Core.score185_10, Erdos23Certificate89H8Core.score185_11, Erdos23Certificate89H8Core.score185_12, Erdos23Certificate89H8Core.score185_13, Erdos23Certificate89H8Core.score185_14, Erdos23Certificate89H8Core.score185_15, Erdos23Certificate89H8Core.score185_16, Erdos23Certificate89H8Core.score185_17, Erdos23Certificate89H8Core.score185_18, Erdos23Certificate89H8Core.score185_19, Erdos23Certificate89H8Core.score185_20, Erdos23Certificate89H8Core.score185_21, Erdos23Certificate89H8Core.score185_22, Erdos23Certificate89H8Core.score185_23, Erdos23Certificate89H8Core.score185_24, Erdos23Certificate89H8Core.score185_25, Erdos23Certificate89H8Core.score185_26, Erdos23Certificate89H8Core.score185_27]
  decide +kernel

end Erdos23Certificate89H8
