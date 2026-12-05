import Erdos23Certificate89H7SmallLookup119
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B119 : Matrix 8 := fromRows 8 #[102, 9, 17, 146, 12, 1, 1, 8]

def tags119_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK119_2 : checkFootprintTags B119 2 tags119_2 = true := by decide +kernel
theorem labelsOK119_2 : checkTagLabels models2 tags119_2 = true := by decide +kernel

def tags119_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (1, [0, 6, 3]), (1, [3, 7, 0]), (1, [0, 5, 4]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (3, [3, 1, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (1, [3, 7, 2]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (3, [3, 4, 7]), (0, [3, 5, 6]), (1, [3, 7, 5]), (1, [3, 7, 6]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK119_3 : checkFootprintTags B119 3 tags119_3 = true := by decide +kernel
theorem labelsOK119_3 : checkTagLabels models3 tags119_3 = true := by decide +kernel

def tags119_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (13, [0, 1, 3, 6]), (13, [1, 3, 7, 0]), (3, [0, 1, 5, 4]), (3, [0, 1, 6, 4]), (1, [0, 1, 4, 7]), (11, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (3, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (3, [0, 2, 6, 3]), (12, [0, 3, 7, 2]), (13, [0, 2, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (3, [0, 2, 6, 7]), (12, [0, 3, 4, 5]), (12, [0, 3, 4, 6]), (3, [3, 4, 7, 0]), (3, [0, 5, 6, 3]), (12, [0, 3, 7, 5]), (12, [0, 3, 7, 6]), (3, [0, 5, 6, 4]), (1, [0, 5, 4, 7]), (1, [0, 6, 4, 7]), (3, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (1, [1, 3, 2, 6]), (3, [3, 1, 7, 2]), (1, [2, 4, 1, 5]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (3, [3, 1, 4, 5]), (3, [3, 1, 4, 6]), (11, [3, 1, 4, 7]), (1, [1, 3, 5, 6]), (3, [3, 1, 7, 5]), (3, [3, 1, 7, 6]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (13, [3, 4, 2, 7]), (0, [2, 3, 5, 6]), (1, [3, 7, 2, 5]), (1, [3, 7, 2, 6]), (1, [2, 4, 5, 6]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (3, [3, 4, 7, 5]), (3, [3, 4, 7, 6]), (1, [3, 7, 5, 6]), (0, [4, 5, 6, 7])]
theorem tagsOK119_4 : checkFootprintTags B119 4 tags119_4 = true := by decide +kernel
theorem labelsOK119_4 : checkTagLabels models4 tags119_4 = true := by decide +kernel

def tags119_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [0, 3, 4, 2, 1, 6]), (1260, [3, 0, 2, 4, 1, 7]), (1101, [0, 1, 3, 2, 5, 6]), (1110, [0, 3, 1, 7, 2, 5]), (1110, [0, 3, 1, 7, 2, 6]), (1101, [0, 2, 4, 1, 5, 6]), (77, [0, 2, 4, 1, 5, 7]), (77, [0, 2, 4, 1, 6, 7]), (75, [0, 1, 2, 5, 6, 7]), (1110, [0, 3, 1, 4, 5, 6]), (1110, [3, 0, 1, 5, 4, 7]), (1110, [3, 0, 1, 6, 4, 7]), (1110, [0, 3, 1, 7, 5, 6]), (11, [0, 1, 5, 6, 4, 7]), (1110, [0, 4, 2, 3, 5, 6]), (1196, [0, 3, 4, 2, 7, 5]), (1196, [0, 3, 4, 2, 7, 6]), (1100, [0, 3, 7, 2, 5, 6]), (77, [0, 2, 4, 5, 6, 7]), (1108, [0, 3, 4, 7, 5, 6]), (13, [3, 4, 2, 1, 5, 6]), (77, [3, 4, 2, 1, 7, 5]), (77, [3, 4, 2, 1, 7, 6]), (3, [3, 1, 7, 2, 5, 6]), (1, [2, 4, 1, 5, 6, 7]), (11, [3, 1, 4, 7, 5, 6]), (13, [3, 4, 2, 7, 5, 6])]
theorem tagsOK119_6 : checkFootprintTags B119 6 tags119_6 = true := by decide +kernel
theorem labelsOK119_6 : checkTagLabels models6 tags119_6 = true := by decide +kernel


theorem score119_0 : Erdos23Certificate89H8.block0 B119 = (3947430764153479680000000000000) := by decide +kernel


theorem score119_1 : fastTagged1 B119 tags119_4 + 0 = (-5577555026861635456313047074240) := by decide +kernel


theorem score119_2 : Erdos23Certificate89H8.independentPairScore B119 + (tg3 B119 tags119_6 + 0) = (0) := by decide +kernel


theorem score119_3 : fastTagged4 B119 tags119_4 + 0 = (-1557807481138324699750271333760) := by decide +kernel


theorem score119_4 : taggedBlock4 B119 tags119_6 = (0) := by decide +kernel


theorem score119_5 : Erdos23Certificate89H8.block5 B119 = (-698894577243434880000000000000) := by decide +kernel


theorem score119_6 : taggedBlock6 B119 tags119_6 = (-7912969278124680000000000000000) := by decide +kernel


theorem score119_7 : taggedBlock7 B119 tags119_6 = (0) := by decide +kernel


theorem score119_8 : fastTagged15 B119 tags119_4 + 0 = (0) := by decide +kernel


theorem score119_9 : taggedBlock9 B119 tags119_6 = (6933918169665748800000000000000) := by decide +kernel


theorem score119_10 : fastTagged21 B119 tags119_4 + 0 = (5823506201191375450879681839360) := by decide +kernel


theorem score119_11 : taggedBlock11 B119 tags119_6 = (-20644814943859946628644833824000) := by decide +kernel


theorem score119_12 : taggedBlock12 B119 tags119_6 = (2415036954080934119313957888000) := by decide +kernel


theorem score119_13 : memoGram29 B119 tags119_3 + 0 = (4694746322191876211330000870400) := by
  have symm : Symmetric B119 := by
    change ∀ a b : Fin 8, B119 a b = B119 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B119 tags119_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B119 symm tags119_3 tagsOK119_3 labelsOK119_3,
    ← Erdos23Certificate89H8.coreBlock13 B119 symm]
  have same : B119 = Erdos23Enumeration.matrix 8 0x1008713 := packedMatrix_eq 8 0x1008713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_119


theorem score119_14 : fusedGram30 B119 tags119_4 + 0 = (1795253514100224635837360977920) := by decide +kernel


theorem score119_15 : fastTagged31 B119 tags119_4 + 0 = (2953022414513592759891816721920) := by decide +kernel


theorem score119_16 : taggedBlock16 B119 tags119_6 = (-2838164352881083876988775360000) := by decide +kernel


theorem score119_17 : memoGram37 B119 tags119_3 + 0 = (-12123850493271351583367889177600) := by
  have symm : Symmetric B119 := by
    change ∀ a b : Fin 8, B119 a b = B119 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B119 tags119_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B119 symm tags119_3 tagsOK119_3 labelsOK119_3,
    ← Erdos23Certificate89H8.coreBlock17 B119 symm]
  have same : B119 = Erdos23Enumeration.matrix 8 0x1008713 := packedMatrix_eq 8 0x1008713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_119


theorem score119_18 : taggedBlock18 B119 tags119_6 = (-31359254995002710160000000000000) := by decide +kernel


theorem score119_19 : fastTagged43 B119 tags119_4 + 0 = (10612022399424324802476812286720) := by decide +kernel


theorem score119_20 : taggedBlock20 B119 tags119_6 = (28216863385326443520000000000000) := by decide +kernel


theorem score119_21 : memoGram48 B119 tags119_3 + 0 = (-674999426523405667784907945600) := by
  have symm : Symmetric B119 := by
    change ∀ a b : Fin 8, B119 a b = B119 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B119 tags119_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B119 symm tags119_3 tagsOK119_3 labelsOK119_3,
    ← Erdos23Certificate89H8.coreBlock21 B119 symm]
  have same : B119 = Erdos23Enumeration.matrix 8 0x1008713 := packedMatrix_eq 8 0x1008713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_119


theorem score119_22 : quadFast49 B119 tags119_2 + 0 = (1269484182702896534483776128000) := by
  have symm : Symmetric B119 := by
    change ∀ a b : Fin 8, B119 a b = B119 b a
    decide +kernel
  rw [quadFast_eq49 B119 symm tags119_2 tagsOK119_2]
  change taggedBlock22 B119 tags119_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B119 symm tags119_2 tagsOK119_2 labelsOK119_2,
    ← Erdos23Certificate89H8.coreBlock22 B119 symm]
  have same : B119 = Erdos23Enumeration.matrix 8 0x1008713 := packedMatrix_eq 8 0x1008713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_119


theorem score119_23 : taggedBlock23 B119 tags119_6 = (0) := by decide +kernel


theorem score119_24 : memoGram51 B119 tags119_2 + 0 = (7935785437332639611304518400) := by
  have symm : Symmetric B119 := by
    change ∀ a b : Fin 8, B119 a b = B119 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B119 tags119_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B119 symm tags119_2 tagsOK119_2 labelsOK119_2,
    ← Erdos23Certificate89H8.coreBlock24 B119 symm]
  have same : B119 = Erdos23Enumeration.matrix 8 0x1008713 := packedMatrix_eq 8 0x1008713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_119


theorem score119_25 : Erdos23Certificate89H8.block25 B119 = (13313995501254585984000000000000) := by decide +kernel


theorem score119_26 : taggedBlock26 B119 tags119_6 = (0) := by decide +kernel


theorem score119_27 : Erdos23Certificate89H8.compressedBlock27 B119 = (1281717597713636160000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked119 : score (Erdos23Enumeration.matrix 8 0x1008713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B119 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B119 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B119 x y = Erdos23Certificate89H8Core.B119 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B119 symmetric Erdos23Certificate89H8Core.tags119_2  Erdos23Certificate89H8Core.tags119_3  Erdos23Certificate89H8Core.tags119_4  Erdos23Certificate89H8Core.tags119_6
    Erdos23Certificate89H8Core.tagsOK119_2 Erdos23Certificate89H8Core.labelsOK119_2 Erdos23Certificate89H8Core.tagsOK119_3 Erdos23Certificate89H8Core.labelsOK119_3 Erdos23Certificate89H8Core.tagsOK119_4 Erdos23Certificate89H8Core.labelsOK119_4 Erdos23Certificate89H8Core.tagsOK119_6 Erdos23Certificate89H8Core.labelsOK119_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score119_0, Erdos23Certificate89H8Core.score119_1, Erdos23Certificate89H8Core.score119_2, Erdos23Certificate89H8Core.score119_3, Erdos23Certificate89H8Core.score119_4, Erdos23Certificate89H8Core.score119_5, Erdos23Certificate89H8Core.score119_6, Erdos23Certificate89H8Core.score119_7, Erdos23Certificate89H8Core.score119_8, Erdos23Certificate89H8Core.score119_9, Erdos23Certificate89H8Core.score119_10, Erdos23Certificate89H8Core.score119_11, Erdos23Certificate89H8Core.score119_12, Erdos23Certificate89H8Core.score119_13, Erdos23Certificate89H8Core.score119_14, Erdos23Certificate89H8Core.score119_15, Erdos23Certificate89H8Core.score119_16, Erdos23Certificate89H8Core.score119_17, Erdos23Certificate89H8Core.score119_18, Erdos23Certificate89H8Core.score119_19, Erdos23Certificate89H8Core.score119_20, Erdos23Certificate89H8Core.score119_21, Erdos23Certificate89H8Core.score119_22, Erdos23Certificate89H8Core.score119_23, Erdos23Certificate89H8Core.score119_24, Erdos23Certificate89H8Core.score119_25, Erdos23Certificate89H8Core.score119_26, Erdos23Certificate89H8Core.score119_27]
  decide +kernel

end Erdos23Certificate89H8
