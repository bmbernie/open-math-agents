import Erdos23Certificate89H7SmallLookup272
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B272 : Matrix 8 := fromRows 8 #[22, 41, 73, 6, 33, 146, 4, 32]

def tags272_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK272_2 : checkFootprintTags B272 2 tags272_2 = true := by decide +kernel
theorem labelsOK272_2 : checkTagLabels models2 tags272_2 = true := by decide +kernel

def tags272_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [4, 0, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (1, [5, 7, 0]), (0, [0, 6, 7]), (3, [3, 1, 2]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [2, 6, 1]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (3, [5, 1, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (3, [5, 1, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (1, [2, 3, 7]), (1, [4, 5, 2]), (1, [2, 6, 4]), (0, [2, 4, 7]), (1, [2, 6, 5]), (1, [5, 7, 2]), (1, [2, 6, 7]), (1, [4, 5, 3]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (1, [5, 7, 3]), (0, [3, 6, 7]), (1, [4, 5, 6]), (3, [5, 4, 7]), (0, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK272_3 : checkFootprintTags B272 3 tags272_3 = true := by decide +kernel
theorem labelsOK272_3 : checkTagLabels models3 tags272_3 = true := by decide +kernel

def tags272_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (13, [0, 2, 6, 1]), (3, [0, 1, 2, 7]), (13, [0, 1, 3, 4]), (11, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (30, [0, 5, 1, 4]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (13, [1, 5, 7, 0]), (1, [0, 1, 6, 7]), (13, [0, 2, 3, 4]), (3, [2, 0, 3, 5]), (11, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 4, 5, 2]), (13, [0, 2, 6, 4]), (3, [0, 2, 4, 7]), (3, [2, 0, 6, 5]), (12, [0, 5, 7, 2]), (3, [2, 0, 6, 7]), (3, [4, 0, 5, 3]), (1, [0, 4, 3, 6]), (1, [0, 4, 3, 7]), (0, [0, 3, 5, 6]), (1, [5, 7, 0, 3]), (0, [0, 3, 6, 7]), (3, [4, 0, 5, 6]), (13, [4, 5, 7, 0]), (1, [0, 4, 6, 7]), (1, [5, 7, 0, 6]), (3, [3, 1, 2, 4]), (13, [1, 3, 2, 5]), (13, [2, 3, 1, 6]), (3, [3, 1, 2, 7]), (3, [5, 1, 4, 2]), (1, [2, 6, 1, 4]), (0, [1, 2, 4, 7]), (12, [1, 2, 6, 5]), (3, [5, 1, 7, 2]), (1, [2, 6, 1, 7]), (13, [1, 5, 4, 3]), (1, [1, 3, 4, 6]), (1, [1, 3, 4, 7]), (3, [1, 3, 5, 6]), (13, [1, 5, 7, 3]), (1, [1, 3, 6, 7]), (3, [5, 1, 4, 6]), (11, [5, 1, 4, 7]), (0, [1, 4, 6, 7]), (3, [5, 1, 7, 6]), (12, [2, 4, 5, 3]), (3, [2, 3, 6, 4]), (1, [2, 3, 4, 7]), (3, [2, 3, 6, 5]), (12, [2, 5, 7, 3]), (3, [2, 3, 6, 7]), (12, [2, 4, 5, 6]), (3, [5, 4, 7, 2]), (1, [2, 6, 4, 7]), (12, [2, 5, 7, 6]), (1, [4, 5, 3, 6]), (3, [5, 4, 7, 3]), (0, [3, 4, 6, 7]), (1, [5, 7, 3, 6]), (3, [5, 4, 7, 6])]
theorem tagsOK272_4 : checkFootprintTags B272 4 tags272_4 = true := by decide +kernel
theorem labelsOK272_4 : checkTagLabels models4 tags272_4 = true := by decide +kernel

def tags272_6 : List (RootTag 8) := [(3448, [0, 3, 5, 1, 4, 2]), (1197, [0, 2, 3, 1, 6, 4]), (94, [0, 3, 1, 2, 4, 7]), (1182, [1, 2, 0, 3, 6, 5]), (3298, [1, 2, 5, 7, 0, 3]), (94, [2, 1, 0, 3, 6, 7]), (3298, [0, 5, 2, 6, 1, 4]), (1182, [0, 5, 1, 4, 7, 2]), (77, [0, 2, 6, 1, 4, 7]), (1196, [2, 5, 1, 0, 7, 6]), (94, [1, 4, 0, 5, 3, 6]), (1197, [1, 5, 4, 0, 7, 3]), (13, [0, 1, 3, 4, 6, 7]), (77, [1, 5, 7, 0, 3, 6]), (94, [5, 0, 1, 4, 7, 6]), (1110, [2, 4, 0, 5, 3, 6]), (1196, [2, 5, 4, 0, 7, 3]), (77, [2, 0, 4, 3, 6, 7]), (1100, [2, 5, 7, 0, 3, 6]), (1196, [2, 5, 4, 0, 7, 6]), (13, [4, 5, 7, 0, 3, 6]), (1196, [2, 5, 1, 3, 4, 6]), (1110, [5, 3, 1, 2, 4, 7]), (13, [2, 3, 1, 6, 4, 7]), (1196, [2, 5, 1, 3, 7, 6]), (1100, [5, 2, 6, 1, 4, 7]), (77, [5, 1, 3, 4, 7, 6]), (1108, [2, 5, 4, 7, 3, 6])]
theorem tagsOK272_6 : checkFootprintTags B272 6 tags272_6 = true := by decide +kernel
theorem labelsOK272_6 : checkTagLabels models6 tags272_6 = true := by decide +kernel


theorem score272_0 : Erdos23Certificate89H8.block0 B272 = (-8924626075477432320000000000000) := by decide +kernel


theorem score272_1 : fastTagged1 B272 tags272_4 + 0 = (19320157604945065704500145761280) := by decide +kernel


theorem score272_2 : Erdos23Certificate89H8.independentPairScore B272 + (tg3 B272 tags272_6 + 0) = (0) := by decide +kernel


theorem score272_3 : fastTagged4 B272 tags272_4 + 0 = (-338362361306934675209595243840) := by decide +kernel


theorem score272_4 : taggedBlock4 B272 tags272_6 = (0) := by decide +kernel


theorem score272_5 : Erdos23Certificate89H8.block5 B272 = (-637087573813743360000000000000) := by decide +kernel


theorem score272_6 : taggedBlock6 B272 tags272_6 = (-12891765371530440335140214784000) := by decide +kernel


theorem score272_7 : taggedBlock7 B272 tags272_6 = (0) := by decide +kernel


theorem score272_8 : fastTagged15 B272 tags272_4 + 0 = (-1084329557400861308305262672640) := by decide +kernel


theorem score272_9 : taggedBlock9 B272 tags272_6 = (22336129510569483840000000000000) := by decide +kernel


theorem score272_10 : fastTagged21 B272 tags272_4 + 0 = (-5569253621275215433817278679040) := by decide +kernel


theorem score272_11 : taggedBlock11 B272 tags272_6 = (12728676666510103210431835392000) := by decide +kernel


theorem score272_12 : taggedBlock12 B272 tags272_6 = (5655404988101074653628695360000) := by decide +kernel


theorem score272_13 : memoGram29 B272 tags272_3 + 0 = (-1190246287436913014218691827200) := by
  have symm : Symmetric B272 := by
    change ∀ a b : Fin 8, B272 a b = B272 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B272 tags272_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B272 symm tags272_3 tagsOK272_3 labelsOK272_3,
    ← Erdos23Certificate89H8.coreBlock13 B272 symm]
  have same : B272 = Erdos23Enumeration.matrix 8 0x4024873 := packedMatrix_eq 8 0x4024873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_272


theorem score272_14 : fusedGram30 B272 tags272_4 + 0 = (177053218608677727095106243840) := by decide +kernel


theorem score272_15 : fastTagged31 B272 tags272_4 + 0 = (-6123750995224240729333441240320) := by decide +kernel


theorem score272_16 : taggedBlock16 B272 tags272_6 = (-5483465665178003845672619520000) := by decide +kernel


theorem score272_17 : memoGram37 B272 tags272_3 + 0 = (-11094486949280445387800787417600) := by
  have symm : Symmetric B272 := by
    change ∀ a b : Fin 8, B272 a b = B272 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B272 tags272_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B272 symm tags272_3 tagsOK272_3 labelsOK272_3,
    ← Erdos23Certificate89H8.coreBlock17 B272 symm]
  have same : B272 = Erdos23Enumeration.matrix 8 0x4024873 := packedMatrix_eq 8 0x4024873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_272


theorem score272_18 : taggedBlock18 B272 tags272_6 = (-6073579942912944000000000000000) := by decide +kernel


theorem score272_19 : fastTagged43 B272 tags272_4 + 0 = (-11181061630005636089238520020480) := by decide +kernel


theorem score272_20 : taggedBlock20 B272 tags272_6 = (21222987139684028160000000000000) := by decide +kernel


theorem score272_21 : memoGram48 B272 tags272_3 + 0 = (-6684163575594355172302708358400) := by
  have symm : Symmetric B272 := by
    change ∀ a b : Fin 8, B272 a b = B272 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B272 tags272_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B272 symm tags272_3 tagsOK272_3 labelsOK272_3,
    ← Erdos23Certificate89H8.coreBlock21 B272 symm]
  have same : B272 = Erdos23Enumeration.matrix 8 0x4024873 := packedMatrix_eq 8 0x4024873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_272


theorem score272_22 : quadFast49 B272 tags272_2 + 0 = (-5513416101680803778688944256000) := by
  have symm : Symmetric B272 := by
    change ∀ a b : Fin 8, B272 a b = B272 b a
    decide +kernel
  rw [quadFast_eq49 B272 symm tags272_2 tagsOK272_2]
  change taggedBlock22 B272 tags272_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B272 symm tags272_2 tagsOK272_2 labelsOK272_2,
    ← Erdos23Certificate89H8.coreBlock22 B272 symm]
  have same : B272 = Erdos23Enumeration.matrix 8 0x4024873 := packedMatrix_eq 8 0x4024873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_272


theorem score272_23 : taggedBlock23 B272 tags272_6 = (0) := by decide +kernel


theorem score272_24 : memoGram51 B272 tags272_2 + 0 = (2565636913610898798996872870400) := by
  have symm : Symmetric B272 := by
    change ∀ a b : Fin 8, B272 a b = B272 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B272 tags272_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B272 symm tags272_2 tagsOK272_2 labelsOK272_2,
    ← Erdos23Certificate89H8.coreBlock24 B272 symm]
  have same : B272 = Erdos23Enumeration.matrix 8 0x4024873 := packedMatrix_eq 8 0x4024873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_272


theorem score272_25 : Erdos23Certificate89H8.block25 B272 = (-599365540698059520000000000000) := by decide +kernel


theorem score272_26 : taggedBlock26 B272 tags272_6 = (0) := by decide +kernel


theorem score272_27 : Erdos23Certificate89H8.compressedBlock27 B272 = (-744912327185389440000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked272 : score (Erdos23Enumeration.matrix 8 0x4024873) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B272 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B272 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B272 x y = Erdos23Certificate89H8Core.B272 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B272 symmetric Erdos23Certificate89H8Core.tags272_2  Erdos23Certificate89H8Core.tags272_3  Erdos23Certificate89H8Core.tags272_4  Erdos23Certificate89H8Core.tags272_6
    Erdos23Certificate89H8Core.tagsOK272_2 Erdos23Certificate89H8Core.labelsOK272_2 Erdos23Certificate89H8Core.tagsOK272_3 Erdos23Certificate89H8Core.labelsOK272_3 Erdos23Certificate89H8Core.tagsOK272_4 Erdos23Certificate89H8Core.labelsOK272_4 Erdos23Certificate89H8Core.tagsOK272_6 Erdos23Certificate89H8Core.labelsOK272_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score272_0, Erdos23Certificate89H8Core.score272_1, Erdos23Certificate89H8Core.score272_2, Erdos23Certificate89H8Core.score272_3, Erdos23Certificate89H8Core.score272_4, Erdos23Certificate89H8Core.score272_5, Erdos23Certificate89H8Core.score272_6, Erdos23Certificate89H8Core.score272_7, Erdos23Certificate89H8Core.score272_8, Erdos23Certificate89H8Core.score272_9, Erdos23Certificate89H8Core.score272_10, Erdos23Certificate89H8Core.score272_11, Erdos23Certificate89H8Core.score272_12, Erdos23Certificate89H8Core.score272_13, Erdos23Certificate89H8Core.score272_14, Erdos23Certificate89H8Core.score272_15, Erdos23Certificate89H8Core.score272_16, Erdos23Certificate89H8Core.score272_17, Erdos23Certificate89H8Core.score272_18, Erdos23Certificate89H8Core.score272_19, Erdos23Certificate89H8Core.score272_20, Erdos23Certificate89H8Core.score272_21, Erdos23Certificate89H8Core.score272_22, Erdos23Certificate89H8Core.score272_23, Erdos23Certificate89H8Core.score272_24, Erdos23Certificate89H8Core.score272_25, Erdos23Certificate89H8Core.score272_26, Erdos23Certificate89H8Core.score272_27]
  decide +kernel

end Erdos23Certificate89H8
