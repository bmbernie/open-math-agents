import Erdos23Certificate89H7SmallLookup195
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B195 : Matrix 8 := fromRows 8 #[70, 41, 49, 18, 12, 70, 161, 64]

def tags195_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK195_2 : checkFootprintTags B195 2 tags195_2 = true := by decide +kernel
theorem labelsOK195_2 : checkTagLabels models2 tags195_2 = true := by decide +kernel

def tags195_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [0, 6, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [6, 0, 5]), (0, [0, 5, 7]), (3, [6, 0, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (3, [5, 1, 6]), (1, [1, 5, 7]), (1, [6, 7, 1]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (0, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (3, [5, 2, 6]), (1, [2, 5, 7]), (1, [6, 7, 2]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (1, [6, 7, 3]), (1, [5, 6, 4]), (0, [4, 5, 7]), (1, [6, 7, 4]), (3, [6, 5, 7])]
theorem tagsOK195_3 : checkFootprintTags B195 3 tags195_3 = true := by decide +kernel
theorem labelsOK195_3 : checkTagLabels models3 tags195_3 = true := by decide +kernel

def tags195_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [0, 1, 3, 6]), (3, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (1, [0, 1, 4, 7]), (30, [0, 5, 1, 6]), (3, [1, 0, 5, 7]), (13, [0, 6, 7, 1]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [0, 2, 6, 3]), (1, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (30, [0, 5, 2, 6]), (3, [2, 0, 5, 7]), (13, [0, 6, 7, 2]), (1, [3, 4, 0, 5]), (12, [0, 3, 4, 6]), (1, [3, 4, 0, 7]), (3, [6, 0, 5, 3]), (0, [0, 3, 5, 7]), (3, [6, 0, 7, 3]), (3, [6, 0, 5, 4]), (0, [0, 4, 5, 7]), (3, [6, 0, 7, 4]), (11, [6, 0, 5, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (11, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (1, [6, 7, 1, 2]), (13, [1, 3, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (13, [1, 5, 6, 3]), (3, [1, 3, 5, 7]), (12, [1, 6, 7, 3]), (3, [5, 1, 6, 4]), (1, [1, 5, 4, 7]), (1, [6, 7, 1, 4]), (13, [5, 6, 7, 1]), (13, [2, 4, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (3, [5, 2, 6, 3]), (1, [2, 5, 3, 7]), (1, [6, 7, 2, 3]), (13, [2, 5, 6, 4]), (3, [2, 4, 5, 7]), (12, [2, 6, 7, 4]), (13, [5, 6, 7, 2]), (12, [3, 5, 6, 4]), (1, [3, 4, 5, 7]), (12, [3, 6, 7, 4]), (3, [6, 5, 7, 3]), (3, [6, 5, 7, 4])]
theorem tagsOK195_4 : checkFootprintTags B195 4 tags195_4 = true := by decide +kernel
theorem labelsOK195_4 : checkTagLabels models4 tags195_4 = true := by decide +kernel

def tags195_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (1260, [0, 3, 4, 2, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (3302, [0, 5, 1, 3, 2, 6]), (94, [1, 2, 0, 5, 3, 7]), (1187, [0, 1, 6, 7, 3, 2]), (3302, [0, 5, 2, 4, 1, 6]), (94, [2, 1, 0, 5, 4, 7]), (1187, [0, 2, 6, 7, 4, 1]), (3302, [0, 5, 6, 7, 1, 2]), (3298, [1, 6, 3, 4, 0, 5]), (77, [1, 3, 4, 0, 5, 7]), (1196, [3, 6, 0, 1, 7, 4]), (1182, [1, 6, 0, 5, 7, 3]), (94, [6, 1, 0, 5, 7, 4]), (3298, [2, 6, 4, 3, 0, 5]), (77, [2, 4, 3, 0, 5, 7]), (1196, [4, 6, 0, 2, 7, 3]), (94, [6, 2, 0, 5, 7, 3]), (1182, [2, 6, 0, 5, 7, 4]), (1100, [6, 3, 4, 0, 5, 7]), (1260, [5, 3, 4, 2, 1, 6]), (236, [1, 2, 4, 3, 5, 7]), (1185, [3, 4, 6, 7, 2, 1]), (1187, [5, 1, 6, 7, 3, 2]), (1187, [5, 2, 6, 7, 4, 1]), (1196, [3, 6, 5, 1, 7, 4]), (1196, [4, 6, 5, 2, 7, 3])]
theorem tagsOK195_6 : checkFootprintTags B195 6 tags195_6 = true := by decide +kernel
theorem labelsOK195_6 : checkTagLabels models6 tags195_6 = true := by decide +kernel


theorem score195_0 : Erdos23Certificate89H8.block0 B195 = (-21796682915108344320000000000000) := by decide +kernel


theorem score195_1 : fastTagged1 B195 tags195_4 + 0 = (-8650454733268148619873263784960) := by decide +kernel


theorem score195_2 : Erdos23Certificate89H8.independentPairScore B195 + (tg3 B195 tags195_6 + 0) = (0) := by decide +kernel


theorem score195_3 : fastTagged4 B195 tags195_4 + 0 = (1666908203360525061096030984960) := by decide +kernel


theorem score195_4 : taggedBlock4 B195 tags195_6 = (0) := by decide +kernel


theorem score195_5 : Erdos23Certificate89H8.block5 B195 = (1142421946900819200000000000000) := by decide +kernel


theorem score195_6 : taggedBlock6 B195 tags195_6 = (-6712487096124902400000000000000) := by decide +kernel


theorem score195_7 : taggedBlock7 B195 tags195_6 = (0) := by decide +kernel


theorem score195_8 : fastTagged15 B195 tags195_4 + 0 = (8355529181794144216917912744960) := by decide +kernel


theorem score195_9 : taggedBlock9 B195 tags195_6 = (4081727462963673600000000000000) := by decide +kernel


theorem score195_10 : fastTagged21 B195 tags195_4 + 0 = (3337851534143796632277747210240) := by decide +kernel


theorem score195_11 : taggedBlock11 B195 tags195_6 = (-9668444140398453746922165888000) := by decide +kernel


theorem score195_12 : taggedBlock12 B195 tags195_6 = (85053111683143547436257495808000) := by decide +kernel


theorem score195_13 : memoGram29 B195 tags195_3 + 0 = (1594850356988920649977172352000) := by
  have symm : Symmetric B195 := by
    change ∀ a b : Fin 8, B195 a b = B195 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B195 tags195_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B195 symm tags195_3 tagsOK195_3 labelsOK195_3,
    ← Erdos23Certificate89H8.coreBlock13 B195 symm]
  have same : B195 = Erdos23Enumeration.matrix 8 0x8109b13 := packedMatrix_eq 8 0x8109b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_195


theorem score195_14 : fusedGram30 B195 tags195_4 + 0 = (-11068295278879119911945409642240) := by decide +kernel


theorem score195_15 : fastTagged31 B195 tags195_4 + 0 = (-15271724169950851377459884559360) := by decide +kernel


theorem score195_16 : taggedBlock16 B195 tags195_6 = (-321522177655978613535513600000) := by decide +kernel


theorem score195_17 : memoGram37 B195 tags195_3 + 0 = (14280964205944973438339654832000) := by
  have symm : Symmetric B195 := by
    change ∀ a b : Fin 8, B195 a b = B195 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B195 tags195_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B195 symm tags195_3 tagsOK195_3 labelsOK195_3,
    ← Erdos23Certificate89H8.coreBlock17 B195 symm]
  have same : B195 = Erdos23Enumeration.matrix 8 0x8109b13 := packedMatrix_eq 8 0x8109b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_195


theorem score195_18 : taggedBlock18 B195 tags195_6 = (-7425057866909760000000000000000) := by decide +kernel


theorem score195_19 : fastTagged43 B195 tags195_4 + 0 = (7986387100010905208553638400000) := by decide +kernel


theorem score195_20 : taggedBlock20 B195 tags195_6 = (-19450658109712959360000000000000) := by decide +kernel


theorem score195_21 : memoGram48 B195 tags195_3 + 0 = (-2585320324565342528851250995200) := by
  have symm : Symmetric B195 := by
    change ∀ a b : Fin 8, B195 a b = B195 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B195 tags195_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B195 symm tags195_3 tagsOK195_3 labelsOK195_3,
    ← Erdos23Certificate89H8.coreBlock21 B195 symm]
  have same : B195 = Erdos23Enumeration.matrix 8 0x8109b13 := packedMatrix_eq 8 0x8109b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_195


theorem score195_22 : quadFast49 B195 tags195_2 + 0 = (-98642850352664977989020160000) := by
  have symm : Symmetric B195 := by
    change ∀ a b : Fin 8, B195 a b = B195 b a
    decide +kernel
  rw [quadFast_eq49 B195 symm tags195_2 tagsOK195_2]
  change taggedBlock22 B195 tags195_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B195 symm tags195_2 tagsOK195_2 labelsOK195_2,
    ← Erdos23Certificate89H8.coreBlock22 B195 symm]
  have same : B195 = Erdos23Enumeration.matrix 8 0x8109b13 := packedMatrix_eq 8 0x8109b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_195


theorem score195_23 : taggedBlock23 B195 tags195_6 = (0) := by decide +kernel


theorem score195_24 : memoGram51 B195 tags195_2 + 0 = (2132532586492281606939005145600) := by
  have symm : Symmetric B195 := by
    change ∀ a b : Fin 8, B195 a b = B195 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B195 tags195_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B195 symm tags195_2 tagsOK195_2 labelsOK195_2,
    ← Erdos23Certificate89H8.coreBlock24 B195 symm]
  have same : B195 = Erdos23Enumeration.matrix 8 0x8109b13 := packedMatrix_eq 8 0x8109b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_195


theorem score195_25 : Erdos23Certificate89H8.block25 B195 = (-16865806660422394752000000000000) := by decide +kernel


theorem score195_26 : taggedBlock26 B195 tags195_6 = (0) := by decide +kernel


theorem score195_27 : Erdos23Certificate89H8.compressedBlock27 B195 = (-9813148217532696960000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked195 : score (Erdos23Enumeration.matrix 8 0x8109b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B195 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B195 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B195 x y = Erdos23Certificate89H8Core.B195 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B195 symmetric Erdos23Certificate89H8Core.tags195_2  Erdos23Certificate89H8Core.tags195_3  Erdos23Certificate89H8Core.tags195_4  Erdos23Certificate89H8Core.tags195_6
    Erdos23Certificate89H8Core.tagsOK195_2 Erdos23Certificate89H8Core.labelsOK195_2 Erdos23Certificate89H8Core.tagsOK195_3 Erdos23Certificate89H8Core.labelsOK195_3 Erdos23Certificate89H8Core.tagsOK195_4 Erdos23Certificate89H8Core.labelsOK195_4 Erdos23Certificate89H8Core.tagsOK195_6 Erdos23Certificate89H8Core.labelsOK195_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score195_0, Erdos23Certificate89H8Core.score195_1, Erdos23Certificate89H8Core.score195_2, Erdos23Certificate89H8Core.score195_3, Erdos23Certificate89H8Core.score195_4, Erdos23Certificate89H8Core.score195_5, Erdos23Certificate89H8Core.score195_6, Erdos23Certificate89H8Core.score195_7, Erdos23Certificate89H8Core.score195_8, Erdos23Certificate89H8Core.score195_9, Erdos23Certificate89H8Core.score195_10, Erdos23Certificate89H8Core.score195_11, Erdos23Certificate89H8Core.score195_12, Erdos23Certificate89H8Core.score195_13, Erdos23Certificate89H8Core.score195_14, Erdos23Certificate89H8Core.score195_15, Erdos23Certificate89H8Core.score195_16, Erdos23Certificate89H8Core.score195_17, Erdos23Certificate89H8Core.score195_18, Erdos23Certificate89H8Core.score195_19, Erdos23Certificate89H8Core.score195_20, Erdos23Certificate89H8Core.score195_21, Erdos23Certificate89H8Core.score195_22, Erdos23Certificate89H8Core.score195_23, Erdos23Certificate89H8Core.score195_24, Erdos23Certificate89H8Core.score195_25, Erdos23Certificate89H8Core.score195_26, Erdos23Certificate89H8Core.score195_27]
  decide +kernel

end Erdos23Certificate89H8
