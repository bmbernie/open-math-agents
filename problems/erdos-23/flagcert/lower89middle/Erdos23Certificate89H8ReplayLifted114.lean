import Erdos23Certificate89H7SmallLookup114
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B114 : Matrix 8 := fromRows 8 #[6, 9, 17, 18, 12, 192, 32, 32]

def tags114_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK114_2 : checkFootprintTags B114 2 tags114_2 = true := by decide +kernel
theorem labelsOK114_2 : checkTagLabels models2 tags114_2 = true := by decide +kernel

def tags114_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [5, 6, 0]), (1, [5, 7, 0]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [5, 6, 1]), (1, [5, 7, 1]), (0, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [5, 6, 2]), (1, [5, 7, 2]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (1, [5, 7, 3]), (0, [3, 6, 7]), (1, [5, 6, 4]), (1, [5, 7, 4]), (0, [4, 6, 7]), (3, [5, 6, 7])]
theorem tagsOK114_3 : checkFootprintTags B114 3 tags114_3 = true := by decide +kernel
theorem labelsOK114_3 : checkTagLabels models3 tags114_3 = true := by decide +kernel

def tags114_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (3, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (1, [0, 1, 4, 5]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (12, [0, 5, 6, 1]), (12, [0, 5, 7, 1]), (1, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (1, [0, 2, 3, 5]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (3, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (12, [0, 5, 6, 2]), (12, [0, 5, 7, 2]), (1, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (1, [5, 6, 0, 3]), (1, [5, 7, 0, 3]), (0, [0, 3, 6, 7]), (1, [5, 6, 0, 4]), (1, [5, 7, 0, 4]), (0, [0, 4, 6, 7]), (3, [5, 6, 7, 0]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (1, [5, 6, 1, 2]), (1, [5, 7, 1, 2]), (0, [1, 2, 6, 7]), (3, [3, 1, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (12, [1, 5, 6, 3]), (12, [1, 5, 7, 3]), (1, [1, 3, 6, 7]), (1, [5, 6, 1, 4]), (1, [5, 7, 1, 4]), (0, [1, 4, 6, 7]), (3, [5, 6, 7, 1]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (1, [5, 6, 2, 3]), (1, [5, 7, 2, 3]), (0, [2, 3, 6, 7]), (12, [2, 5, 6, 4]), (12, [2, 5, 7, 4]), (1, [2, 4, 6, 7]), (3, [5, 6, 7, 2]), (12, [3, 5, 6, 4]), (12, [3, 5, 7, 4]), (1, [3, 4, 6, 7]), (3, [5, 6, 7, 3]), (3, [5, 6, 7, 4])]
theorem tagsOK114_4 : checkFootprintTags B114 4 tags114_4 = true := by decide +kernel
theorem labelsOK114_4 : checkTagLabels models4 tags114_4 = true := by decide +kernel

def tags114_6 : List (RootTag 8) := [(236, [0, 3, 4, 2, 1, 5]), (236, [0, 3, 4, 2, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (1185, [0, 1, 5, 6, 3, 2]), (1185, [0, 1, 5, 7, 3, 2]), (13, [0, 1, 3, 2, 6, 7]), (1185, [0, 2, 5, 6, 4, 1]), (1185, [0, 2, 5, 7, 4, 1]), (13, [0, 2, 4, 1, 6, 7]), (1108, [0, 5, 6, 7, 1, 2]), (1185, [1, 3, 5, 6, 4, 0]), (1185, [1, 3, 5, 7, 4, 0]), (13, [1, 3, 4, 0, 6, 7]), (1108, [1, 5, 6, 7, 0, 3]), (76, [5, 0, 1, 6, 7, 4]), (1185, [2, 4, 5, 6, 3, 0]), (1185, [2, 4, 5, 7, 3, 0]), (13, [2, 4, 3, 0, 6, 7]), (76, [5, 0, 2, 6, 7, 3]), (1108, [2, 5, 6, 7, 0, 4]), (76, [5, 3, 4, 6, 7, 0]), (1185, [3, 4, 5, 6, 2, 1]), (1185, [3, 4, 5, 7, 2, 1]), (13, [3, 4, 2, 1, 6, 7]), (76, [5, 1, 3, 6, 7, 2]), (76, [5, 2, 4, 6, 7, 1]), (1108, [3, 5, 6, 7, 1, 4]), (1108, [4, 5, 6, 7, 2, 3])]
theorem tagsOK114_6 : checkFootprintTags B114 6 tags114_6 = true := by decide +kernel
theorem labelsOK114_6 : checkTagLabels models6 tags114_6 = true := by decide +kernel


theorem score114_0 : Erdos23Certificate89H8.block0 B114 = (16819487603784391680000000000000) := by decide +kernel


theorem score114_1 : fastTagged1 B114 tags114_4 + 0 = (12462662832023565249162556204800) := by decide +kernel


theorem score114_2 : Erdos23Certificate89H8.independentPairScore B114 + (tg3 B114 tags114_6 + 0) = (0) := by decide +kernel


theorem score114_3 : fastTagged4 B114 tags114_4 + 0 = (-243731746697989643025537158400) := by decide +kernel


theorem score114_4 : taggedBlock4 B114 tags114_6 = (0) := by decide +kernel


theorem score114_5 : Erdos23Certificate89H8.block5 B114 = (0) := by decide +kernel


theorem score114_6 : taggedBlock6 B114 tags114_6 = (0) := by decide +kernel


theorem score114_7 : taggedBlock7 B114 tags114_6 = (0) := by decide +kernel


theorem score114_8 : fastTagged15 B114 tags114_4 + 0 = (0) := by decide +kernel


theorem score114_9 : taggedBlock9 B114 tags114_6 = (6387457389105038400000000000000) := by decide +kernel


theorem score114_10 : fastTagged21 B114 tags114_4 + 0 = (-21127089504705525277171982208000) := by decide +kernel


theorem score114_11 : taggedBlock11 B114 tags114_6 = (131893774266057452746127331840000) := by decide +kernel


theorem score114_12 : taggedBlock12 B114 tags114_6 = (0) := by decide +kernel


theorem score114_13 : memoGram29 B114 tags114_3 + 0 = (-7239457404152168236510924224000) := by
  have symm : Symmetric B114 := by
    change ∀ a b : Fin 8, B114 a b = B114 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B114 tags114_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B114 symm tags114_3 tagsOK114_3 labelsOK114_3,
    ← Erdos23Certificate89H8.coreBlock13 B114 symm]
  have same : B114 = Erdos23Enumeration.matrix 8 0x4100313 := packedMatrix_eq 8 0x4100313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_114


theorem score114_14 : fusedGram30 B114 tags114_4 + 0 = (-33072934759836576273234152294400) := by decide +kernel


theorem score114_15 : fastTagged31 B114 tags114_4 + 0 = (0) := by decide +kernel


theorem score114_16 : taggedBlock16 B114 tags114_6 = (-34736031460257386385682987200000) := by decide +kernel


theorem score114_17 : memoGram37 B114 tags114_3 + 0 = (3577616075138960322769094640000) := by
  have symm : Symmetric B114 := by
    change ∀ a b : Fin 8, B114 a b = B114 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B114 tags114_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B114 symm tags114_3 tagsOK114_3 labelsOK114_3,
    ← Erdos23Certificate89H8.coreBlock17 B114 symm]
  have same : B114 = Erdos23Enumeration.matrix 8 0x4100313 := packedMatrix_eq 8 0x4100313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_114


theorem score114_18 : taggedBlock18 B114 tags114_6 = (0) := by decide +kernel


theorem score114_19 : fastTagged43 B114 tags114_4 + 0 = (-33817906062686848896436476556800) := by decide +kernel


theorem score114_20 : taggedBlock20 B114 tags114_6 = (0) := by decide +kernel


theorem score114_21 : memoGram48 B114 tags114_3 + 0 = (-65768946016126661473097856000) := by
  have symm : Symmetric B114 := by
    change ∀ a b : Fin 8, B114 a b = B114 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B114 tags114_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B114 symm tags114_3 tagsOK114_3 labelsOK114_3,
    ← Erdos23Certificate89H8.coreBlock21 B114 symm]
  have same : B114 = Erdos23Enumeration.matrix 8 0x4100313 := packedMatrix_eq 8 0x4100313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_114


theorem score114_22 : quadFast49 B114 tags114_2 + 0 = (2666481813981318829480205760000) := by
  have symm : Symmetric B114 := by
    change ∀ a b : Fin 8, B114 a b = B114 b a
    decide +kernel
  rw [quadFast_eq49 B114 symm tags114_2 tagsOK114_2]
  change taggedBlock22 B114 tags114_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B114 symm tags114_2 tagsOK114_2 labelsOK114_2,
    ← Erdos23Certificate89H8.coreBlock22 B114 symm]
  have same : B114 = Erdos23Enumeration.matrix 8 0x4100313 := packedMatrix_eq 8 0x4100313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_114


theorem score114_23 : taggedBlock23 B114 tags114_6 = (0) := by decide +kernel


theorem score114_24 : memoGram51 B114 tags114_2 + 0 = (-3701178034966688733915641568000) := by
  have symm : Symmetric B114 := by
    change ∀ a b : Fin 8, B114 a b = B114 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B114 tags114_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B114 symm tags114_2 tagsOK114_2 labelsOK114_2,
    ← Erdos23Certificate89H8.coreBlock24 B114 symm]
  have same : B114 = Erdos23Enumeration.matrix 8 0x4100313 := packedMatrix_eq 8 0x4100313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_114


theorem score114_25 : Erdos23Certificate89H8.block25 B114 = (-36155551342149550080000000000000) := by decide +kernel


theorem score114_26 : taggedBlock26 B114 tags114_6 = (0) := by decide +kernel


theorem score114_27 : Erdos23Certificate89H8.compressedBlock27 B114 = (-3742913952868083840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked114 : score (Erdos23Enumeration.matrix 8 0x4100313) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B114 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B114 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B114 x y = Erdos23Certificate89H8Core.B114 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B114 symmetric Erdos23Certificate89H8Core.tags114_2  Erdos23Certificate89H8Core.tags114_3  Erdos23Certificate89H8Core.tags114_4  Erdos23Certificate89H8Core.tags114_6
    Erdos23Certificate89H8Core.tagsOK114_2 Erdos23Certificate89H8Core.labelsOK114_2 Erdos23Certificate89H8Core.tagsOK114_3 Erdos23Certificate89H8Core.labelsOK114_3 Erdos23Certificate89H8Core.tagsOK114_4 Erdos23Certificate89H8Core.labelsOK114_4 Erdos23Certificate89H8Core.tagsOK114_6 Erdos23Certificate89H8Core.labelsOK114_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score114_0, Erdos23Certificate89H8Core.score114_1, Erdos23Certificate89H8Core.score114_2, Erdos23Certificate89H8Core.score114_3, Erdos23Certificate89H8Core.score114_4, Erdos23Certificate89H8Core.score114_5, Erdos23Certificate89H8Core.score114_6, Erdos23Certificate89H8Core.score114_7, Erdos23Certificate89H8Core.score114_8, Erdos23Certificate89H8Core.score114_9, Erdos23Certificate89H8Core.score114_10, Erdos23Certificate89H8Core.score114_11, Erdos23Certificate89H8Core.score114_12, Erdos23Certificate89H8Core.score114_13, Erdos23Certificate89H8Core.score114_14, Erdos23Certificate89H8Core.score114_15, Erdos23Certificate89H8Core.score114_16, Erdos23Certificate89H8Core.score114_17, Erdos23Certificate89H8Core.score114_18, Erdos23Certificate89H8Core.score114_19, Erdos23Certificate89H8Core.score114_20, Erdos23Certificate89H8Core.score114_21, Erdos23Certificate89H8Core.score114_22, Erdos23Certificate89H8Core.score114_23, Erdos23Certificate89H8Core.score114_24, Erdos23Certificate89H8Core.score114_25, Erdos23Certificate89H8Core.score114_26, Erdos23Certificate89H8Core.score114_27]
  decide +kernel

end Erdos23Certificate89H8
