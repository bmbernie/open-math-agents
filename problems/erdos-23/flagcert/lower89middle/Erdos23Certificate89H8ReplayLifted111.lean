import Erdos23Certificate89H7SmallLookup111
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B111 : Matrix 8 := fromRows 8 #[6, 9, 17, 18, 12, 0, 0, 0]

def tags111_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK111_2 : checkFootprintTags B111 2 tags111_2 = true := by decide +kernel
theorem labelsOK111_2 : checkTagLabels models2 tags111_2 = true := by decide +kernel

def tags111_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK111_3 : checkFootprintTags B111 3 tags111_3 = true := by decide +kernel
theorem labelsOK111_3 : checkTagLabels models3 tags111_3 = true := by decide +kernel

def tags111_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (3, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (1, [0, 1, 4, 5]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (1, [0, 2, 3, 5]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (3, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (3, [3, 1, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (1, [1, 3, 5, 6]), (1, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (1, [2, 4, 5, 6]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK111_4 : checkFootprintTags B111 4 tags111_4 = true := by decide +kernel
theorem labelsOK111_4 : checkTagLabels models4 tags111_4 = true := by decide +kernel

def tags111_6 : List (RootTag 8) := [(236, [0, 3, 4, 2, 1, 5]), (236, [0, 3, 4, 2, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (13, [0, 1, 3, 2, 5, 6]), (13, [0, 1, 3, 2, 5, 7]), (13, [0, 1, 3, 2, 6, 7]), (13, [0, 2, 4, 1, 5, 6]), (13, [0, 2, 4, 1, 5, 7]), (13, [0, 2, 4, 1, 6, 7]), (3, [0, 1, 2, 5, 6, 7]), (13, [1, 3, 4, 0, 5, 6]), (13, [1, 3, 4, 0, 5, 7]), (13, [1, 3, 4, 0, 6, 7]), (3, [1, 0, 3, 5, 6, 7]), (1, [0, 1, 4, 5, 6, 7]), (13, [2, 4, 3, 0, 5, 6]), (13, [2, 4, 3, 0, 5, 7]), (13, [2, 4, 3, 0, 6, 7]), (1, [0, 2, 3, 5, 6, 7]), (3, [2, 0, 4, 5, 6, 7]), (1, [3, 4, 0, 5, 6, 7]), (13, [3, 4, 2, 1, 5, 6]), (13, [3, 4, 2, 1, 5, 7]), (13, [3, 4, 2, 1, 6, 7]), (1, [1, 3, 2, 5, 6, 7]), (1, [2, 4, 1, 5, 6, 7]), (3, [3, 1, 4, 5, 6, 7]), (3, [4, 2, 3, 5, 6, 7])]
theorem tagsOK111_6 : checkFootprintTags B111 6 tags111_6 = true := by decide +kernel
theorem labelsOK111_6 : checkTagLabels models6 tags111_6 = true := by decide +kernel


theorem score111_0 : Erdos23Certificate89H8.block0 B111 = (42563601283046215680000000000000) := by decide +kernel


theorem score111_1 : fastTagged1 B111 tags111_4 + 0 = (0) := by decide +kernel


theorem score111_2 : Erdos23Certificate89H8.independentPairScore B111 + (tg3 B111 tags111_6 + 0) = (0) := by decide +kernel


theorem score111_3 : fastTagged4 B111 tags111_4 + 0 = (40505231792521841555995513344000) := by decide +kernel


theorem score111_4 : taggedBlock4 B111 tags111_6 = (0) := by decide +kernel


theorem score111_5 : Erdos23Certificate89H8.block5 B111 = (0) := by decide +kernel


theorem score111_6 : taggedBlock6 B111 tags111_6 = (261509951111465548800000000000000) := by decide +kernel


theorem score111_7 : taggedBlock7 B111 tags111_6 = (0) := by decide +kernel


theorem score111_8 : fastTagged15 B111 tags111_4 + 0 = (0) := by decide +kernel


theorem score111_9 : taggedBlock9 B111 tags111_6 = (-38065454270384587200000000000000) := by decide +kernel


theorem score111_10 : fastTagged21 B111 tags111_4 + 0 = (-28686175456111050515468624640000) := by decide +kernel


theorem score111_11 : taggedBlock11 B111 tags111_6 = (-155045773560807360000000000000000) := by decide +kernel


theorem score111_12 : taggedBlock12 B111 tags111_6 = (0) := by decide +kernel


theorem score111_13 : memoGram29 B111 tags111_3 + 0 = (-7239457404152168236510924224000) := by
  have symm : Symmetric B111 := by
    change ∀ a b : Fin 8, B111 a b = B111 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B111 tags111_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B111 symm tags111_3 tagsOK111_3 labelsOK111_3,
    ← Erdos23Certificate89H8.coreBlock13 B111 symm]
  have same : B111 = Erdos23Enumeration.matrix 8 0x313 := packedMatrix_eq 8 0x313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_111


theorem score111_14 : fusedGram30 B111 tags111_4 + 0 = (76653732641563034220789927878400) := by decide +kernel


theorem score111_15 : fastTagged31 B111 tags111_4 + 0 = (0) := by decide +kernel


theorem score111_16 : taggedBlock16 B111 tags111_6 = (0) := by decide +kernel


theorem score111_17 : memoGram37 B111 tags111_3 + 0 = (-6674090709964858607926810080000) := by
  have symm : Symmetric B111 := by
    change ∀ a b : Fin 8, B111 a b = B111 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B111 tags111_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B111 symm tags111_3 tagsOK111_3 labelsOK111_3,
    ← Erdos23Certificate89H8.coreBlock17 B111 symm]
  have same : B111 = Erdos23Enumeration.matrix 8 0x313 := packedMatrix_eq 8 0x313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_111


theorem score111_18 : taggedBlock18 B111 tags111_6 = (0) := by decide +kernel


theorem score111_19 : fastTagged43 B111 tags111_4 + 0 = (-187241321766332821417951024627200) := by decide +kernel


theorem score111_20 : taggedBlock20 B111 tags111_6 = (0) := by decide +kernel


theorem score111_21 : memoGram48 B111 tags111_3 + 0 = (3768246925111718956158026544000) := by
  have symm : Symmetric B111 := by
    change ∀ a b : Fin 8, B111 a b = B111 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B111 tags111_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B111 symm tags111_3 tagsOK111_3 labelsOK111_3,
    ← Erdos23Certificate89H8.coreBlock21 B111 symm]
  have same : B111 = Erdos23Enumeration.matrix 8 0x313 := packedMatrix_eq 8 0x313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_111


theorem score111_22 : quadFast49 B111 tags111_2 + 0 = (8422307432243879677020524160000) := by
  have symm : Symmetric B111 := by
    change ∀ a b : Fin 8, B111 a b = B111 b a
    decide +kernel
  rw [quadFast_eq49 B111 symm tags111_2 tagsOK111_2]
  change taggedBlock22 B111 tags111_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B111 symm tags111_2 tagsOK111_2 labelsOK111_2,
    ← Erdos23Certificate89H8.coreBlock22 B111 symm]
  have same : B111 = Erdos23Enumeration.matrix 8 0x313 := packedMatrix_eq 8 0x313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_111


theorem score111_23 : taggedBlock23 B111 tags111_6 = (0) := by decide +kernel


theorem score111_24 : memoGram51 B111 tags111_2 + 0 = (-3912266030531927539011289056000) := by
  have symm : Symmetric B111 := by
    change ∀ a b : Fin 8, B111 a b = B111 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B111 tags111_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B111 symm tags111_2 tagsOK111_2 labelsOK111_2,
    ← Erdos23Certificate89H8.coreBlock24 B111 symm]
  have same : B111 = Erdos23Enumeration.matrix 8 0x313 := packedMatrix_eq 8 0x313
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_111


theorem score111_25 : Erdos23Certificate89H8.block25 B111 = (-14343627003909920640000000000000) := by decide +kernel


theorem score111_26 : taggedBlock26 B111 tags111_6 = (0) := by decide +kernel


theorem score111_27 : Erdos23Certificate89H8.compressedBlock27 B111 = (7701751327657685760000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked111 : score (Erdos23Enumeration.matrix 8 0x313) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B111 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B111 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B111 x y = Erdos23Certificate89H8Core.B111 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B111 symmetric Erdos23Certificate89H8Core.tags111_2  Erdos23Certificate89H8Core.tags111_3  Erdos23Certificate89H8Core.tags111_4  Erdos23Certificate89H8Core.tags111_6
    Erdos23Certificate89H8Core.tagsOK111_2 Erdos23Certificate89H8Core.labelsOK111_2 Erdos23Certificate89H8Core.tagsOK111_3 Erdos23Certificate89H8Core.labelsOK111_3 Erdos23Certificate89H8Core.tagsOK111_4 Erdos23Certificate89H8Core.labelsOK111_4 Erdos23Certificate89H8Core.tagsOK111_6 Erdos23Certificate89H8Core.labelsOK111_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score111_0, Erdos23Certificate89H8Core.score111_1, Erdos23Certificate89H8Core.score111_2, Erdos23Certificate89H8Core.score111_3, Erdos23Certificate89H8Core.score111_4, Erdos23Certificate89H8Core.score111_5, Erdos23Certificate89H8Core.score111_6, Erdos23Certificate89H8Core.score111_7, Erdos23Certificate89H8Core.score111_8, Erdos23Certificate89H8Core.score111_9, Erdos23Certificate89H8Core.score111_10, Erdos23Certificate89H8Core.score111_11, Erdos23Certificate89H8Core.score111_12, Erdos23Certificate89H8Core.score111_13, Erdos23Certificate89H8Core.score111_14, Erdos23Certificate89H8Core.score111_15, Erdos23Certificate89H8Core.score111_16, Erdos23Certificate89H8Core.score111_17, Erdos23Certificate89H8Core.score111_18, Erdos23Certificate89H8Core.score111_19, Erdos23Certificate89H8Core.score111_20, Erdos23Certificate89H8Core.score111_21, Erdos23Certificate89H8Core.score111_22, Erdos23Certificate89H8Core.score111_23, Erdos23Certificate89H8Core.score111_24, Erdos23Certificate89H8Core.score111_25, Erdos23Certificate89H8Core.score111_26, Erdos23Certificate89H8Core.score111_27]
  decide +kernel

end Erdos23Certificate89H8
