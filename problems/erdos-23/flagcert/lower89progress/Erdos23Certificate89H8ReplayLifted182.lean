import Erdos23Certificate89H7SmallLookup182
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B182 : Matrix 8 := fromRows 8 #[22, 41, 73, 134, 97, 146, 20, 40]

def tags182_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (1, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK182_2 : checkFootprintTags B182 2 tags182_2 = true := by decide +kernel
theorem labelsOK182_2 : checkTagLabels models2 tags182_2 = true := by decide +kernel

def tags182_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [3, 7, 0]), (3, [4, 0, 5]), (3, [4, 0, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (1, [5, 7, 0]), (0, [0, 6, 7]), (3, [3, 1, 2]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [2, 6, 1]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [3, 1, 7]), (3, [5, 1, 4]), (1, [4, 6, 1]), (0, [1, 4, 7]), (1, [1, 5, 6]), (3, [5, 1, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (3, [3, 2, 7]), (1, [4, 5, 2]), (3, [6, 2, 4]), (0, [2, 4, 7]), (1, [2, 6, 5]), (1, [5, 7, 2]), (1, [2, 6, 7]), (1, [4, 5, 3]), (1, [4, 6, 3]), (1, [3, 7, 4]), (0, [3, 5, 6]), (3, [7, 3, 5]), (1, [3, 7, 6]), (3, [4, 5, 6]), (3, [5, 4, 7]), (1, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK182_3 : checkFootprintTags B182 3 tags182_3 = true := by decide +kernel
theorem labelsOK182_3 : checkTagLabels models3 tags182_3 = true := by decide +kernel

def tags182_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (13, [0, 2, 6, 1]), (3, [0, 1, 2, 7]), (13, [0, 1, 3, 4]), (11, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (13, [1, 3, 7, 0]), (30, [0, 5, 1, 4]), (13, [0, 4, 6, 1]), (3, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (13, [1, 5, 7, 0]), (1, [0, 1, 6, 7]), (13, [0, 2, 3, 4]), (3, [2, 0, 3, 5]), (11, [2, 0, 3, 6]), (13, [2, 3, 7, 0]), (13, [0, 4, 5, 2]), (30, [0, 6, 2, 4]), (3, [0, 2, 4, 7]), (3, [2, 0, 6, 5]), (12, [0, 5, 7, 2]), (3, [2, 0, 6, 7]), (3, [4, 0, 5, 3]), (3, [4, 0, 6, 3]), (12, [0, 3, 7, 4]), (0, [0, 3, 5, 6]), (3, [7, 3, 5, 0]), (1, [3, 7, 0, 6]), (11, [4, 0, 5, 6]), (13, [4, 5, 7, 0]), (3, [4, 0, 6, 7]), (1, [5, 7, 0, 6]), (3, [3, 1, 2, 4]), (13, [1, 3, 2, 5]), (13, [2, 3, 1, 6]), (11, [3, 1, 2, 7]), (3, [5, 1, 4, 2]), (3, [6, 2, 4, 1]), (0, [1, 2, 4, 7]), (12, [1, 2, 6, 5]), (3, [5, 1, 7, 2]), (1, [2, 6, 1, 7]), (13, [1, 5, 4, 3]), (12, [1, 4, 6, 3]), (3, [3, 1, 7, 4]), (3, [1, 3, 5, 6]), (30, [1, 7, 3, 5]), (3, [3, 1, 7, 6]), (13, [4, 5, 1, 6]), (11, [5, 1, 4, 7]), (1, [4, 6, 1, 7]), (3, [5, 1, 7, 6]), (12, [2, 4, 5, 3]), (13, [2, 6, 4, 3]), (3, [3, 2, 7, 4]), (3, [2, 3, 6, 5]), (13, [3, 7, 5, 2]), (13, [2, 3, 7, 6]), (13, [4, 6, 2, 5]), (3, [5, 4, 7, 2]), (3, [6, 2, 4, 7]), (12, [2, 5, 7, 6]), (3, [4, 5, 6, 3]), (13, [5, 7, 3, 4]), (12, [3, 4, 6, 7]), (3, [7, 3, 5, 6]), (13, [4, 5, 7, 6])]
theorem tagsOK182_4 : checkFootprintTags B182 4 tags182_4 = true := by decide +kernel
theorem labelsOK182_4 : checkTagLabels models4 tags182_4 = true := by decide +kernel

def tags182_6 : List (RootTag 8) := [(3448, [0, 3, 5, 1, 4, 2]), (3448, [0, 3, 6, 2, 4, 1]), (1182, [0, 3, 1, 2, 7, 4]), (1182, [1, 2, 0, 3, 6, 5]), (3448, [1, 2, 7, 3, 5, 0]), (1197, [2, 3, 1, 0, 7, 6]), (3448, [0, 5, 6, 4, 2, 1]), (1182, [0, 5, 1, 4, 7, 2]), (94, [0, 6, 2, 4, 1, 7]), (1196, [2, 5, 1, 0, 7, 6]), (1182, [1, 4, 0, 5, 6, 3]), (3448, [1, 4, 7, 5, 3, 0]), (1196, [3, 4, 0, 1, 6, 7]), (94, [1, 7, 3, 5, 0, 6]), (1197, [4, 5, 1, 0, 7, 6]), (1182, [2, 4, 0, 6, 5, 3]), (3440, [0, 3, 5, 7, 4, 2]), (3298, [2, 4, 3, 7, 0, 6]), (1110, [2, 7, 3, 5, 0, 6]), (3298, [4, 2, 5, 7, 0, 6]), (1110, [4, 7, 5, 3, 0, 6]), (3440, [1, 2, 4, 6, 5, 3]), (1182, [3, 5, 1, 7, 4, 2]), (1110, [3, 6, 2, 4, 1, 7]), (3298, [3, 5, 2, 6, 1, 7]), (1110, [5, 6, 4, 2, 1, 7]), (3298, [5, 3, 4, 6, 1, 7]), (3440, [2, 4, 7, 5, 3, 6])]
theorem tagsOK182_6 : checkFootprintTags B182 6 tags182_6 = true := by decide +kernel
theorem labelsOK182_6 : checkTagLabels models6 tags182_6 = true := by decide +kernel


theorem score182_0 : Erdos23Certificate89H8.block0 B182 = (-34668739754739256320000000000000) := by decide +kernel


theorem score182_1 : fastTagged1 B182 tags182_4 + 0 = (-19294105397024012744555710122240) := by decide +kernel


theorem score182_2 : Erdos23Certificate89H8.independentPairScore B182 + (tg3 B182 tags182_6 + 0) = (0) := by decide +kernel


theorem score182_3 : fastTagged4 B182 tags182_4 + 0 = (971207185827726856578267371520) := by decide +kernel


theorem score182_4 : taggedBlock4 B182 tags182_6 = (0) := by decide +kernel


theorem score182_5 : Erdos23Certificate89H8.block5 B182 = (218701704443523840000000000000) := by decide +kernel


theorem score182_6 : taggedBlock6 B182 tags182_6 = (82999435686605686850567099904000) := by decide +kernel


theorem score182_7 : taggedBlock7 B182 tags182_6 = (-24496535928987713478728332800000) := by decide +kernel


theorem score182_8 : fastTagged15 B182 tags182_4 + 0 = (-26189177915733760755567145486080) := by decide +kernel


theorem score182_9 : taggedBlock9 B182 tags182_6 = (30813520578798545280000000000000) := by decide +kernel


theorem score182_10 : fastTagged21 B182 tags182_4 + 0 = (-6509322628211386769355559503360) := by decide +kernel


theorem score182_11 : taggedBlock11 B182 tags182_6 = (77435365814596873679140613376000) := by decide +kernel


theorem score182_12 : taggedBlock12 B182 tags182_6 = (2035569188794895814329748864000) := by decide +kernel


theorem score182_13 : memoGram29 B182 tags182_3 + 0 = (-2066786520940255480232434444800) := by
  have symm : Symmetric B182 := by
    change ∀ a b : Fin 8, B182 a b = B182 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B182 tags182_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B182 symm tags182_3 tagsOK182_3 labelsOK182_3,
    ← Erdos23Certificate89H8.coreBlock13 B182 symm]
  have same : B182 = Erdos23Enumeration.matrix 8 0x50a4873 := packedMatrix_eq 8 0x50a4873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_182


theorem score182_14 : fusedGram30 B182 tags182_4 + 0 = (573037078604608203483158553600) := by decide +kernel


theorem score182_15 : fastTagged31 B182 tags182_4 + 0 = (-12405800307884164301232494215680) := by decide +kernel


theorem score182_16 : taggedBlock16 B182 tags182_6 = (-1653997672977471360000000000000) := by decide +kernel


theorem score182_17 : memoGram37 B182 tags182_3 + 0 = (-9161248205439507549442833100800) := by
  have symm : Symmetric B182 := by
    change ∀ a b : Fin 8, B182 a b = B182 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B182 tags182_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B182 symm tags182_3 tagsOK182_3 labelsOK182_3,
    ← Erdos23Certificate89H8.coreBlock17 B182 symm]
  have same : B182 = Erdos23Enumeration.matrix 8 0x50a4873 := packedMatrix_eq 8 0x50a4873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_182


theorem score182_18 : taggedBlock18 B182 tags182_6 = (-6359136516213465600000000000000) := by decide +kernel


theorem score182_19 : fastTagged43 B182 tags182_4 + 0 = (-8202620645661063524880037294080) := by decide +kernel


theorem score182_20 : taggedBlock20 B182 tags182_6 = (-4164371585308408320000000000000) := by decide +kernel


theorem score182_21 : memoGram48 B182 tags182_3 + 0 = (-4228942563286548189392931667200) := by
  have symm : Symmetric B182 := by
    change ∀ a b : Fin 8, B182 a b = B182 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B182 tags182_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B182 symm tags182_3 tagsOK182_3 labelsOK182_3,
    ← Erdos23Certificate89H8.coreBlock21 B182 symm]
  have same : B182 = Erdos23Enumeration.matrix 8 0x50a4873 := packedMatrix_eq 8 0x50a4873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_182


theorem score182_22 : quadFast49 B182 tags182_2 + 0 = (-16275827780085839762101181184000) := by
  have symm : Symmetric B182 := by
    change ∀ a b : Fin 8, B182 a b = B182 b a
    decide +kernel
  rw [quadFast_eq49 B182 symm tags182_2 tagsOK182_2]
  change taggedBlock22 B182 tags182_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B182 symm tags182_2 tagsOK182_2 labelsOK182_2,
    ← Erdos23Certificate89H8.coreBlock22 B182 symm]
  have same : B182 = Erdos23Enumeration.matrix 8 0x50a4873 := packedMatrix_eq 8 0x50a4873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_182


theorem score182_23 : taggedBlock23 B182 tags182_6 = (0) := by decide +kernel


theorem score182_24 : memoGram51 B182 tags182_2 + 0 = (2112695258359545761443198272000) := by
  have symm : Symmetric B182 := by
    change ∀ a b : Fin 8, B182 a b = B182 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B182 tags182_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B182 symm tags182_2 tagsOK182_2 labelsOK182_2,
    ← Erdos23Certificate89H8.coreBlock24 B182 symm]
  have same : B182 = Erdos23Enumeration.matrix 8 0x50a4873 := packedMatrix_eq 8 0x50a4873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_182


theorem score182_25 : Erdos23Certificate89H8.block25 B182 = (-21995991424933473024000000000000) := by decide +kernel


theorem score182_26 : taggedBlock26 B182 tags182_6 = (0) := by decide +kernel


theorem score182_27 : Erdos23Certificate89H8.compressedBlock27 B182 = (410461894571541120000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked182 : score (Erdos23Enumeration.matrix 8 0x50a4873) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B182 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B182 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B182 x y = Erdos23Certificate89H8Core.B182 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B182 symmetric Erdos23Certificate89H8Core.tags182_2  Erdos23Certificate89H8Core.tags182_3  Erdos23Certificate89H8Core.tags182_4  Erdos23Certificate89H8Core.tags182_6
    Erdos23Certificate89H8Core.tagsOK182_2 Erdos23Certificate89H8Core.labelsOK182_2 Erdos23Certificate89H8Core.tagsOK182_3 Erdos23Certificate89H8Core.labelsOK182_3 Erdos23Certificate89H8Core.tagsOK182_4 Erdos23Certificate89H8Core.labelsOK182_4 Erdos23Certificate89H8Core.tagsOK182_6 Erdos23Certificate89H8Core.labelsOK182_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score182_0, Erdos23Certificate89H8Core.score182_1, Erdos23Certificate89H8Core.score182_2, Erdos23Certificate89H8Core.score182_3, Erdos23Certificate89H8Core.score182_4, Erdos23Certificate89H8Core.score182_5, Erdos23Certificate89H8Core.score182_6, Erdos23Certificate89H8Core.score182_7, Erdos23Certificate89H8Core.score182_8, Erdos23Certificate89H8Core.score182_9, Erdos23Certificate89H8Core.score182_10, Erdos23Certificate89H8Core.score182_11, Erdos23Certificate89H8Core.score182_12, Erdos23Certificate89H8Core.score182_13, Erdos23Certificate89H8Core.score182_14, Erdos23Certificate89H8Core.score182_15, Erdos23Certificate89H8Core.score182_16, Erdos23Certificate89H8Core.score182_17, Erdos23Certificate89H8Core.score182_18, Erdos23Certificate89H8Core.score182_19, Erdos23Certificate89H8Core.score182_20, Erdos23Certificate89H8Core.score182_21, Erdos23Certificate89H8Core.score182_22, Erdos23Certificate89H8Core.score182_23, Erdos23Certificate89H8Core.score182_24, Erdos23Certificate89H8Core.score182_25, Erdos23Certificate89H8Core.score182_26, Erdos23Certificate89H8Core.score182_27]
  decide +kernel

end Erdos23Certificate89H8
