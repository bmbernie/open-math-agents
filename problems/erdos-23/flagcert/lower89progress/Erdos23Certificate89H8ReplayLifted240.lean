import Erdos23Certificate89H7SmallLookup240
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B240 : Matrix 8 := fromRows 8 #[22, 41, 73, 134, 1, 2, 4, 8]

def tags240_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK240_2 : checkFootprintTags B240 2 tags240_2 = true := by decide +kernel
theorem labelsOK240_2 : checkTagLabels models2 tags240_2 = true := by decide +kernel

def tags240_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (1, [3, 7, 0]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [2, 6, 1]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [3, 1, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (3, [3, 2, 7]), (0, [2, 4, 5]), (1, [2, 6, 4]), (0, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (1, [3, 7, 4]), (0, [3, 5, 6]), (1, [3, 7, 5]), (1, [3, 7, 6]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK240_3 : checkFootprintTags B240 3 tags240_3 = true := by decide +kernel
theorem labelsOK240_3 : checkTagLabels models3 tags240_3 = true := by decide +kernel

def tags240_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (13, [0, 2, 6, 1]), (3, [0, 1, 2, 7]), (13, [0, 1, 3, 4]), (11, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (13, [1, 3, 7, 0]), (13, [0, 1, 5, 4]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (13, [0, 2, 3, 4]), (3, [2, 0, 3, 5]), (11, [2, 0, 3, 6]), (13, [2, 3, 7, 0]), (3, [0, 2, 4, 5]), (13, [0, 2, 6, 4]), (3, [0, 2, 4, 7]), (3, [2, 0, 6, 5]), (1, [0, 2, 5, 7]), (3, [2, 0, 6, 7]), (1, [0, 4, 3, 5]), (1, [0, 4, 3, 6]), (12, [0, 3, 7, 4]), (0, [0, 3, 5, 6]), (1, [3, 7, 0, 5]), (1, [3, 7, 0, 6]), (1, [0, 4, 5, 6]), (1, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (3, [3, 1, 2, 4]), (13, [1, 3, 2, 5]), (13, [2, 3, 1, 6]), (11, [3, 1, 2, 7]), (1, [1, 5, 2, 4]), (1, [2, 6, 1, 4]), (0, [1, 2, 4, 7]), (12, [1, 2, 6, 5]), (1, [1, 5, 2, 7]), (1, [2, 6, 1, 7]), (3, [1, 3, 5, 4]), (1, [1, 3, 4, 6]), (3, [3, 1, 7, 4]), (3, [1, 3, 5, 6]), (13, [1, 3, 7, 5]), (3, [3, 1, 7, 6]), (1, [1, 5, 4, 6]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (1, [2, 3, 4, 5]), (3, [2, 3, 6, 4]), (3, [3, 2, 7, 4]), (3, [2, 3, 6, 5]), (3, [3, 2, 7, 5]), (13, [2, 3, 7, 6]), (1, [2, 6, 4, 5]), (0, [2, 4, 5, 7]), (1, [2, 6, 4, 7]), (1, [2, 6, 5, 7]), (0, [3, 4, 5, 6]), (1, [3, 7, 4, 5]), (1, [3, 7, 4, 6]), (1, [3, 7, 5, 6]), (0, [4, 5, 6, 7])]
theorem tagsOK240_4 : checkFootprintTags B240 4 tags240_4 = true := by decide +kernel
theorem labelsOK240_4 : checkTagLabels models4 tags240_4 = true := by decide +kernel

def tags240_6 : List (RootTag 8) := [(1197, [0, 1, 3, 2, 5, 4]), (1197, [0, 2, 3, 1, 6, 4]), (1182, [0, 3, 1, 2, 7, 4]), (1182, [1, 2, 0, 3, 6, 5]), (1197, [1, 3, 2, 0, 7, 5]), (1197, [2, 3, 1, 0, 7, 6]), (1187, [0, 1, 2, 6, 5, 4]), (77, [0, 1, 5, 2, 4, 7]), (77, [0, 2, 6, 1, 4, 7]), (86, [1, 2, 0, 6, 5, 7]), (77, [1, 0, 4, 3, 5, 6]), (1187, [1, 0, 3, 7, 4, 5]), (86, [0, 3, 1, 7, 4, 6]), (77, [1, 3, 7, 0, 5, 6]), (13, [0, 1, 5, 4, 6, 7]), (77, [2, 0, 4, 3, 6, 5]), (86, [0, 3, 2, 7, 4, 5]), (1187, [2, 0, 3, 7, 4, 6]), (77, [2, 3, 7, 0, 6, 5]), (13, [0, 2, 6, 4, 5, 7]), (12, [0, 3, 7, 4, 5, 6]), (86, [1, 2, 3, 6, 5, 4]), (77, [3, 1, 5, 2, 7, 4]), (77, [3, 2, 6, 1, 7, 4]), (1187, [3, 1, 2, 6, 5, 7]), (12, [1, 2, 6, 5, 4, 7]), (13, [1, 3, 7, 5, 4, 6]), (13, [2, 3, 7, 6, 4, 5])]
theorem tagsOK240_6 : checkFootprintTags B240 6 tags240_6 = true := by decide +kernel
theorem labelsOK240_6 : checkTagLabels models6 tags240_6 = true := by decide +kernel


theorem score240_0 : Erdos23Certificate89H8.block0 B240 = (3947430764153479680000000000000) := by decide +kernel


theorem score240_1 : fastTagged1 B240 tags240_4 + 0 = (24137619538250602877616140371200) := by decide +kernel


theorem score240_2 : Erdos23Certificate89H8.independentPairScore B240 + (tg3 B240 tags240_6 + 0) = (0) := by decide +kernel


theorem score240_3 : fastTagged4 B240 tags240_4 + 0 = (-7255853967185248103140033313280) := by decide +kernel


theorem score240_4 : taggedBlock4 B240 tags240_6 = (0) := by decide +kernel


theorem score240_5 : Erdos23Certificate89H8.block5 B240 = (-361333250819735040000000000000) := by decide +kernel


theorem score240_6 : taggedBlock6 B240 tags240_6 = (-26475939570588988883995113984000) := by decide +kernel


theorem score240_7 : taggedBlock7 B240 tags240_6 = (0) := by decide +kernel


theorem score240_8 : fastTagged15 B240 tags240_4 + 0 = (25596837072876970217457806561280) := by decide +kernel


theorem score240_9 : taggedBlock9 B240 tags240_6 = (-4596492344329670400000000000000) := by decide +kernel


theorem score240_10 : fastTagged21 B240 tags240_4 + 0 = (-6279253848438426799282900915200) := by decide +kernel


theorem score240_11 : taggedBlock11 B240 tags240_6 = (0) := by decide +kernel


theorem score240_12 : taggedBlock12 B240 tags240_6 = (0) := by decide +kernel


theorem score240_13 : memoGram29 B240 tags240_3 + 0 = (3047581150141144619641090636800) := by
  have symm : Symmetric B240 := by
    change ∀ a b : Fin 8, B240 a b = B240 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B240 tags240_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B240 symm tags240_3 tagsOK240_3 labelsOK240_3,
    ← Erdos23Certificate89H8.coreBlock13 B240 symm]
  have same : B240 = Erdos23Enumeration.matrix 8 0x1020873 := packedMatrix_eq 8 0x1020873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_240


theorem score240_14 : fusedGram30 B240 tags240_4 + 0 = (-28987344431933516040236288808960) := by decide +kernel


theorem score240_15 : fastTagged31 B240 tags240_4 + 0 = (286768975243644040633070914560) := by decide +kernel


theorem score240_16 : taggedBlock16 B240 tags240_6 = (-1359871467672453120000000000000) := by decide +kernel


theorem score240_17 : memoGram37 B240 tags240_3 + 0 = (11734376803619385632059887667200) := by
  have symm : Symmetric B240 := by
    change ∀ a b : Fin 8, B240 a b = B240 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B240 tags240_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B240 symm tags240_3 tagsOK240_3 labelsOK240_3,
    ← Erdos23Certificate89H8.coreBlock17 B240 symm]
  have same : B240 = Erdos23Enumeration.matrix 8 0x1020873 := packedMatrix_eq 8 0x1020873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_240


theorem score240_18 : taggedBlock18 B240 tags240_6 = (12344144029710071040000000000000) := by decide +kernel


theorem score240_19 : fastTagged43 B240 tags240_4 + 0 = (6657098220458202139626095769600) := by decide +kernel


theorem score240_20 : taggedBlock20 B240 tags240_6 = (-30957736920134492160000000000000) := by decide +kernel


theorem score240_21 : memoGram48 B240 tags240_3 + 0 = (4139842732874815407986340364800) := by
  have symm : Symmetric B240 := by
    change ∀ a b : Fin 8, B240 a b = B240 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B240 tags240_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B240 symm tags240_3 tagsOK240_3 labelsOK240_3,
    ← Erdos23Certificate89H8.coreBlock21 B240 symm]
  have same : B240 = Erdos23Enumeration.matrix 8 0x1020873 := packedMatrix_eq 8 0x1020873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_240


theorem score240_22 : quadFast49 B240 tags240_2 + 0 = (-2479864827651154168372608384000) := by
  have symm : Symmetric B240 := by
    change ∀ a b : Fin 8, B240 a b = B240 b a
    decide +kernel
  rw [quadFast_eq49 B240 symm tags240_2 tagsOK240_2]
  change taggedBlock22 B240 tags240_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B240 symm tags240_2 tagsOK240_2 labelsOK240_2,
    ← Erdos23Certificate89H8.coreBlock22 B240 symm]
  have same : B240 = Erdos23Enumeration.matrix 8 0x1020873 := packedMatrix_eq 8 0x1020873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_240


theorem score240_23 : taggedBlock23 B240 tags240_6 = (0) := by decide +kernel


theorem score240_24 : memoGram51 B240 tags240_2 + 0 = (5444523254196469020692432102400) := by
  have symm : Symmetric B240 := by
    change ∀ a b : Fin 8, B240 a b = B240 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B240 tags240_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B240 symm tags240_2 tagsOK240_2 labelsOK240_2,
    ← Erdos23Certificate89H8.coreBlock24 B240 symm]
  have same : B240 = Erdos23Enumeration.matrix 8 0x1020873 := packedMatrix_eq 8 0x1020873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_240


theorem score240_25 : Erdos23Certificate89H8.block25 B240 = (11912899799259131904000000000000) := by decide +kernel


theorem score240_26 : taggedBlock26 B240 tags240_6 = (0) := by decide +kernel


theorem score240_27 : Erdos23Certificate89H8.compressedBlock27 B240 = (-587821972472824320000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked240 : score (Erdos23Enumeration.matrix 8 0x1020873) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B240 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B240 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B240 x y = Erdos23Certificate89H8Core.B240 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B240 symmetric Erdos23Certificate89H8Core.tags240_2  Erdos23Certificate89H8Core.tags240_3  Erdos23Certificate89H8Core.tags240_4  Erdos23Certificate89H8Core.tags240_6
    Erdos23Certificate89H8Core.tagsOK240_2 Erdos23Certificate89H8Core.labelsOK240_2 Erdos23Certificate89H8Core.tagsOK240_3 Erdos23Certificate89H8Core.labelsOK240_3 Erdos23Certificate89H8Core.tagsOK240_4 Erdos23Certificate89H8Core.labelsOK240_4 Erdos23Certificate89H8Core.tagsOK240_6 Erdos23Certificate89H8Core.labelsOK240_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score240_0, Erdos23Certificate89H8Core.score240_1, Erdos23Certificate89H8Core.score240_2, Erdos23Certificate89H8Core.score240_3, Erdos23Certificate89H8Core.score240_4, Erdos23Certificate89H8Core.score240_5, Erdos23Certificate89H8Core.score240_6, Erdos23Certificate89H8Core.score240_7, Erdos23Certificate89H8Core.score240_8, Erdos23Certificate89H8Core.score240_9, Erdos23Certificate89H8Core.score240_10, Erdos23Certificate89H8Core.score240_11, Erdos23Certificate89H8Core.score240_12, Erdos23Certificate89H8Core.score240_13, Erdos23Certificate89H8Core.score240_14, Erdos23Certificate89H8Core.score240_15, Erdos23Certificate89H8Core.score240_16, Erdos23Certificate89H8Core.score240_17, Erdos23Certificate89H8Core.score240_18, Erdos23Certificate89H8Core.score240_19, Erdos23Certificate89H8Core.score240_20, Erdos23Certificate89H8Core.score240_21, Erdos23Certificate89H8Core.score240_22, Erdos23Certificate89H8Core.score240_23, Erdos23Certificate89H8Core.score240_24, Erdos23Certificate89H8Core.score240_25, Erdos23Certificate89H8Core.score240_26, Erdos23Certificate89H8Core.score240_27]
  decide +kernel

end Erdos23Certificate89H8
