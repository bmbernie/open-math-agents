import Erdos23Certificate89H7SmallLookup107
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B107 : Matrix 8 := fromRows 8 #[6, 9, 209, 98, 36, 24, 12, 4]

def tags107_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (1, [2, 7]), (0, [3, 4]), (1, [3, 5]), (1, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK107_2 : checkFootprintTags B107 2 tags107_2 = true := by decide +kernel
theorem labelsOK107_2 : checkTagLabels models2 tags107_2 = true := by decide +kernel

def tags107_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (3, [2, 0, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (1, [3, 6, 0]), (0, [0, 3, 7]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [2, 6, 1]), (1, [2, 7, 1]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (3, [6, 2, 3]), (1, [2, 7, 3]), (3, [4, 2, 5]), (3, [2, 4, 6]), (3, [2, 4, 7]), (1, [2, 6, 5]), (1, [2, 7, 5]), (3, [2, 6, 7]), (3, [5, 3, 4]), (1, [3, 6, 4]), (0, [3, 4, 7]), (3, [3, 5, 6]), (1, [3, 5, 7]), (1, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK107_3 : checkFootprintTags B107 3 tags107_3 = true := by decide +kernel
theorem labelsOK107_3 : checkTagLabels models3 tags107_3 = true := by decide +kernel

def tags107_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (13, [0, 2, 6, 1]), (13, [0, 2, 7, 1]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (13, [1, 3, 6, 0]), (3, [1, 0, 3, 7]), (12, [0, 4, 5, 1]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (13, [2, 6, 3, 0]), (3, [2, 0, 7, 3]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (11, [2, 0, 4, 7]), (3, [2, 0, 6, 5]), (3, [2, 0, 7, 5]), (11, [2, 0, 6, 7]), (3, [5, 3, 4, 0]), (1, [3, 6, 0, 4]), (0, [0, 3, 4, 7]), (3, [3, 5, 6, 0]), (1, [3, 5, 0, 7]), (1, [3, 6, 0, 7]), (1, [4, 5, 0, 6]), (1, [4, 5, 0, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [3, 6, 2, 1]), (12, [1, 2, 7, 3]), (3, [4, 2, 5, 1]), (3, [2, 4, 6, 1]), (3, [2, 4, 7, 1]), (1, [2, 6, 1, 5]), (1, [2, 7, 1, 5]), (3, [2, 6, 7, 1]), (13, [3, 5, 4, 1]), (3, [3, 1, 6, 4]), (1, [1, 3, 4, 7]), (11, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (3, [3, 1, 6, 7]), (1, [4, 5, 1, 6]), (1, [4, 5, 1, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (13, [4, 5, 3, 2]), (13, [2, 6, 3, 4]), (3, [2, 4, 7, 3]), (13, [3, 6, 2, 5]), (12, [2, 3, 5, 7]), (13, [2, 6, 3, 7]), (13, [2, 4, 5, 6]), (13, [2, 4, 5, 7]), (11, [2, 4, 6, 7]), (3, [2, 6, 7, 5]), (13, [3, 5, 4, 6]), (3, [5, 3, 4, 7]), (1, [3, 6, 4, 7]), (3, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK107_4 : checkFootprintTags B107 4 tags107_4 = true := by decide +kernel
theorem labelsOK107_4 : checkTagLabels models4 tags107_4 = true := by decide +kernel

def tags107_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1260, [2, 1, 3, 6, 0, 4]), (1110, [2, 1, 0, 3, 4, 7]), (1260, [3, 0, 2, 6, 1, 5]), (1196, [2, 3, 1, 0, 5, 7]), (1260, [2, 1, 3, 6, 0, 7]), (1187, [2, 0, 4, 5, 1, 6]), (1187, [2, 0, 4, 5, 1, 7]), (1101, [2, 0, 1, 4, 6, 7]), (77, [2, 0, 1, 6, 7, 5]), (1187, [3, 1, 5, 4, 0, 6]), (86, [1, 5, 3, 4, 0, 7]), (13, [1, 3, 6, 0, 4, 7]), (77, [3, 1, 0, 5, 6, 7]), (12, [0, 4, 5, 1, 6, 7]), (1260, [2, 3, 5, 4, 6, 0]), (1110, [2, 5, 4, 3, 0, 7]), (1101, [2, 6, 3, 0, 4, 7]), (1110, [2, 3, 6, 5, 0, 7]), (1101, [2, 4, 5, 0, 6, 7]), (13, [3, 5, 4, 6, 0, 7]), (1260, [3, 2, 4, 5, 6, 1]), (1196, [2, 3, 5, 4, 1, 7]), (1110, [2, 3, 6, 1, 4, 7]), (1110, [3, 2, 6, 7, 1, 5]), (77, [2, 4, 5, 6, 7, 1]), (77, [3, 5, 4, 1, 6, 7]), (1260, [2, 3, 5, 4, 6, 7])]
theorem tagsOK107_6 : checkFootprintTags B107 6 tags107_6 = true := by decide +kernel
theorem labelsOK107_6 : checkTagLabels models6 tags107_6 = true := by decide +kernel


theorem score107_0 : Erdos23Certificate89H8.block0 B107 = (-8924626075477432320000000000000) := by decide +kernel


theorem score107_1 : fastTagged1 B107 tags107_4 + 0 = (-6306019007378424845782670340480) := by decide +kernel


theorem score107_2 : Erdos23Certificate89H8.independentPairScore B107 + (tg3 B107 tags107_6 + 0) = (0) := by decide +kernel


theorem score107_3 : fastTagged4 B107 tags107_4 + 0 = (1003439947085061049934352480960) := by decide +kernel


theorem score107_4 : taggedBlock4 B107 tags107_6 = (0) := by decide +kernel


theorem score107_5 : Erdos23Certificate89H8.block5 B107 = (-503964797195946240000000000000) := by decide +kernel


theorem score107_6 : taggedBlock6 B107 tags107_6 = (-10807374934126119456380794752000) := by decide +kernel


theorem score107_7 : taggedBlock7 B107 tags107_6 = (-5436722815121358623723946624000) := by decide +kernel


theorem score107_8 : fastTagged15 B107 tags107_4 + 0 = (0) := by decide +kernel


theorem score107_9 : taggedBlock9 B107 tags107_6 = (-1444012340812493760000000000000) := by decide +kernel


theorem score107_10 : fastTagged21 B107 tags107_4 + 0 = (5644423539151512841939528465920) := by decide +kernel


theorem score107_11 : taggedBlock11 B107 tags107_6 = (0) := by decide +kernel


theorem score107_12 : taggedBlock12 B107 tags107_6 = (2820015498172840657823504448000) := by decide +kernel


theorem score107_13 : memoGram29 B107 tags107_3 + 0 = (-836788114364872971192082329600) := by
  have symm : Symmetric B107 := by
    change ∀ a b : Fin 8, B107 a b = B107 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B107 tags107_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B107 symm tags107_3 tagsOK107_3 labelsOK107_3,
    ← Erdos23Certificate89H8.coreBlock13 B107 symm]
  have same : B107 = Erdos23Enumeration.matrix 8 0x866113 := packedMatrix_eq 8 0x866113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_107


theorem score107_14 : fusedGram30 B107 tags107_4 + 0 = (3856106715873185327166201093120) := by decide +kernel


theorem score107_15 : fastTagged31 B107 tags107_4 + 0 = (2428917449464279019275612154880) := by decide +kernel


theorem score107_16 : taggedBlock16 B107 tags107_6 = (0) := by decide +kernel


theorem score107_17 : memoGram37 B107 tags107_3 + 0 = (-1887301724242172681317522032000) := by
  have symm : Symmetric B107 := by
    change ∀ a b : Fin 8, B107 a b = B107 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B107 tags107_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B107 symm tags107_3 tagsOK107_3 labelsOK107_3,
    ← Erdos23Certificate89H8.coreBlock17 B107 symm]
  have same : B107 = Erdos23Enumeration.matrix 8 0x866113 := packedMatrix_eq 8 0x866113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_107


theorem score107_18 : taggedBlock18 B107 tags107_6 = (-9326606382208906560000000000000) := by decide +kernel


theorem score107_19 : fastTagged43 B107 tags107_4 + 0 = (2626080647682856240766159424000) := by decide +kernel


theorem score107_20 : taggedBlock20 B107 tags107_6 = (20688382973266525440000000000000) := by decide +kernel


theorem score107_21 : memoGram48 B107 tags107_3 + 0 = (-1714400985008255660352014486400) := by
  have symm : Symmetric B107 := by
    change ∀ a b : Fin 8, B107 a b = B107 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B107 tags107_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B107 symm tags107_3 tagsOK107_3 labelsOK107_3,
    ← Erdos23Certificate89H8.coreBlock21 B107 symm]
  have same : B107 = Erdos23Enumeration.matrix 8 0x866113 := packedMatrix_eq 8 0x866113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_107


theorem score107_22 : quadFast49 B107 tags107_2 + 0 = (-797551984752724485739312704000) := by
  have symm : Symmetric B107 := by
    change ∀ a b : Fin 8, B107 a b = B107 b a
    decide +kernel
  rw [quadFast_eq49 B107 symm tags107_2 tagsOK107_2]
  change taggedBlock22 B107 tags107_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B107 symm tags107_2 tagsOK107_2 labelsOK107_2,
    ← Erdos23Certificate89H8.coreBlock22 B107 symm]
  have same : B107 = Erdos23Enumeration.matrix 8 0x866113 := packedMatrix_eq 8 0x866113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_107


theorem score107_23 : taggedBlock23 B107 tags107_6 = (0) := by decide +kernel


theorem score107_24 : memoGram51 B107 tags107_2 + 0 = (-2117543847399756961394799744000) := by
  have symm : Symmetric B107 := by
    change ∀ a b : Fin 8, B107 a b = B107 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B107 tags107_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B107 symm tags107_2 tagsOK107_2 labelsOK107_2,
    ← Erdos23Certificate89H8.coreBlock24 B107 symm]
  have same : B107 = Erdos23Enumeration.matrix 8 0x866113 := packedMatrix_eq 8 0x866113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_107


theorem score107_25 : Erdos23Certificate89H8.block25 B107 = (10999913118714317952000000000000) := by decide +kernel


theorem score107_26 : taggedBlock26 B107 tags107_6 = (0) := by decide +kernel


theorem score107_27 : Erdos23Certificate89H8.compressedBlock27 B107 = (-80188668425638080000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked107 : score (Erdos23Enumeration.matrix 8 0x866113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B107 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B107 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B107 x y = Erdos23Certificate89H8Core.B107 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B107 symmetric Erdos23Certificate89H8Core.tags107_2  Erdos23Certificate89H8Core.tags107_3  Erdos23Certificate89H8Core.tags107_4  Erdos23Certificate89H8Core.tags107_6
    Erdos23Certificate89H8Core.tagsOK107_2 Erdos23Certificate89H8Core.labelsOK107_2 Erdos23Certificate89H8Core.tagsOK107_3 Erdos23Certificate89H8Core.labelsOK107_3 Erdos23Certificate89H8Core.tagsOK107_4 Erdos23Certificate89H8Core.labelsOK107_4 Erdos23Certificate89H8Core.tagsOK107_6 Erdos23Certificate89H8Core.labelsOK107_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score107_0, Erdos23Certificate89H8Core.score107_1, Erdos23Certificate89H8Core.score107_2, Erdos23Certificate89H8Core.score107_3, Erdos23Certificate89H8Core.score107_4, Erdos23Certificate89H8Core.score107_5, Erdos23Certificate89H8Core.score107_6, Erdos23Certificate89H8Core.score107_7, Erdos23Certificate89H8Core.score107_8, Erdos23Certificate89H8Core.score107_9, Erdos23Certificate89H8Core.score107_10, Erdos23Certificate89H8Core.score107_11, Erdos23Certificate89H8Core.score107_12, Erdos23Certificate89H8Core.score107_13, Erdos23Certificate89H8Core.score107_14, Erdos23Certificate89H8Core.score107_15, Erdos23Certificate89H8Core.score107_16, Erdos23Certificate89H8Core.score107_17, Erdos23Certificate89H8Core.score107_18, Erdos23Certificate89H8Core.score107_19, Erdos23Certificate89H8Core.score107_20, Erdos23Certificate89H8Core.score107_21, Erdos23Certificate89H8Core.score107_22, Erdos23Certificate89H8Core.score107_23, Erdos23Certificate89H8Core.score107_24, Erdos23Certificate89H8Core.score107_25, Erdos23Certificate89H8Core.score107_26, Erdos23Certificate89H8Core.score107_27]
  decide +kernel

end Erdos23Certificate89H8
