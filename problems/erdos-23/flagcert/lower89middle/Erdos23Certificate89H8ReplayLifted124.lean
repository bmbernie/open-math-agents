import Erdos23Certificate89H7SmallLookup124
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B124 : Matrix 8 := fromRows 8 #[38, 73, 17, 18, 140, 1, 2, 16]

def tags124_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (1, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK124_2 : checkFootprintTags B124 2 tags124_2 = true := by decide +kernel
theorem labelsOK124_2 : checkTagLabels models2 tags124_2 = true := by decide +kernel

def tags124_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (1, [4, 7, 0]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [1, 6, 2]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (1, [4, 7, 1]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (3, [4, 2, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (3, [4, 3, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (1, [4, 7, 5]), (1, [4, 7, 6]), (0, [5, 6, 7])]
theorem tagsOK124_3 : checkFootprintTags B124 3 tags124_3 = true := by decide +kernel
theorem labelsOK124_3 : checkTagLabels models3 tags124_3 = true := by decide +kernel

def tags124_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (3, [1, 0, 6, 4]), (12, [0, 4, 7, 1]), (13, [0, 1, 6, 5]), (3, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (13, [2, 4, 7, 0]), (3, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (12, [0, 3, 4, 5]), (1, [3, 4, 0, 6]), (3, [4, 3, 7, 0]), (1, [0, 5, 3, 6]), (1, [0, 5, 3, 7]), (0, [0, 3, 6, 7]), (1, [0, 5, 4, 6]), (12, [0, 4, 7, 5]), (1, [4, 7, 0, 6]), (1, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (3, [1, 3, 6, 2]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (12, [1, 2, 4, 6]), (3, [4, 2, 7, 1]), (1, [1, 6, 2, 5]), (0, [1, 2, 5, 7]), (1, [1, 6, 2, 7]), (3, [3, 1, 4, 5]), (13, [1, 3, 4, 6]), (13, [3, 4, 7, 1]), (3, [1, 3, 6, 5]), (1, [1, 3, 5, 7]), (3, [1, 3, 6, 7]), (1, [1, 6, 4, 5]), (1, [4, 7, 1, 5]), (12, [1, 4, 7, 6]), (1, [1, 6, 5, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (11, [4, 2, 3, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (1, [2, 4, 5, 6]), (3, [4, 2, 7, 5]), (3, [4, 2, 7, 6]), (0, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (3, [4, 3, 7, 5]), (3, [4, 3, 7, 6]), (0, [3, 5, 6, 7]), (1, [4, 7, 5, 6])]
theorem tagsOK124_4 : checkFootprintTags B124 4 tags124_4 = true := by decide +kernel
theorem labelsOK124_4 : checkTagLabels models4 tags124_4 = true := by decide +kernel

def tags124_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [1, 2, 4, 3, 0, 6]), (1260, [4, 0, 1, 3, 2, 7]), (1109, [0, 1, 3, 6, 2, 5]), (77, [0, 1, 3, 2, 5, 7]), (77, [1, 0, 2, 3, 6, 7]), (1187, [0, 1, 2, 4, 6, 5]), (1110, [0, 4, 2, 7, 1, 5]), (1196, [1, 4, 2, 0, 7, 6]), (77, [0, 1, 6, 2, 5, 7]), (1187, [1, 0, 3, 4, 5, 6]), (1196, [0, 4, 3, 1, 7, 5]), (1110, [1, 4, 3, 7, 0, 6]), (77, [1, 0, 5, 3, 6, 7]), (1185, [0, 1, 4, 7, 6, 5]), (86, [0, 4, 2, 3, 5, 6]), (1110, [4, 0, 2, 5, 3, 7]), (77, [4, 2, 0, 3, 7, 6]), (3, [0, 2, 5, 3, 6, 7]), (86, [0, 4, 2, 7, 5, 6]), (76, [4, 0, 5, 3, 7, 6]), (86, [1, 4, 3, 2, 6, 5]), (77, [4, 3, 1, 2, 7, 5]), (1110, [4, 1, 3, 6, 2, 7]), (3, [1, 3, 6, 2, 5, 7]), (76, [4, 1, 6, 2, 7, 5]), (86, [1, 4, 3, 7, 6, 5]), (11, [4, 2, 3, 7, 5, 6])]
theorem tagsOK124_6 : checkFootprintTags B124 6 tags124_6 = true := by decide +kernel
theorem labelsOK124_6 : checkTagLabels models6 tags124_6 = true := by decide +kernel


theorem score124_0 : Erdos23Certificate89H8.block0 B124 = (3947430764153479680000000000000) := by decide +kernel


theorem score124_1 : fastTagged1 B124 tags124_4 + 0 = (-3104258660708105273614156903680) := by decide +kernel


theorem score124_2 : Erdos23Certificate89H8.independentPairScore B124 + (tg3 B124 tags124_6 + 0) = (0) := by decide +kernel


theorem score124_3 : fastTagged4 B124 tags124_4 + 0 = (1940370407843616744742147040640) := by decide +kernel


theorem score124_4 : taggedBlock4 B124 tags124_6 = (0) := by decide +kernel


theorem score124_5 : Erdos23Certificate89H8.block5 B124 = (351824481061320960000000000000) := by decide +kernel


theorem score124_6 : taggedBlock6 B124 tags124_6 = (-15667576452495031680000000000000) := by decide +kernel


theorem score124_7 : taggedBlock7 B124 tags124_6 = (0) := by decide +kernel


theorem score124_8 : fastTagged15 B124 tags124_4 + 0 = (0) := by decide +kernel


theorem score124_9 : taggedBlock9 B124 tags124_6 = (22089165629344007040000000000000) := by decide +kernel


theorem score124_10 : fastTagged21 B124 tags124_4 + 0 = (8172051607827354792704698344960) := by decide +kernel


theorem score124_11 : taggedBlock11 B124 tags124_6 = (1338486518400958080000000000000) := by decide +kernel


theorem score124_12 : taggedBlock12 B124 tags124_6 = (276787950648517491235911936000) := by decide +kernel


theorem score124_13 : memoGram29 B124 tags124_3 + 0 = (-4613402401168636331539069248000) := by
  have symm : Symmetric B124 := by
    change ∀ a b : Fin 8, B124 a b = B124 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B124 tags124_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B124 symm tags124_3 tagsOK124_3 labelsOK124_3,
    ← Erdos23Certificate89H8.coreBlock13 B124 symm]
  have same : B124 = Erdos23Enumeration.matrix 8 0x2010713 := packedMatrix_eq 8 0x2010713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_124


theorem score124_14 : fusedGram30 B124 tags124_4 + 0 = (3100624874341592867982688631040) := by decide +kernel


theorem score124_15 : fastTagged31 B124 tags124_4 + 0 = (-984623872624170012883141785600) := by decide +kernel


theorem score124_16 : taggedBlock16 B124 tags124_6 = (-9566573510545606922918310144000) := by decide +kernel


theorem score124_17 : memoGram37 B124 tags124_3 + 0 = (-2798524292385404595869970220800) := by
  have symm : Symmetric B124 := by
    change ∀ a b : Fin 8, B124 a b = B124 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B124 tags124_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B124 symm tags124_3 tagsOK124_3 labelsOK124_3,
    ← Erdos23Certificate89H8.coreBlock17 B124 symm]
  have same : B124 = Erdos23Enumeration.matrix 8 0x2010713 := packedMatrix_eq 8 0x2010713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_124


theorem score124_18 : taggedBlock18 B124 tags124_6 = (-1964676181195284480000000000000) := by decide +kernel


theorem score124_19 : fastTagged43 B124 tags124_4 + 0 = (-11813402230356166115857521500160) := by decide +kernel


theorem score124_20 : taggedBlock20 B124 tags124_6 = (4335588137069481600000000000000) := by decide +kernel


theorem score124_21 : memoGram48 B124 tags124_3 + 0 = (2743257590409646882109158051200) := by
  have symm : Symmetric B124 := by
    change ∀ a b : Fin 8, B124 a b = B124 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B124 tags124_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B124 symm tags124_3 tagsOK124_3 labelsOK124_3,
    ← Erdos23Certificate89H8.coreBlock21 B124 symm]
  have same : B124 = Erdos23Enumeration.matrix 8 0x2010713 := packedMatrix_eq 8 0x2010713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_124


theorem score124_22 : quadFast49 B124 tags124_2 + 0 = (-140082191384255229963357504000) := by
  have symm : Symmetric B124 := by
    change ∀ a b : Fin 8, B124 a b = B124 b a
    decide +kernel
  rw [quadFast_eq49 B124 symm tags124_2 tagsOK124_2]
  change taggedBlock22 B124 tags124_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B124 symm tags124_2 tagsOK124_2 labelsOK124_2,
    ← Erdos23Certificate89H8.coreBlock22 B124 symm]
  have same : B124 = Erdos23Enumeration.matrix 8 0x2010713 := packedMatrix_eq 8 0x2010713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_124


theorem score124_23 : taggedBlock23 B124 tags124_6 = (0) := by decide +kernel


theorem score124_24 : memoGram51 B124 tags124_2 + 0 = (2657442955485199202869802284800) := by
  have symm : Symmetric B124 := by
    change ∀ a b : Fin 8, B124 a b = B124 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B124 tags124_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B124 symm tags124_2 tagsOK124_2 labelsOK124_2,
    ← Erdos23Certificate89H8.coreBlock24 B124 symm]
  have same : B124 = Erdos23Enumeration.matrix 8 0x2010713 := packedMatrix_eq 8 0x2010713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_124


theorem score124_25 : Erdos23Certificate89H8.block25 B124 = (-2375145901914774912000000000000) := by decide +kernel


theorem score124_26 : taggedBlock26 B124 tags124_6 = (0) := by decide +kernel


theorem score124_27 : Erdos23Certificate89H8.compressedBlock27 B124 = (1937949885948384000000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked124 : score (Erdos23Enumeration.matrix 8 0x2010713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B124 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B124 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B124 x y = Erdos23Certificate89H8Core.B124 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B124 symmetric Erdos23Certificate89H8Core.tags124_2  Erdos23Certificate89H8Core.tags124_3  Erdos23Certificate89H8Core.tags124_4  Erdos23Certificate89H8Core.tags124_6
    Erdos23Certificate89H8Core.tagsOK124_2 Erdos23Certificate89H8Core.labelsOK124_2 Erdos23Certificate89H8Core.tagsOK124_3 Erdos23Certificate89H8Core.labelsOK124_3 Erdos23Certificate89H8Core.tagsOK124_4 Erdos23Certificate89H8Core.labelsOK124_4 Erdos23Certificate89H8Core.tagsOK124_6 Erdos23Certificate89H8Core.labelsOK124_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score124_0, Erdos23Certificate89H8Core.score124_1, Erdos23Certificate89H8Core.score124_2, Erdos23Certificate89H8Core.score124_3, Erdos23Certificate89H8Core.score124_4, Erdos23Certificate89H8Core.score124_5, Erdos23Certificate89H8Core.score124_6, Erdos23Certificate89H8Core.score124_7, Erdos23Certificate89H8Core.score124_8, Erdos23Certificate89H8Core.score124_9, Erdos23Certificate89H8Core.score124_10, Erdos23Certificate89H8Core.score124_11, Erdos23Certificate89H8Core.score124_12, Erdos23Certificate89H8Core.score124_13, Erdos23Certificate89H8Core.score124_14, Erdos23Certificate89H8Core.score124_15, Erdos23Certificate89H8Core.score124_16, Erdos23Certificate89H8Core.score124_17, Erdos23Certificate89H8Core.score124_18, Erdos23Certificate89H8Core.score124_19, Erdos23Certificate89H8Core.score124_20, Erdos23Certificate89H8Core.score124_21, Erdos23Certificate89H8Core.score124_22, Erdos23Certificate89H8Core.score124_23, Erdos23Certificate89H8Core.score124_24, Erdos23Certificate89H8Core.score124_25, Erdos23Certificate89H8Core.score124_26, Erdos23Certificate89H8Core.score124_27]
  decide +kernel

end Erdos23Certificate89H8
