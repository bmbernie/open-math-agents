import Erdos23Certificate89H7SmallLookup242
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B242 : Matrix 8 := fromRows 8 #[22, 41, 73, 6, 1, 130, 4, 32]

def tags242_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK242_2 : checkFootprintTags B242 2 tags242_2 = true := by decide +kernel
theorem labelsOK242_2 : checkTagLabels models2 tags242_2 = true := by decide +kernel

def tags242_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (1, [0, 4, 3]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (1, [5, 7, 0]), (0, [0, 6, 7]), (3, [3, 1, 2]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [2, 6, 1]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (3, [5, 1, 7]), (0, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (1, [2, 3, 7]), (0, [2, 4, 5]), (1, [2, 6, 4]), (0, [2, 4, 7]), (1, [2, 6, 5]), (1, [5, 7, 2]), (1, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (1, [5, 7, 3]), (0, [3, 6, 7]), (0, [4, 5, 6]), (1, [5, 7, 4]), (0, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK242_3 : checkFootprintTags B242 3 tags242_3 = true := by decide +kernel
theorem labelsOK242_3 : checkTagLabels models3 tags242_3 = true := by decide +kernel

def tags242_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (13, [0, 2, 6, 1]), (3, [0, 1, 2, 7]), (13, [0, 1, 3, 4]), (11, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (13, [0, 1, 5, 4]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (13, [1, 5, 7, 0]), (1, [0, 1, 6, 7]), (13, [0, 2, 3, 4]), (3, [2, 0, 3, 5]), (11, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (3, [0, 2, 4, 5]), (13, [0, 2, 6, 4]), (3, [0, 2, 4, 7]), (3, [2, 0, 6, 5]), (12, [0, 5, 7, 2]), (3, [2, 0, 6, 7]), (1, [0, 4, 3, 5]), (1, [0, 4, 3, 6]), (1, [0, 4, 3, 7]), (0, [0, 3, 5, 6]), (1, [5, 7, 0, 3]), (0, [0, 3, 6, 7]), (1, [0, 4, 5, 6]), (12, [0, 5, 7, 4]), (1, [0, 4, 6, 7]), (1, [5, 7, 0, 6]), (3, [3, 1, 2, 4]), (13, [1, 3, 2, 5]), (13, [2, 3, 1, 6]), (3, [3, 1, 2, 7]), (1, [1, 5, 2, 4]), (1, [2, 6, 1, 4]), (0, [1, 2, 4, 7]), (12, [1, 2, 6, 5]), (3, [5, 1, 7, 2]), (1, [2, 6, 1, 7]), (3, [1, 3, 5, 4]), (1, [1, 3, 4, 6]), (1, [1, 3, 4, 7]), (3, [1, 3, 5, 6]), (13, [1, 5, 7, 3]), (1, [1, 3, 6, 7]), (1, [1, 5, 4, 6]), (3, [5, 1, 7, 4]), (0, [1, 4, 6, 7]), (3, [5, 1, 7, 6]), (1, [2, 3, 4, 5]), (3, [2, 3, 6, 4]), (1, [2, 3, 4, 7]), (3, [2, 3, 6, 5]), (12, [2, 5, 7, 3]), (3, [2, 3, 6, 7]), (1, [2, 6, 4, 5]), (1, [5, 7, 2, 4]), (1, [2, 6, 4, 7]), (12, [2, 5, 7, 6]), (0, [3, 4, 5, 6]), (1, [5, 7, 3, 4]), (0, [3, 4, 6, 7]), (1, [5, 7, 3, 6]), (1, [5, 7, 4, 6])]
theorem tagsOK242_4 : checkFootprintTags B242 4 tags242_4 = true := by decide +kernel
theorem labelsOK242_4 : checkTagLabels models4 tags242_4 = true := by decide +kernel

def tags242_6 : List (RootTag 8) := [(1197, [0, 1, 3, 2, 5, 4]), (1197, [0, 2, 3, 1, 6, 4]), (94, [0, 3, 1, 2, 4, 7]), (1182, [1, 2, 0, 3, 6, 5]), (3298, [1, 2, 5, 7, 0, 3]), (94, [2, 1, 0, 3, 6, 7]), (1187, [0, 1, 2, 6, 5, 4]), (1110, [0, 5, 1, 7, 2, 4]), (77, [0, 2, 6, 1, 4, 7]), (1196, [2, 5, 1, 0, 7, 6]), (77, [1, 0, 4, 3, 5, 6]), (1187, [1, 0, 5, 7, 4, 3]), (13, [0, 1, 3, 4, 6, 7]), (77, [1, 5, 7, 0, 3, 6]), (86, [0, 5, 1, 7, 4, 6]), (77, [2, 0, 4, 3, 6, 5]), (1185, [0, 2, 5, 7, 3, 4]), (77, [2, 0, 4, 3, 6, 7]), (1100, [2, 5, 7, 0, 3, 6]), (1185, [0, 2, 5, 7, 6, 4]), (12, [0, 5, 7, 4, 3, 6]), (86, [1, 2, 3, 6, 5, 4]), (86, [3, 5, 1, 7, 2, 4]), (13, [2, 3, 1, 6, 4, 7]), (1196, [2, 5, 1, 3, 7, 6]), (76, [5, 2, 6, 1, 7, 4]), (13, [1, 5, 7, 3, 4, 6]), (76, [2, 5, 7, 3, 6, 4])]
theorem tagsOK242_6 : checkFootprintTags B242 6 tags242_6 = true := by decide +kernel
theorem labelsOK242_6 : checkTagLabels models6 tags242_6 = true := by decide +kernel


theorem score242_0 : Erdos23Certificate89H8.block0 B242 = (3947430764153479680000000000000) := by decide +kernel


theorem score242_1 : fastTagged1 B242 tags242_4 + 0 = (571768671439153052686777032000) := by decide +kernel


theorem score242_2 : Erdos23Certificate89H8.independentPairScore B242 + (tg3 B242 tags242_6 + 0) = (0) := by decide +kernel


theorem score242_3 : fastTagged4 B242 tags242_4 + 0 = (-675098690945365822391236632960) := by decide +kernel


theorem score242_4 : taggedBlock4 B242 tags242_6 = (0) := by decide +kernel


theorem score242_5 : Erdos23Certificate89H8.block5 B242 = (-503964797195946240000000000000) := by decide +kernel


theorem score242_6 : taggedBlock6 B242 tags242_6 = (-11909574933357597194264493312000) := by decide +kernel


theorem score242_7 : taggedBlock7 B242 tags242_6 = (0) := by decide +kernel


theorem score242_8 : fastTagged15 B242 tags242_4 + 0 = (-1001418912508895432814704238720) := by decide +kernel


theorem score242_9 : taggedBlock9 B242 tags242_6 = (4134304503155645280000000000000) := by decide +kernel


theorem score242_10 : fastTagged21 B242 tags242_4 + 0 = (-7855772376687092309565954973440) := by decide +kernel


theorem score242_11 : taggedBlock11 B242 tags242_6 = (-5184887584474189021691524032000) := by decide +kernel


theorem score242_12 : taggedBlock12 B242 tags242_6 = (1255243679822183101776966240000) := by decide +kernel


theorem score242_13 : memoGram29 B242 tags242_3 + 0 = (-1421919922132022447681016624000) := by
  have symm : Symmetric B242 := by
    change ∀ a b : Fin 8, B242 a b = B242 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B242 tags242_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B242 symm tags242_3 tagsOK242_3 labelsOK242_3,
    ← Erdos23Certificate89H8.coreBlock13 B242 symm]
  have same : B242 = Erdos23Enumeration.matrix 8 0x4020873 := packedMatrix_eq 8 0x4020873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_242


theorem score242_14 : fusedGram30 B242 tags242_4 + 0 = (729572884985635821680686456320) := by decide +kernel


theorem score242_15 : fastTagged31 B242 tags242_4 + 0 = (-240499158685631561900384471040) := by decide +kernel


theorem score242_16 : taggedBlock16 B242 tags242_6 = (22215086898709666071143369952000) := by decide +kernel


theorem score242_17 : memoGram37 B242 tags242_3 + 0 = (803805499004080263203339164800) := by
  have symm : Symmetric B242 := by
    change ∀ a b : Fin 8, B242 a b = B242 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B242 tags242_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B242 symm tags242_3 tagsOK242_3 labelsOK242_3,
    ← Erdos23Certificate89H8.coreBlock17 B242 symm]
  have same : B242 = Erdos23Enumeration.matrix 8 0x4020873 := packedMatrix_eq 8 0x4020873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_242


theorem score242_18 : taggedBlock18 B242 tags242_6 = (-1970780576595747840000000000000) := by decide +kernel


theorem score242_19 : fastTagged43 B242 tags242_4 + 0 = (-1596670367543363522829536409600) := by decide +kernel


theorem score242_20 : taggedBlock20 B242 tags242_6 = (-13874058126951200640000000000000) := by decide +kernel


theorem score242_21 : memoGram48 B242 tags242_3 + 0 = (851778331502180096017715712000) := by
  have symm : Symmetric B242 := by
    change ∀ a b : Fin 8, B242 a b = B242 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B242 tags242_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B242 symm tags242_3 tagsOK242_3 labelsOK242_3,
    ← Erdos23Certificate89H8.coreBlock21 B242 symm]
  have same : B242 = Erdos23Enumeration.matrix 8 0x4020873 := packedMatrix_eq 8 0x4020873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_242


theorem score242_22 : quadFast49 B242 tags242_2 + 0 = (-2089949246680733879490602784000) := by
  have symm : Symmetric B242 := by
    change ∀ a b : Fin 8, B242 a b = B242 b a
    decide +kernel
  rw [quadFast_eq49 B242 symm tags242_2 tagsOK242_2]
  change taggedBlock22 B242 tags242_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B242 symm tags242_2 tagsOK242_2 labelsOK242_2,
    ← Erdos23Certificate89H8.coreBlock22 B242 symm]
  have same : B242 = Erdos23Enumeration.matrix 8 0x4020873 := packedMatrix_eq 8 0x4020873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_242


theorem score242_23 : taggedBlock23 B242 tags242_6 = (0) := by decide +kernel


theorem score242_24 : memoGram51 B242 tags242_2 + 0 = (2506166181580125416595007564800) := by
  have symm : Symmetric B242 := by
    change ∀ a b : Fin 8, B242 a b = B242 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B242 tags242_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B242 symm tags242_2 tagsOK242_2 labelsOK242_2,
    ← Erdos23Certificate89H8.coreBlock24 B242 symm]
  have same : B242 = Erdos23Enumeration.matrix 8 0x4020873 := packedMatrix_eq 8 0x4020873
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_242


theorem score242_25 : Erdos23Certificate89H8.block25 B242 = (11352355865463634560000000000000) := by decide +kernel


theorem score242_26 : taggedBlock26 B242 tags242_6 = (0) := by decide +kernel


theorem score242_27 : Erdos23Certificate89H8.compressedBlock27 B242 = (-157090354712565120000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked242 : score (Erdos23Enumeration.matrix 8 0x4020873) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B242 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B242 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B242 x y = Erdos23Certificate89H8Core.B242 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B242 symmetric Erdos23Certificate89H8Core.tags242_2  Erdos23Certificate89H8Core.tags242_3  Erdos23Certificate89H8Core.tags242_4  Erdos23Certificate89H8Core.tags242_6
    Erdos23Certificate89H8Core.tagsOK242_2 Erdos23Certificate89H8Core.labelsOK242_2 Erdos23Certificate89H8Core.tagsOK242_3 Erdos23Certificate89H8Core.labelsOK242_3 Erdos23Certificate89H8Core.tagsOK242_4 Erdos23Certificate89H8Core.labelsOK242_4 Erdos23Certificate89H8Core.tagsOK242_6 Erdos23Certificate89H8Core.labelsOK242_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score242_0, Erdos23Certificate89H8Core.score242_1, Erdos23Certificate89H8Core.score242_2, Erdos23Certificate89H8Core.score242_3, Erdos23Certificate89H8Core.score242_4, Erdos23Certificate89H8Core.score242_5, Erdos23Certificate89H8Core.score242_6, Erdos23Certificate89H8Core.score242_7, Erdos23Certificate89H8Core.score242_8, Erdos23Certificate89H8Core.score242_9, Erdos23Certificate89H8Core.score242_10, Erdos23Certificate89H8Core.score242_11, Erdos23Certificate89H8Core.score242_12, Erdos23Certificate89H8Core.score242_13, Erdos23Certificate89H8Core.score242_14, Erdos23Certificate89H8Core.score242_15, Erdos23Certificate89H8Core.score242_16, Erdos23Certificate89H8Core.score242_17, Erdos23Certificate89H8Core.score242_18, Erdos23Certificate89H8Core.score242_19, Erdos23Certificate89H8Core.score242_20, Erdos23Certificate89H8Core.score242_21, Erdos23Certificate89H8Core.score242_22, Erdos23Certificate89H8Core.score242_23, Erdos23Certificate89H8Core.score242_24, Erdos23Certificate89H8Core.score242_25, Erdos23Certificate89H8Core.score242_26, Erdos23Certificate89H8Core.score242_27]
  decide +kernel

end Erdos23Certificate89H8
