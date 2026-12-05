import Erdos23Certificate89H7SmallLookup190
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B190 : Matrix 8 := fromRows 8 #[70, 41, 49, 18, 12, 70, 33, 0]

def tags190_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK190_2 : checkFootprintTags B190 2 tags190_2 = true := by decide +kernel
theorem labelsOK190_2 : checkTagLabels models2 tags190_2 = true := by decide +kernel

def tags190_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [0, 6, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [6, 0, 5]), (0, [0, 5, 7]), (1, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (3, [5, 1, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (0, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (3, [5, 2, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [5, 6, 4]), (0, [4, 5, 7]), (0, [4, 6, 7]), (1, [5, 6, 7])]
theorem tagsOK190_3 : checkFootprintTags B190 3 tags190_3 = true := by decide +kernel
theorem labelsOK190_3 : checkTagLabels models3 tags190_3 = true := by decide +kernel

def tags190_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [0, 1, 3, 6]), (3, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (1, [0, 1, 4, 7]), (30, [0, 5, 1, 6]), (3, [1, 0, 5, 7]), (3, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [0, 2, 6, 3]), (1, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (30, [0, 5, 2, 6]), (3, [2, 0, 5, 7]), (3, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (12, [0, 3, 4, 6]), (1, [3, 4, 0, 7]), (3, [6, 0, 5, 3]), (0, [0, 3, 5, 7]), (1, [0, 6, 3, 7]), (3, [6, 0, 5, 4]), (0, [0, 4, 5, 7]), (1, [0, 6, 4, 7]), (3, [6, 0, 5, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (11, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (13, [1, 5, 6, 3]), (3, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (3, [5, 1, 6, 4]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (3, [5, 1, 6, 7]), (13, [2, 4, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (3, [5, 2, 6, 3]), (1, [2, 5, 3, 7]), (0, [2, 3, 6, 7]), (13, [2, 5, 6, 4]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (3, [5, 2, 6, 7]), (12, [3, 5, 6, 4]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (1, [5, 6, 3, 7]), (1, [5, 6, 4, 7])]
theorem tagsOK190_4 : checkFootprintTags B190 4 tags190_4 = true := by decide +kernel
theorem labelsOK190_4 : checkTagLabels models4 tags190_4 = true := by decide +kernel

def tags190_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (1260, [0, 3, 4, 2, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (3302, [0, 5, 1, 3, 2, 6]), (94, [1, 2, 0, 5, 3, 7]), (77, [0, 1, 3, 2, 6, 7]), (3302, [0, 5, 2, 4, 1, 6]), (94, [2, 1, 0, 5, 4, 7]), (77, [0, 2, 4, 1, 6, 7]), (222, [0, 5, 1, 2, 6, 7]), (3298, [1, 6, 3, 4, 0, 5]), (77, [1, 3, 4, 0, 5, 7]), (86, [0, 3, 1, 4, 6, 7]), (94, [1, 6, 0, 5, 3, 7]), (30, [0, 5, 1, 6, 4, 7]), (3298, [2, 6, 4, 3, 0, 5]), (77, [2, 4, 3, 0, 5, 7]), (86, [0, 4, 2, 3, 6, 7]), (30, [0, 5, 2, 6, 3, 7]), (94, [2, 6, 0, 5, 4, 7]), (76, [6, 3, 4, 0, 5, 7]), (1260, [5, 3, 4, 2, 1, 6]), (236, [1, 2, 4, 3, 5, 7]), (13, [3, 4, 2, 1, 6, 7]), (77, [5, 1, 3, 2, 6, 7]), (77, [5, 2, 4, 1, 6, 7]), (86, [3, 5, 1, 6, 4, 7]), (86, [4, 5, 2, 6, 3, 7])]
theorem tagsOK190_6 : checkFootprintTags B190 6 tags190_6 = true := by decide +kernel
theorem labelsOK190_6 : checkTagLabels models6 tags190_6 = true := by decide +kernel


theorem score190_0 : Erdos23Certificate89H8.block0 B190 = (-8924626075477432320000000000000) := by decide +kernel


theorem score190_1 : fastTagged1 B190 tags190_4 + 0 = (-6687052545820993479022616939520) := by decide +kernel


theorem score190_2 : Erdos23Certificate89H8.independentPairScore B190 + (tg3 B190 tags190_6 + 0) = (0) := by decide +kernel


theorem score190_3 : fastTagged4 B190 tags190_4 + 0 = (-437501825964039407245436879040) := by decide +kernel


theorem score190_4 : taggedBlock4 B190 tags190_6 = (0) := by decide +kernel


theorem score190_5 : Erdos23Certificate89H8.block5 B190 = (1665404283613593600000000000000) := by decide +kernel


theorem score190_6 : taggedBlock6 B190 tags190_6 = (21821976800313984827051904000000) := by decide +kernel


theorem score190_7 : taggedBlock7 B190 tags190_6 = (0) := by decide +kernel


theorem score190_8 : fastTagged15 B190 tags190_4 + 0 = (14608760182658785409981201625600) := by decide +kernel


theorem score190_9 : taggedBlock9 B190 tags190_6 = (11035760789396141568000000000000) := by decide +kernel


theorem score190_10 : fastTagged21 B190 tags190_4 + 0 = (15778753833714786914807886059520) := by decide +kernel


theorem score190_11 : taggedBlock11 B190 tags190_6 = (-11950003224726247853762236416000) := by decide +kernel


theorem score190_12 : taggedBlock12 B190 tags190_6 = (-17168201191035861120000000000000) := by decide +kernel


theorem score190_13 : memoGram29 B190 tags190_3 + 0 = (4288708665669129523870595500800) := by
  have symm : Symmetric B190 := by
    change ∀ a b : Fin 8, B190 a b = B190 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B190 tags190_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B190 symm tags190_3 tagsOK190_3 labelsOK190_3,
    ← Erdos23Certificate89H8.coreBlock13 B190 symm]
  have same : B190 = Erdos23Enumeration.matrix 8 0x109b13 := packedMatrix_eq 8 0x109b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_190


theorem score190_14 : fusedGram30 B190 tags190_4 + 0 = (1878940374466926067306107436800) := by decide +kernel


theorem score190_15 : fastTagged31 B190 tags190_4 + 0 = (-9521112735475538503057181337600) := by decide +kernel


theorem score190_16 : taggedBlock16 B190 tags190_6 = (-6063792366633835680000000000000) := by decide +kernel


theorem score190_17 : memoGram37 B190 tags190_3 + 0 = (12323465736218516409476353545600) := by
  have symm : Symmetric B190 := by
    change ∀ a b : Fin 8, B190 a b = B190 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B190 tags190_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B190 symm tags190_3 tagsOK190_3 labelsOK190_3,
    ← Erdos23Certificate89H8.coreBlock17 B190 symm]
  have same : B190 = Erdos23Enumeration.matrix 8 0x109b13 := packedMatrix_eq 8 0x109b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_190


theorem score190_18 : taggedBlock18 B190 tags190_6 = (-5387246333128154880000000000000) := by decide +kernel


theorem score190_19 : fastTagged43 B190 tags190_4 + 0 = (-3333218372017924879189052352000) := by decide +kernel


theorem score190_20 : taggedBlock20 B190 tags190_6 = (-9069664162348056960000000000000) := by decide +kernel


theorem score190_21 : memoGram48 B190 tags190_3 + 0 = (-5445162038231042149725085152000) := by
  have symm : Symmetric B190 := by
    change ∀ a b : Fin 8, B190 a b = B190 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B190 tags190_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B190 symm tags190_3 tagsOK190_3 labelsOK190_3,
    ← Erdos23Certificate89H8.coreBlock21 B190 symm]
  have same : B190 = Erdos23Enumeration.matrix 8 0x109b13 := packedMatrix_eq 8 0x109b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_190


theorem score190_22 : quadFast49 B190 tags190_2 + 0 = (1401986947941178178101929792000) := by
  have symm : Symmetric B190 := by
    change ∀ a b : Fin 8, B190 a b = B190 b a
    decide +kernel
  rw [quadFast_eq49 B190 symm tags190_2 tagsOK190_2]
  change taggedBlock22 B190 tags190_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B190 symm tags190_2 tagsOK190_2 labelsOK190_2,
    ← Erdos23Certificate89H8.coreBlock22 B190 symm]
  have same : B190 = Erdos23Enumeration.matrix 8 0x109b13 := packedMatrix_eq 8 0x109b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_190


theorem score190_23 : taggedBlock23 B190 tags190_6 = (0) := by decide +kernel


theorem score190_24 : memoGram51 B190 tags190_2 + 0 = (229893125182676966205083750400) := by
  have symm : Symmetric B190 := by
    change ∀ a b : Fin 8, B190 a b = B190 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B190 tags190_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B190 symm tags190_2 tagsOK190_2 labelsOK190_2,
    ← Erdos23Certificate89H8.coreBlock24 B190 symm]
  have same : B190 = Erdos23Enumeration.matrix 8 0x109b13 := packedMatrix_eq 8 0x109b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_190


theorem score190_25 : Erdos23Certificate89H8.block25 B190 = (-13942282571699328000000000000) := by decide +kernel


theorem score190_26 : taggedBlock26 B190 tags190_6 = (0) := by decide +kernel


theorem score190_27 : Erdos23Certificate89H8.compressedBlock27 B190 = (-1131680558840388480000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked190 : score (Erdos23Enumeration.matrix 8 0x109b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B190 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B190 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B190 x y = Erdos23Certificate89H8Core.B190 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B190 symmetric Erdos23Certificate89H8Core.tags190_2  Erdos23Certificate89H8Core.tags190_3  Erdos23Certificate89H8Core.tags190_4  Erdos23Certificate89H8Core.tags190_6
    Erdos23Certificate89H8Core.tagsOK190_2 Erdos23Certificate89H8Core.labelsOK190_2 Erdos23Certificate89H8Core.tagsOK190_3 Erdos23Certificate89H8Core.labelsOK190_3 Erdos23Certificate89H8Core.tagsOK190_4 Erdos23Certificate89H8Core.labelsOK190_4 Erdos23Certificate89H8Core.tagsOK190_6 Erdos23Certificate89H8Core.labelsOK190_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score190_0, Erdos23Certificate89H8Core.score190_1, Erdos23Certificate89H8Core.score190_2, Erdos23Certificate89H8Core.score190_3, Erdos23Certificate89H8Core.score190_4, Erdos23Certificate89H8Core.score190_5, Erdos23Certificate89H8Core.score190_6, Erdos23Certificate89H8Core.score190_7, Erdos23Certificate89H8Core.score190_8, Erdos23Certificate89H8Core.score190_9, Erdos23Certificate89H8Core.score190_10, Erdos23Certificate89H8Core.score190_11, Erdos23Certificate89H8Core.score190_12, Erdos23Certificate89H8Core.score190_13, Erdos23Certificate89H8Core.score190_14, Erdos23Certificate89H8Core.score190_15, Erdos23Certificate89H8Core.score190_16, Erdos23Certificate89H8Core.score190_17, Erdos23Certificate89H8Core.score190_18, Erdos23Certificate89H8Core.score190_19, Erdos23Certificate89H8Core.score190_20, Erdos23Certificate89H8Core.score190_21, Erdos23Certificate89H8Core.score190_22, Erdos23Certificate89H8Core.score190_23, Erdos23Certificate89H8Core.score190_24, Erdos23Certificate89H8Core.score190_25, Erdos23Certificate89H8Core.score190_26, Erdos23Certificate89H8Core.score190_27]
  decide +kernel

end Erdos23Certificate89H8
