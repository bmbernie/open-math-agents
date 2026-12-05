import Erdos23Certificate89H7SmallLookup105
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B105 : Matrix 8 := fromRows 8 #[6, 9, 81, 98, 36, 24, 12, 0]

def tags105_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (1, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK105_2 : checkFootprintTags B105 2 tags105_2 = true := by decide +kernel
theorem labelsOK105_2 : checkTagLabels models2 tags105_2 = true := by decide +kernel

def tags105_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (1, [3, 6, 0]), (0, [0, 3, 7]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [2, 6, 1]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (3, [6, 2, 3]), (0, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (3, [5, 3, 4]), (1, [3, 6, 4]), (0, [3, 4, 7]), (3, [3, 5, 6]), (1, [3, 5, 7]), (1, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK105_3 : checkFootprintTags B105 3 tags105_3 = true := by decide +kernel
theorem labelsOK105_3 : checkTagLabels models3 tags105_3 = true := by decide +kernel

def tags105_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (13, [0, 2, 6, 1]), (3, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (13, [1, 3, 6, 0]), (3, [1, 0, 3, 7]), (12, [0, 4, 5, 1]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (13, [2, 6, 3, 0]), (1, [0, 2, 3, 7]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [2, 0, 6, 5]), (1, [0, 2, 5, 7]), (3, [2, 0, 6, 7]), (3, [5, 3, 4, 0]), (1, [3, 6, 0, 4]), (0, [0, 3, 4, 7]), (3, [3, 5, 6, 0]), (1, [3, 5, 0, 7]), (1, [3, 6, 0, 7]), (1, [4, 5, 0, 6]), (1, [4, 5, 0, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [3, 6, 2, 1]), (1, [1, 3, 2, 7]), (3, [4, 2, 5, 1]), (3, [2, 4, 6, 1]), (1, [2, 4, 1, 7]), (1, [2, 6, 1, 5]), (0, [1, 2, 5, 7]), (1, [2, 6, 1, 7]), (13, [3, 5, 4, 1]), (3, [3, 1, 6, 4]), (1, [1, 3, 4, 7]), (11, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (3, [3, 1, 6, 7]), (1, [4, 5, 1, 6]), (1, [4, 5, 1, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (13, [4, 5, 3, 2]), (13, [2, 6, 3, 4]), (1, [2, 4, 3, 7]), (13, [3, 6, 2, 5]), (1, [3, 5, 2, 7]), (3, [6, 2, 3, 7]), (13, [2, 4, 5, 6]), (3, [4, 2, 5, 7]), (3, [2, 4, 6, 7]), (1, [2, 6, 5, 7]), (13, [3, 5, 4, 6]), (3, [5, 3, 4, 7]), (1, [3, 6, 4, 7]), (3, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK105_4 : checkFootprintTags B105 4 tags105_4 = true := by decide +kernel
theorem labelsOK105_4 : checkTagLabels models4 tags105_4 = true := by decide +kernel

def tags105_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1260, [2, 1, 3, 6, 0, 4]), (86, [1, 2, 0, 4, 3, 7]), (1260, [3, 0, 2, 6, 1, 5]), (86, [0, 3, 1, 5, 2, 7]), (236, [0, 3, 6, 2, 1, 7]), (1187, [2, 0, 4, 5, 1, 6]), (86, [0, 4, 2, 5, 1, 7]), (77, [2, 0, 1, 4, 6, 7]), (13, [0, 2, 6, 1, 5, 7]), (1187, [3, 1, 5, 4, 0, 6]), (86, [1, 5, 3, 4, 0, 7]), (13, [1, 3, 6, 0, 4, 7]), (77, [3, 1, 0, 5, 6, 7]), (12, [0, 4, 5, 1, 6, 7]), (1260, [2, 3, 5, 4, 6, 0]), (86, [2, 5, 4, 3, 0, 7]), (77, [2, 6, 3, 0, 4, 7]), (86, [2, 3, 6, 5, 0, 7]), (77, [2, 4, 5, 0, 6, 7]), (13, [3, 5, 4, 6, 0, 7]), (1260, [3, 2, 4, 5, 6, 1]), (86, [3, 4, 5, 2, 1, 7]), (86, [2, 3, 6, 1, 4, 7]), (77, [3, 6, 2, 1, 5, 7]), (13, [2, 4, 5, 6, 1, 7]), (77, [3, 5, 4, 1, 6, 7]), (236, [2, 3, 5, 4, 6, 7])]
theorem tagsOK105_6 : checkFootprintTags B105 6 tags105_6 = true := by decide +kernel
theorem labelsOK105_6 : checkTagLabels models6 tags105_6 = true := by decide +kernel


theorem score105_0 : Erdos23Certificate89H8.block0 B105 = (3947430764153479680000000000000) := by decide +kernel


theorem score105_1 : fastTagged1 B105 tags105_4 + 0 = (-9026002167820054706606057516160) := by decide +kernel


theorem score105_2 : Erdos23Certificate89H8.independentPairScore B105 + (tg3 B105 tags105_6 + 0) = (0) := by decide +kernel


theorem score105_3 : fastTagged4 B105 tags105_4 + 0 = (1464159374316396718039723311360) := by decide +kernel


theorem score105_4 : taggedBlock4 B105 tags105_6 = (0) := by decide +kernel


theorem score105_5 : Erdos23Certificate89H8.block5 B105 = (1435824233520526080000000000000) := by decide +kernel


theorem score105_6 : taggedBlock6 B105 tags105_6 = (-10101859728823908489140750592000) := by decide +kernel


theorem score105_7 : taggedBlock7 B105 tags105_6 = (-5781220781099167625061234240000) := by decide +kernel


theorem score105_8 : fastTagged15 B105 tags105_4 + 0 = (0) := by decide +kernel


theorem score105_9 : taggedBlock9 B105 tags105_6 = (1513890059314913280000000000000) := by decide +kernel


theorem score105_10 : fastTagged21 B105 tags105_4 + 0 = (2426982694303331194704301985280) := by decide +kernel


theorem score105_11 : taggedBlock11 B105 tags105_6 = (0) := by decide +kernel


theorem score105_12 : taggedBlock12 B105 tags105_6 = (0) := by decide +kernel


theorem score105_13 : memoGram29 B105 tags105_3 + 0 = (4221299483238119568609610425600) := by
  have symm : Symmetric B105 := by
    change ∀ a b : Fin 8, B105 a b = B105 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B105 tags105_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B105 symm tags105_3 tagsOK105_3 labelsOK105_3,
    ← Erdos23Certificate89H8.coreBlock13 B105 symm]
  have same : B105 = Erdos23Enumeration.matrix 8 0x66113 := packedMatrix_eq 8 0x66113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_105


theorem score105_14 : fusedGram30 B105 tags105_4 + 0 = (-4716710193207726849621747824640) := by decide +kernel


theorem score105_15 : fastTagged31 B105 tags105_4 + 0 = (-2619754071108935792366948659200) := by decide +kernel


theorem score105_16 : taggedBlock16 B105 tags105_6 = (0) := by decide +kernel


theorem score105_17 : memoGram37 B105 tags105_3 + 0 = (15834577033892482157429307878400) := by
  have symm : Symmetric B105 := by
    change ∀ a b : Fin 8, B105 a b = B105 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B105 tags105_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B105 symm tags105_3 tagsOK105_3 labelsOK105_3,
    ← Erdos23Certificate89H8.coreBlock17 B105 symm]
  have same : B105 = Erdos23Enumeration.matrix 8 0x66113 := packedMatrix_eq 8 0x66113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_105


theorem score105_18 : taggedBlock18 B105 tags105_6 = (-14341690032292465920000000000000) := by decide +kernel


theorem score105_19 : fastTagged43 B105 tags105_4 + 0 = (-3979537081356309578771669498880) := by decide +kernel


theorem score105_20 : taggedBlock20 B105 tags105_6 = (29286541287038407680000000000000) := by decide +kernel


theorem score105_21 : memoGram48 B105 tags105_3 + 0 = (-10060943034484529063722776268800) := by
  have symm : Symmetric B105 := by
    change ∀ a b : Fin 8, B105 a b = B105 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B105 tags105_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B105 symm tags105_3 tagsOK105_3 labelsOK105_3,
    ← Erdos23Certificate89H8.coreBlock21 B105 symm]
  have same : B105 = Erdos23Enumeration.matrix 8 0x66113 := packedMatrix_eq 8 0x66113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_105


theorem score105_22 : quadFast49 B105 tags105_2 + 0 = (2059869776441131478987634240000) := by
  have symm : Symmetric B105 := by
    change ∀ a b : Fin 8, B105 a b = B105 b a
    decide +kernel
  rw [quadFast_eq49 B105 symm tags105_2 tagsOK105_2]
  change taggedBlock22 B105 tags105_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B105 symm tags105_2 tagsOK105_2 labelsOK105_2,
    ← Erdos23Certificate89H8.coreBlock22 B105 symm]
  have same : B105 = Erdos23Enumeration.matrix 8 0x66113 := packedMatrix_eq 8 0x66113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_105


theorem score105_23 : taggedBlock23 B105 tags105_6 = (0) := by decide +kernel


theorem score105_24 : memoGram51 B105 tags105_2 + 0 = (-2389240666343973008749506508800) := by
  have symm : Symmetric B105 := by
    change ∀ a b : Fin 8, B105 a b = B105 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B105 tags105_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B105 symm tags105_2 tagsOK105_2 labelsOK105_2,
    ← Erdos23Certificate89H8.coreBlock24 B105 symm]
  have same : B105 = Erdos23Enumeration.matrix 8 0x66113 := packedMatrix_eq 8 0x66113
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_105


theorem score105_25 : Erdos23Certificate89H8.block25 B105 = (-629284904308279296000000000000) := by decide +kernel


theorem score105_26 : taggedBlock26 B105 tags105_6 = (0) := by decide +kernel


theorem score105_27 : Erdos23Certificate89H8.compressedBlock27 B105 = (1334925621084021120000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked105 : score (Erdos23Enumeration.matrix 8 0x66113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B105 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B105 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B105 x y = Erdos23Certificate89H8Core.B105 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B105 symmetric Erdos23Certificate89H8Core.tags105_2  Erdos23Certificate89H8Core.tags105_3  Erdos23Certificate89H8Core.tags105_4  Erdos23Certificate89H8Core.tags105_6
    Erdos23Certificate89H8Core.tagsOK105_2 Erdos23Certificate89H8Core.labelsOK105_2 Erdos23Certificate89H8Core.tagsOK105_3 Erdos23Certificate89H8Core.labelsOK105_3 Erdos23Certificate89H8Core.tagsOK105_4 Erdos23Certificate89H8Core.labelsOK105_4 Erdos23Certificate89H8Core.tagsOK105_6 Erdos23Certificate89H8Core.labelsOK105_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score105_0, Erdos23Certificate89H8Core.score105_1, Erdos23Certificate89H8Core.score105_2, Erdos23Certificate89H8Core.score105_3, Erdos23Certificate89H8Core.score105_4, Erdos23Certificate89H8Core.score105_5, Erdos23Certificate89H8Core.score105_6, Erdos23Certificate89H8Core.score105_7, Erdos23Certificate89H8Core.score105_8, Erdos23Certificate89H8Core.score105_9, Erdos23Certificate89H8Core.score105_10, Erdos23Certificate89H8Core.score105_11, Erdos23Certificate89H8Core.score105_12, Erdos23Certificate89H8Core.score105_13, Erdos23Certificate89H8Core.score105_14, Erdos23Certificate89H8Core.score105_15, Erdos23Certificate89H8Core.score105_16, Erdos23Certificate89H8Core.score105_17, Erdos23Certificate89H8Core.score105_18, Erdos23Certificate89H8Core.score105_19, Erdos23Certificate89H8Core.score105_20, Erdos23Certificate89H8Core.score105_21, Erdos23Certificate89H8Core.score105_22, Erdos23Certificate89H8Core.score105_23, Erdos23Certificate89H8Core.score105_24, Erdos23Certificate89H8Core.score105_25, Erdos23Certificate89H8Core.score105_26, Erdos23Certificate89H8Core.score105_27]
  decide +kernel

end Erdos23Certificate89H8
