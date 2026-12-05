import Erdos23Certificate89H7SmallLookup144
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B144 : Matrix 8 := fromRows 8 #[6, 41, 49, 18, 12, 6, 128, 64]

def tags144_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK144_2 : checkFootprintTags B144 2 tags144_2 = true := by decide +kernel
theorem labelsOK144_2 : checkTagLabels models2 tags144_2 = true := by decide +kernel

def tags144_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (1, [6, 7, 0]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (1, [6, 7, 1]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (0, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (1, [6, 7, 2]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (1, [6, 7, 3]), (0, [4, 5, 6]), (0, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK144_3 : checkFootprintTags B144 3 tags144_3 = true := by decide +kernel
theorem labelsOK144_3 : checkTagLabels models3 tags144_3 = true := by decide +kernel

def tags144_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (12, [0, 6, 7, 1]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [2, 0, 5, 6]), (3, [2, 0, 5, 7]), (12, [0, 6, 7, 2]), (1, [3, 4, 0, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (1, [6, 7, 0, 3]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (1, [6, 7, 0, 4]), (1, [6, 7, 0, 5]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (1, [6, 7, 1, 2]), (13, [1, 3, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (3, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (12, [1, 6, 7, 3]), (1, [1, 5, 4, 6]), (1, [1, 5, 4, 7]), (1, [6, 7, 1, 4]), (12, [1, 6, 7, 5]), (13, [2, 4, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (1, [2, 5, 3, 6]), (1, [2, 5, 3, 7]), (1, [6, 7, 2, 3]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (12, [2, 6, 7, 4]), (12, [2, 6, 7, 5]), (1, [3, 4, 5, 6]), (1, [3, 4, 5, 7]), (12, [3, 6, 7, 4]), (1, [6, 7, 3, 5]), (1, [6, 7, 4, 5])]
theorem tagsOK144_4 : checkFootprintTags B144 4 tags144_4 = true := by decide +kernel
theorem labelsOK144_4 : checkTagLabels models4 tags144_4 = true := by decide +kernel

def tags144_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (236, [0, 3, 4, 2, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (94, [1, 2, 0, 5, 3, 6]), (94, [1, 2, 0, 5, 3, 7]), (1185, [0, 1, 6, 7, 3, 2]), (94, [2, 1, 0, 5, 4, 6]), (94, [2, 1, 0, 5, 4, 7]), (1185, [0, 2, 6, 7, 4, 1]), (3296, [0, 5, 6, 7, 1, 2]), (77, [1, 3, 4, 0, 5, 6]), (77, [1, 3, 4, 0, 5, 7]), (1185, [1, 3, 6, 7, 4, 0]), (1100, [1, 6, 7, 0, 3, 5]), (76, [1, 6, 7, 0, 5, 4]), (77, [2, 4, 3, 0, 5, 6]), (77, [2, 4, 3, 0, 5, 7]), (1185, [2, 4, 6, 7, 3, 0]), (76, [2, 6, 7, 0, 5, 3]), (1100, [2, 6, 7, 0, 4, 5]), (12, [3, 6, 7, 4, 0, 5]), (236, [1, 2, 4, 3, 5, 6]), (236, [1, 2, 4, 3, 5, 7]), (1185, [3, 4, 6, 7, 2, 1]), (1185, [1, 5, 6, 7, 2, 3]), (1185, [2, 5, 6, 7, 1, 4]), (1185, [1, 3, 6, 7, 4, 5]), (1185, [2, 4, 6, 7, 3, 5])]
theorem tagsOK144_6 : checkFootprintTags B144 6 tags144_6 = true := by decide +kernel
theorem labelsOK144_6 : checkTagLabels models6 tags144_6 = true := by decide +kernel


theorem score144_0 : Erdos23Certificate89H8.block0 B144 = (3947430764153479680000000000000) := by decide +kernel


theorem score144_1 : fastTagged1 B144 tags144_4 + 0 = (-19358019207314447403224379064320) := by decide +kernel


theorem score144_2 : Erdos23Certificate89H8.independentPairScore B144 + (tg3 B144 tags144_6 + 0) = (0) := by decide +kernel


theorem score144_3 : fastTagged4 B144 tags144_4 + 0 = (-4303999071073168589696700403200) := by decide +kernel


theorem score144_4 : taggedBlock4 B144 tags144_6 = (4992627850285932590344756992000) := by decide +kernel


theorem score144_5 : Erdos23Certificate89H8.block5 B144 = (1064982212942376960000000000000) := by decide +kernel


theorem score144_6 : taggedBlock6 B144 tags144_6 = (29052385088272539869123119872000) := by decide +kernel


theorem score144_7 : taggedBlock7 B144 tags144_6 = (0) := by decide +kernel


theorem score144_8 : fastTagged15 B144 tags144_4 + 0 = (-13981029505747979444329829955840) := by decide +kernel


theorem score144_9 : taggedBlock9 B144 tags144_6 = (-7077670811735698944000000000000) := by decide +kernel


theorem score144_10 : fastTagged21 B144 tags144_4 + 0 = (13342096181141307259579175189760) := by decide +kernel


theorem score144_11 : taggedBlock11 B144 tags144_6 = (0) := by decide +kernel


theorem score144_12 : taggedBlock12 B144 tags144_6 = (0) := by decide +kernel


theorem score144_13 : memoGram29 B144 tags144_3 + 0 = (-2775866481281875936686909408000) := by
  have symm : Symmetric B144 := by
    change ∀ a b : Fin 8, B144 a b = B144 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B144 tags144_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B144 symm tags144_3 tagsOK144_3 labelsOK144_3,
    ← Erdos23Certificate89H8.coreBlock13 B144 symm]
  have same : B144 = Erdos23Enumeration.matrix 8 0x8001b13 := packedMatrix_eq 8 0x8001b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_144


theorem score144_14 : fusedGram30 B144 tags144_4 + 0 = (-4851046569791449124939859494400) := by decide +kernel


theorem score144_15 : fastTagged31 B144 tags144_4 + 0 = (953958076856674752166433310720) := by decide +kernel


theorem score144_16 : taggedBlock16 B144 tags144_6 = (45111190281307235616783732480000) := by decide +kernel


theorem score144_17 : memoGram37 B144 tags144_3 + 0 = (-5153835889239645893377414291200) := by
  have symm : Symmetric B144 := by
    change ∀ a b : Fin 8, B144 a b = B144 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B144 tags144_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B144 symm tags144_3 tagsOK144_3 labelsOK144_3,
    ← Erdos23Certificate89H8.coreBlock17 B144 symm]
  have same : B144 = Erdos23Enumeration.matrix 8 0x8001b13 := packedMatrix_eq 8 0x8001b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_144


theorem score144_18 : taggedBlock18 B144 tags144_6 = (0) := by decide +kernel


theorem score144_19 : fastTagged43 B144 tags144_4 + 0 = (-816662877611904573851045491200) := by decide +kernel


theorem score144_20 : taggedBlock20 B144 tags144_6 = (-36942744433631097600000000000000) := by decide +kernel


theorem score144_21 : memoGram48 B144 tags144_3 + 0 = (-1118597945726443742405333241600) := by
  have symm : Symmetric B144 := by
    change ∀ a b : Fin 8, B144 a b = B144 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B144 tags144_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B144 symm tags144_3 tagsOK144_3 labelsOK144_3,
    ← Erdos23Certificate89H8.coreBlock21 B144 symm]
  have same : B144 = Erdos23Enumeration.matrix 8 0x8001b13 := packedMatrix_eq 8 0x8001b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_144


theorem score144_22 : quadFast49 B144 tags144_2 + 0 = (-715425713470377775283806080000) := by
  have symm : Symmetric B144 := by
    change ∀ a b : Fin 8, B144 a b = B144 b a
    decide +kernel
  rw [quadFast_eq49 B144 symm tags144_2 tagsOK144_2]
  change taggedBlock22 B144 tags144_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B144 symm tags144_2 tagsOK144_2 labelsOK144_2,
    ← Erdos23Certificate89H8.coreBlock22 B144 symm]
  have same : B144 = Erdos23Enumeration.matrix 8 0x8001b13 := packedMatrix_eq 8 0x8001b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_144


theorem score144_23 : taggedBlock23 B144 tags144_6 = (0) := by decide +kernel


theorem score144_24 : memoGram51 B144 tags144_2 + 0 = (-1480636577071963360147837939200) := by
  have symm : Symmetric B144 := by
    change ∀ a b : Fin 8, B144 a b = B144 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B144 tags144_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B144 symm tags144_2 tagsOK144_2 labelsOK144_2,
    ← Erdos23Certificate89H8.coreBlock24 B144 symm]
  have same : B144 = Erdos23Enumeration.matrix 8 0x8001b13 := packedMatrix_eq 8 0x8001b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_144


theorem score144_25 : Erdos23Certificate89H8.block25 B144 = (-2647171065410936064000000000000) := by decide +kernel


theorem score144_26 : taggedBlock26 B144 tags144_6 = (0) := by decide +kernel


theorem score144_27 : Erdos23Certificate89H8.compressedBlock27 B144 = (2637255335959157760000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked144 : score (Erdos23Enumeration.matrix 8 0x8001b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B144 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B144 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B144 x y = Erdos23Certificate89H8Core.B144 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B144 symmetric Erdos23Certificate89H8Core.tags144_2  Erdos23Certificate89H8Core.tags144_3  Erdos23Certificate89H8Core.tags144_4  Erdos23Certificate89H8Core.tags144_6
    Erdos23Certificate89H8Core.tagsOK144_2 Erdos23Certificate89H8Core.labelsOK144_2 Erdos23Certificate89H8Core.tagsOK144_3 Erdos23Certificate89H8Core.labelsOK144_3 Erdos23Certificate89H8Core.tagsOK144_4 Erdos23Certificate89H8Core.labelsOK144_4 Erdos23Certificate89H8Core.tagsOK144_6 Erdos23Certificate89H8Core.labelsOK144_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score144_0, Erdos23Certificate89H8Core.score144_1, Erdos23Certificate89H8Core.score144_2, Erdos23Certificate89H8Core.score144_3, Erdos23Certificate89H8Core.score144_4, Erdos23Certificate89H8Core.score144_5, Erdos23Certificate89H8Core.score144_6, Erdos23Certificate89H8Core.score144_7, Erdos23Certificate89H8Core.score144_8, Erdos23Certificate89H8Core.score144_9, Erdos23Certificate89H8Core.score144_10, Erdos23Certificate89H8Core.score144_11, Erdos23Certificate89H8Core.score144_12, Erdos23Certificate89H8Core.score144_13, Erdos23Certificate89H8Core.score144_14, Erdos23Certificate89H8Core.score144_15, Erdos23Certificate89H8Core.score144_16, Erdos23Certificate89H8Core.score144_17, Erdos23Certificate89H8Core.score144_18, Erdos23Certificate89H8Core.score144_19, Erdos23Certificate89H8Core.score144_20, Erdos23Certificate89H8Core.score144_21, Erdos23Certificate89H8Core.score144_22, Erdos23Certificate89H8Core.score144_23, Erdos23Certificate89H8Core.score144_24, Erdos23Certificate89H8Core.score144_25, Erdos23Certificate89H8Core.score144_26, Erdos23Certificate89H8Core.score144_27]
  decide +kernel

end Erdos23Certificate89H8
