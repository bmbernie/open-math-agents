import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B384 : Matrix 8 := fromRows 8 #[102, 25, 25, 38, 38, 25, 1, 0]

def tags384_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK384_2 : checkFootprintTags B384 2 tags384_2 = true := by decide +kernel
theorem labelsOK384_2 : checkTagLabels models2 tags384_2 = true := by decide +kernel

def tags384_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (3, [5, 0, 4]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (3, [4, 1, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (3, [4, 2, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK384_3 : checkFootprintTags B384 3 tags384_3 = true := by decide +kernel
theorem labelsOK384_3 : checkTagLabels models3 tags384_3 = true := by decide +kernel

def tags384_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (3, [1, 0, 3, 7]), (30, [0, 4, 1, 5]), (13, [0, 1, 4, 6]), (3, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (3, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (3, [2, 0, 3, 7]), (30, [0, 4, 2, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (3, [0, 2, 6, 7]), (11, [5, 0, 3, 4]), (1, [0, 6, 3, 4]), (0, [0, 3, 4, 7]), (13, [0, 5, 3, 6]), (3, [5, 0, 3, 7]), (1, [0, 6, 3, 7]), (13, [0, 5, 4, 6]), (3, [5, 0, 4, 7]), (1, [0, 6, 4, 7]), (3, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (30, [1, 5, 3, 4]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (1, [1, 3, 6, 7]), (3, [4, 1, 5, 6]), (3, [4, 1, 5, 7]), (1, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (30, [2, 5, 3, 4]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (1, [2, 3, 6, 7]), (3, [4, 2, 5, 6]), (3, [4, 2, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (0, [3, 4, 6, 7]), (1, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK384_4 : checkFootprintTags B384 4 tags384_4 = true := by decide +kernel
theorem labelsOK384_4 : checkTagLabels models4 tags384_4 = true := by decide +kernel

def tags384_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 0, 6, 3, 4]), (222, [1, 2, 0, 3, 4, 7]), (1246, [0, 3, 1, 2, 5, 6]), (222, [0, 3, 1, 2, 5, 7]), (94, [0, 3, 1, 2, 6, 7]), (1246, [0, 4, 1, 2, 5, 6]), (222, [0, 4, 1, 2, 5, 7]), (94, [0, 4, 1, 2, 6, 7]), (75, [0, 1, 2, 5, 6, 7]), (3302, [1, 5, 0, 6, 3, 4]), (222, [1, 5, 0, 3, 4, 7]), (77, [1, 0, 6, 3, 4, 7]), (94, [0, 3, 1, 5, 6, 7]), (94, [0, 4, 1, 5, 6, 7]), (3302, [2, 5, 0, 6, 3, 4]), (222, [2, 5, 0, 3, 4, 7]), (77, [2, 0, 6, 3, 4, 7]), (94, [0, 3, 2, 5, 6, 7]), (94, [0, 4, 2, 5, 6, 7]), (77, [5, 0, 6, 3, 4, 7]), (222, [3, 4, 1, 2, 5, 6]), (222, [3, 4, 1, 2, 5, 7]), (30, [1, 2, 3, 4, 6, 7]), (11, [3, 1, 2, 5, 6, 7]), (11, [4, 1, 2, 5, 6, 7]), (30, [1, 5, 3, 4, 6, 7]), (30, [2, 5, 3, 4, 6, 7])]
theorem tagsOK384_6 : checkFootprintTags B384 6 tags384_6 = true := by decide +kernel
theorem labelsOK384_6 : checkTagLabels models6 tags384_6 = true := by decide +kernel


theorem score384_0 : Erdos23Certificate89H8.block0 B384 = (-21796682915108344320000000000000) := by decide +kernel


theorem score384_1 : fastTagged1 B384 tags384_4 + 0 = (0) := by decide +kernel


theorem score384_2 : Erdos23Certificate89H8.independentPairScore B384 + (tg3 B384 tags384_6 + 0) = (0) := by decide +kernel


theorem score384_3 : fastTagged4 B384 tags384_4 + 0 = (3857417770107279122172799176960) := by decide +kernel


theorem score384_4 : taggedBlock4 B384 tags384_6 = (0) := by decide +kernel


theorem score384_5 : Erdos23Certificate89H8.block5 B384 = (-3550116798136782720000000000000) := by decide +kernel


theorem score384_6 : taggedBlock6 B384 tags384_6 = (5450750966824644123417563712000) := by decide +kernel


theorem score384_7 : taggedBlock7 B384 tags384_6 = (0) := by decide +kernel


theorem score384_8 : fastTagged15 B384 tags384_4 + 0 = (-16473544878343882868895712688640) := by decide +kernel


theorem score384_9 : taggedBlock9 B384 tags384_6 = (0) := by decide +kernel


theorem score384_10 : fastTagged21 B384 tags384_4 + 0 = (-7488337166112720667985610439680) := by decide +kernel


theorem score384_11 : taggedBlock11 B384 tags384_6 = (-1041679857423300480000000000000) := by decide +kernel


theorem score384_12 : taggedBlock12 B384 tags384_6 = (-24243400896556564800000000000000) := by decide +kernel


theorem score384_13 : fastTagged29 B384 tags384_3 + 0 = (1127328785350941420350688816000) := by decide +kernel


theorem score384_14 : fastTagged30 B384 tags384_4 + 0 = (-8350978463402699430660448765440) := by decide +kernel


theorem score384_15 : fastTagged31 B384 tags384_4 + 0 = (10908040270983792184912575985920) := by decide +kernel


theorem score384_16 : taggedBlock16 B384 tags384_6 = (-768647566512912240000000000000) := by decide +kernel


theorem score384_17 : fastTagged37 B384 tags384_3 + 0 = (-11150401524205066449238738425600) := by decide +kernel


theorem score384_18 : taggedBlock18 B384 tags384_6 = (22976947697642971415010536832000) := by decide +kernel


theorem score384_19 : fastTagged43 B384 tags384_4 + 0 = (24464397852707921022379403473920) := by decide +kernel


theorem score384_20 : taggedBlock20 B384 tags384_6 = (36829226157626327040000000000000) := by decide +kernel


theorem score384_21 : fastTagged48 B384 tags384_3 + 0 = (-5655912375324808261565358796800) := by decide +kernel


theorem score384_22 : fastTagged49 B384 tags384_2 + 0 = (-5283405754535568547746536832000) := by decide +kernel


theorem score384_23 : taggedBlock23 B384 tags384_6 = (0) := by decide +kernel


theorem score384_24 : fastTagged51 B384 tags384_2 + 0 = (2483123182417941087356023507200) := by decide +kernel


theorem score384_25 : Erdos23Certificate89H8.block25 B384 = (-22156372674858723840000000000000) := by decide +kernel


theorem score384_26 : taggedBlock26 B384 tags384_6 = (0) := by decide +kernel


theorem score384_27 : Erdos23Certificate89H8.compressedBlock27 B384 = (-3679678677437642880000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked384 : score (Erdos23Enumeration.matrix 8 0xe5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B384 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B384 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B384 x y = Erdos23Certificate89H8Core.B384 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B384 symmetric Erdos23Certificate89H8Core.tags384_2  Erdos23Certificate89H8Core.tags384_3  Erdos23Certificate89H8Core.tags384_4  Erdos23Certificate89H8Core.tags384_6
    Erdos23Certificate89H8Core.tagsOK384_2 Erdos23Certificate89H8Core.labelsOK384_2 Erdos23Certificate89H8Core.tagsOK384_3 Erdos23Certificate89H8Core.labelsOK384_3 Erdos23Certificate89H8Core.tagsOK384_4 Erdos23Certificate89H8Core.labelsOK384_4 Erdos23Certificate89H8Core.tagsOK384_6 Erdos23Certificate89H8Core.labelsOK384_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score384_0, Erdos23Certificate89H8Core.score384_1, Erdos23Certificate89H8Core.score384_2, Erdos23Certificate89H8Core.score384_3, Erdos23Certificate89H8Core.score384_4, Erdos23Certificate89H8Core.score384_5, Erdos23Certificate89H8Core.score384_6, Erdos23Certificate89H8Core.score384_7, Erdos23Certificate89H8Core.score384_8, Erdos23Certificate89H8Core.score384_9, Erdos23Certificate89H8Core.score384_10, Erdos23Certificate89H8Core.score384_11, Erdos23Certificate89H8Core.score384_12, Erdos23Certificate89H8Core.score384_13, Erdos23Certificate89H8Core.score384_14, Erdos23Certificate89H8Core.score384_15, Erdos23Certificate89H8Core.score384_16, Erdos23Certificate89H8Core.score384_17, Erdos23Certificate89H8Core.score384_18, Erdos23Certificate89H8Core.score384_19, Erdos23Certificate89H8Core.score384_20, Erdos23Certificate89H8Core.score384_21, Erdos23Certificate89H8Core.score384_22, Erdos23Certificate89H8Core.score384_23, Erdos23Certificate89H8Core.score384_24, Erdos23Certificate89H8Core.score384_25, Erdos23Certificate89H8Core.score384_26, Erdos23Certificate89H8Core.score384_27]
  decide +kernel

end Erdos23Certificate89H8
