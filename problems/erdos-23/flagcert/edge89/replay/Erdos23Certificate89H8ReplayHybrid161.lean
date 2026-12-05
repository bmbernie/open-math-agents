import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B161 : Matrix 8 := fromRows 8 #[6, 233, 113, 18, 12, 6, 6, 2]

def tags161_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (1, [1, 6]), (1, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (1, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK161_2 : checkFootprintTags B161 2 tags161_2 = true := by decide +kernel
theorem labelsOK161_2 : checkTagLabels models2 tags161_2 = true := by decide +kernel

def tags161_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (3, [1, 0, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (3, [6, 1, 2]), (1, [1, 7, 2]), (3, [3, 1, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (3, [1, 3, 7]), (1, [1, 5, 4]), (1, [1, 6, 4]), (1, [1, 7, 4]), (3, [1, 5, 6]), (3, [1, 5, 7]), (3, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (1, [2, 6, 3]), (0, [2, 3, 7]), (3, [2, 4, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (3, [2, 5, 6]), (1, [2, 5, 7]), (1, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK161_3 : checkFootprintTags B161 3 tags161_3 = true := by decide +kernel
theorem labelsOK161_3 : checkTagLabels models3 tags161_3 = true := by decide +kernel

def tags161_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (30, [0, 6, 1, 2]), (13, [0, 1, 7, 2]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (11, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (3, [1, 0, 6, 4]), (3, [1, 0, 7, 4]), (11, [1, 0, 5, 6]), (11, [1, 0, 5, 7]), (11, [1, 0, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [2, 0, 6, 3]), (1, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (11, [2, 0, 5, 6]), (3, [2, 0, 5, 7]), (3, [2, 0, 6, 7]), (1, [3, 4, 0, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (13, [1, 6, 2, 3]), (3, [1, 3, 7, 2]), (13, [2, 5, 1, 4]), (13, [2, 6, 1, 4]), (12, [1, 2, 4, 7]), (30, [1, 2, 5, 6]), (13, [1, 5, 2, 7]), (13, [1, 6, 2, 7]), (13, [1, 3, 4, 5]), (13, [1, 3, 4, 6]), (13, [1, 3, 4, 7]), (11, [1, 3, 5, 6]), (11, [1, 3, 5, 7]), (11, [1, 3, 6, 7]), (3, [1, 5, 6, 4]), (3, [1, 5, 7, 4]), (3, [1, 6, 7, 4]), (11, [1, 5, 6, 7]), (13, [2, 4, 3, 5]), (13, [2, 4, 3, 6]), (3, [4, 2, 3, 7]), (3, [2, 5, 6, 3]), (1, [2, 5, 3, 7]), (1, [2, 6, 3, 7]), (11, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (3, [2, 4, 6, 7]), (3, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK161_4 : checkFootprintTags B161 4 tags161_4 = true := by decide +kernel
theorem labelsOK161_4 : checkTagLabels models4 tags161_4 = true := by decide +kernel

def tags161_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (3308, [1, 2, 4, 3, 0, 6]), (1260, [1, 2, 4, 3, 0, 7]), (1246, [1, 2, 0, 5, 6, 3]), (1118, [1, 2, 0, 5, 3, 7]), (1118, [1, 2, 0, 6, 3, 7]), (1246, [2, 1, 0, 5, 6, 4]), (1182, [1, 2, 0, 5, 4, 7]), (1182, [1, 2, 0, 6, 4, 7]), (1246, [1, 2, 0, 5, 6, 7]), (1101, [1, 3, 4, 0, 5, 6]), (1101, [1, 3, 4, 0, 5, 7]), (1101, [1, 3, 4, 0, 6, 7]), (1099, [1, 0, 3, 5, 6, 7]), (75, [1, 0, 5, 6, 7, 4]), (1101, [2, 4, 3, 0, 5, 6]), (77, [2, 4, 3, 0, 5, 7]), (77, [2, 4, 3, 0, 6, 7]), (11, [2, 0, 5, 6, 3, 7]), (75, [2, 0, 4, 5, 6, 7]), (1, [3, 4, 0, 5, 6, 7]), (3308, [1, 2, 4, 3, 5, 6]), (1260, [1, 2, 4, 3, 5, 7]), (1260, [1, 2, 4, 3, 6, 7]), (1118, [1, 2, 5, 6, 3, 7]), (1182, [1, 2, 5, 6, 4, 7]), (1101, [1, 3, 4, 5, 6, 7]), (77, [2, 4, 3, 5, 6, 7])]
theorem tagsOK161_6 : checkFootprintTags B161 6 tags161_6 = true := by decide +kernel
theorem labelsOK161_6 : checkTagLabels models6 tags161_6 = true := by decide +kernel


theorem score161_0 : Erdos23Certificate89H8.block0 B161 = (-21796682915108344320000000000000) := by decide +kernel


theorem score161_1 : fastTagged1 B161 tags161_4 + 0 = (946752847351971244962339916800) := by decide +kernel


theorem score161_2 : Erdos23Certificate89H8.independentPairScore B161 + (tg3 B161 tags161_6 + 0) = (0) := by decide +kernel


theorem score161_3 : fastTagged4 B161 tags161_4 + 0 = (-666783084327546295545678950400) := by decide +kernel


theorem score161_4 : taggedBlock4 B161 tags161_6 = (0) := by decide +kernel


theorem score161_5 : Erdos23Certificate89H8.block5 B161 = (3258123218147952000000000000000) := by decide +kernel


theorem score161_6 : taggedBlock6 B161 tags161_6 = (-12166382861726385600000000000000) := by decide +kernel


theorem score161_7 : taggedBlock7 B161 tags161_6 = (0) := by decide +kernel


theorem score161_8 : fastTagged15 B161 tags161_4 + 0 = (3343409155392411146308402544640) := by decide +kernel


theorem score161_9 : taggedBlock9 B161 tags161_6 = (0) := by decide +kernel


theorem score161_10 : fastTagged21 B161 tags161_4 + 0 = (1270167525817327505739090424320) := by decide +kernel


theorem score161_11 : taggedBlock11 B161 tags161_6 = (-22510721088633697920000000000000) := by decide +kernel


theorem score161_12 : taggedBlock12 B161 tags161_6 = (0) := by decide +kernel


theorem score161_13 : memoGram29 B161 tags161_3 + 0 = (-4677130172042291044058148864000) := by decide +kernel


theorem score161_14 : fastTagged30 B161 tags161_4 + 0 = (11592416903358085623860763029760) := by decide +kernel


theorem score161_15 : fastTagged31 B161 tags161_4 + 0 = (-19375871057569568462856470599680) := by decide +kernel


theorem score161_16 : taggedBlock16 B161 tags161_6 = (-1966202280045400320000000000000) := by decide +kernel


theorem score161_17 : memoGram37 B161 tags161_3 + 0 = (-13158700334079102761807652249600) := by decide +kernel


theorem score161_18 : taggedBlock18 B161 tags161_6 = (-6395337341821501920000000000000) := by decide +kernel


theorem score161_19 : fastTagged43 B161 tags161_4 + 0 = (-3170983339730815849095403806720) := by decide +kernel


theorem score161_20 : taggedBlock20 B161 tags161_6 = (64875694736726375040000000000000) := by decide +kernel


theorem score161_21 : memoGram48 B161 tags161_3 + 0 = (7417628635962990948090310800000) := by decide +kernel


theorem score161_22 : quadFast49 B161 tags161_2 + 0 = (4487064940900125737624471616000) := by decide +kernel


theorem score161_23 : taggedBlock23 B161 tags161_6 = (-4428709514981357760000000000000) := by decide +kernel


theorem score161_24 : memoGram51 B161 tags161_2 + 0 = (-1909684469386921630334775782400) := by decide +kernel


theorem score161_25 : Erdos23Certificate89H8.block25 B161 = (16219096837704972288000000000000) := by decide +kernel


theorem score161_26 : taggedBlock26 B161 tags161_6 = (-7872615702761040000000000000000) := by decide +kernel


theorem score161_27 : Erdos23Certificate89H8.compressedBlock27 B161 = (6554134775055510720000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked161 : score (Erdos23Enumeration.matrix 8 0x431b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B161 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B161 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B161 x y = Erdos23Certificate89H8Core.B161 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B161 symmetric Erdos23Certificate89H8Core.tags161_2  Erdos23Certificate89H8Core.tags161_3  Erdos23Certificate89H8Core.tags161_4  Erdos23Certificate89H8Core.tags161_6
    Erdos23Certificate89H8Core.tagsOK161_2 Erdos23Certificate89H8Core.labelsOK161_2 Erdos23Certificate89H8Core.tagsOK161_3 Erdos23Certificate89H8Core.labelsOK161_3 Erdos23Certificate89H8Core.tagsOK161_4 Erdos23Certificate89H8Core.labelsOK161_4 Erdos23Certificate89H8Core.tagsOK161_6 Erdos23Certificate89H8Core.labelsOK161_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score161_0, Erdos23Certificate89H8Core.score161_1, Erdos23Certificate89H8Core.score161_2, Erdos23Certificate89H8Core.score161_3, Erdos23Certificate89H8Core.score161_4, Erdos23Certificate89H8Core.score161_5, Erdos23Certificate89H8Core.score161_6, Erdos23Certificate89H8Core.score161_7, Erdos23Certificate89H8Core.score161_8, Erdos23Certificate89H8Core.score161_9, Erdos23Certificate89H8Core.score161_10, Erdos23Certificate89H8Core.score161_11, Erdos23Certificate89H8Core.score161_12, Erdos23Certificate89H8Core.score161_13, Erdos23Certificate89H8Core.score161_14, Erdos23Certificate89H8Core.score161_15, Erdos23Certificate89H8Core.score161_16, Erdos23Certificate89H8Core.score161_17, Erdos23Certificate89H8Core.score161_18, Erdos23Certificate89H8Core.score161_19, Erdos23Certificate89H8Core.score161_20, Erdos23Certificate89H8Core.score161_21, Erdos23Certificate89H8Core.score161_22, Erdos23Certificate89H8Core.score161_23, Erdos23Certificate89H8Core.score161_24, Erdos23Certificate89H8Core.score161_25, Erdos23Certificate89H8Core.score161_26, Erdos23Certificate89H8Core.score161_27]
  decide +kernel

end Erdos23Certificate89H8

