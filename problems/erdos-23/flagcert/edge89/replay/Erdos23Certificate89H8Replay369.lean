import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B369 : Matrix 8 := fromRows 8 #[102, 25, 25, 166, 70, 9, 17, 8]

def tags369_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (1, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK369_2 : checkFootprintTags B369 2 tags369_2 = true := by decide +kernel
theorem labelsOK369_2 : checkTagLabels models2 tags369_2 = true := by decide +kernel

def tags369_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (1, [3, 7, 0]), (1, [0, 5, 4]), (3, [6, 0, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (3, [3, 1, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (3, [3, 2, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 5, 4]), (1, [4, 6, 3]), (1, [3, 7, 4]), (1, [3, 5, 6]), (3, [3, 5, 7]), (1, [3, 7, 6]), (1, [4, 6, 5]), (0, [4, 5, 7]), (1, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK369_3 : checkFootprintTags B369 3 tags369_3 = true := by decide +kernel
theorem labelsOK369_3 : checkTagLabels models3 tags369_3 = true := by decide +kernel

def tags369_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (13, [1, 3, 7, 0]), (13, [0, 1, 4, 5]), (30, [0, 4, 1, 6]), (3, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (3, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (13, [2, 3, 7, 0]), (13, [0, 2, 4, 5]), (30, [0, 4, 2, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (3, [0, 2, 6, 7]), (3, [5, 0, 3, 4]), (3, [6, 0, 4, 3]), (1, [3, 7, 0, 4]), (13, [0, 5, 3, 6]), (13, [3, 5, 0, 7]), (12, [0, 3, 7, 6]), (13, [0, 6, 4, 5]), (1, [0, 5, 4, 7]), (3, [6, 0, 4, 7]), (3, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (11, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (13, [1, 3, 7, 4]), (3, [3, 1, 5, 6]), (11, [3, 1, 5, 7]), (3, [3, 1, 7, 6]), (3, [4, 1, 6, 5]), (1, [1, 4, 5, 7]), (3, [4, 1, 6, 7]), (0, [1, 5, 6, 7]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (13, [2, 3, 7, 4]), (3, [3, 2, 5, 6]), (11, [3, 2, 5, 7]), (3, [3, 2, 7, 6]), (3, [4, 2, 6, 5]), (1, [2, 4, 5, 7]), (3, [4, 2, 6, 7]), (0, [2, 5, 6, 7]), (12, [3, 4, 6, 5]), (3, [3, 5, 7, 4]), (12, [3, 4, 6, 7]), (3, [3, 5, 7, 6]), (1, [4, 6, 5, 7])]
theorem tagsOK369_4 : checkFootprintTags B369 4 tags369_4 = true := by decide +kernel
theorem labelsOK369_4 : checkTagLabels models4 tags369_4 = true := by decide +kernel

def tags369_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3576, [0, 4, 3, 1, 2, 6]), (3302, [1, 2, 3, 7, 0, 4]), (1246, [0, 3, 1, 2, 5, 6]), (1246, [3, 0, 1, 2, 5, 7]), (1182, [0, 3, 1, 2, 7, 6]), (1246, [0, 4, 1, 2, 6, 5]), (94, [0, 4, 1, 2, 5, 7]), (222, [0, 4, 1, 2, 6, 7]), (75, [0, 1, 2, 5, 6, 7]), (3448, [0, 3, 4, 1, 6, 5]), (1197, [1, 3, 5, 0, 7, 4]), (3298, [1, 6, 3, 7, 0, 4]), (1182, [0, 3, 1, 5, 7, 6]), (94, [0, 4, 1, 6, 5, 7]), (3448, [0, 3, 4, 2, 6, 5]), (1197, [2, 3, 5, 0, 7, 4]), (3298, [2, 6, 3, 7, 0, 4]), (1182, [0, 3, 2, 5, 7, 6]), (94, [0, 4, 2, 6, 5, 7]), (1196, [3, 6, 0, 5, 4, 7]), (1182, [3, 4, 1, 2, 6, 5]), (1118, [3, 4, 1, 2, 5, 7]), (1182, [3, 4, 1, 2, 6, 7]), (75, [3, 1, 2, 5, 7, 6]), (11, [4, 1, 2, 6, 5, 7]), (1110, [3, 4, 1, 6, 5, 7]), (1110, [3, 4, 2, 6, 5, 7])]
theorem tagsOK369_6 : checkFootprintTags B369 6 tags369_6 = true := by decide +kernel
theorem labelsOK369_6 : checkTagLabels models6 tags369_6 = true := by decide +kernel


theorem score369_0 : Erdos23Certificate89H8.block0 B369 = (-34668739754739256320000000000000) := by decide +kernel


theorem score369_1 : fastTagged1 B369 tags369_4 + 0 = (94365118193358253063727520000) := by decide +kernel


theorem score369_2 : Erdos23Certificate89H8.independentPairScore B369 + (tg3 B369 tags369_6 + 0) = (0) := by decide +kernel


theorem score369_3 : fastTagged4 B369 tags369_4 + 0 = (76484636364578007756905225280) := by decide +kernel


theorem score369_4 : taggedBlock4 B369 tags369_6 = (-507995382187613286566617248000) := by decide +kernel


theorem score369_5 : Erdos23Certificate89H8.block5 B369 = (2144931933837813120000000000000) := by decide +kernel


theorem score369_6 : taggedBlock6 B369 tags369_6 = (-6017628203867631811525214688000) := by decide +kernel


theorem score369_7 : taggedBlock7 B369 tags369_6 = (0) := by decide +kernel


theorem score369_8 : fastTagged15 B369 tags369_4 + 0 = (11923993138984528349808036345600) := by decide +kernel


theorem score369_9 : taggedBlock9 B369 tags369_6 = (-11257825780920882240000000000000) := by decide +kernel


theorem score369_10 : fastTagged21 B369 tags369_4 + 0 = (156733216905376742254914850560) := by decide +kernel


theorem score369_11 : taggedBlock11 B369 tags369_6 = (5353267618101204462359647872000) := by decide +kernel


theorem score369_12 : taggedBlock12 B369 tags369_6 = (-7345501236730644572835125568000) := by decide +kernel


theorem score369_13 : fastTagged29 B369 tags369_3 + 0 = (1040708137328193150666169689600) := by decide +kernel


theorem score369_14 : fastTagged30 B369 tags369_4 + 0 = (1275431949480728349961331788800) := by decide +kernel


theorem score369_15 : fastTagged31 B369 tags369_4 + 0 = (-4283979779757618139713307960320) := by decide +kernel


theorem score369_16 : taggedBlock16 B369 tags369_6 = (4847418212954486400000000000000) := by decide +kernel


theorem score369_17 : fastTagged37 B369 tags369_3 + 0 = (-7791041226245455281358793260800) := by decide +kernel


theorem score369_18 : taggedBlock18 B369 tags369_6 = (24847882781476487040000000000000) := by decide +kernel


theorem score369_19 : fastTagged43 B369 tags369_4 + 0 = (10163626172748658841727217962240) := by decide +kernel


theorem score369_20 : taggedBlock20 B369 tags369_6 = (40223798265270533760000000000000) := by decide +kernel


theorem score369_21 : fastTagged48 B369 tags369_3 + 0 = (-12655042870724500752759581328000) := by decide +kernel


theorem score369_22 : fastTagged49 B369 tags369_2 + 0 = (570408550076839709112603264000) := by decide +kernel


theorem score369_23 : taggedBlock23 B369 tags369_6 = (5795595167753381760000000000000) := by decide +kernel


theorem score369_24 : fastTagged51 B369 tags369_2 + 0 = (1098767499471892846599421017600) := by decide +kernel


theorem score369_25 : Erdos23Certificate89H8.block25 B369 = (-24897152295891380736000000000000) := by decide +kernel


theorem score369_26 : taggedBlock26 B369 tags369_6 = (0) := by decide +kernel


theorem score369_27 : Erdos23Certificate89H8.compressedBlock27 B369 = (-296082742292346240000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked369 : score (Erdos23Enumeration.matrix 8 0x108a5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B369 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B369 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B369 x y = Erdos23Certificate89H8Core.B369 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B369 symmetric Erdos23Certificate89H8Core.tags369_2  Erdos23Certificate89H8Core.tags369_3  Erdos23Certificate89H8Core.tags369_4  Erdos23Certificate89H8Core.tags369_6
    Erdos23Certificate89H8Core.tagsOK369_2 Erdos23Certificate89H8Core.labelsOK369_2 Erdos23Certificate89H8Core.tagsOK369_3 Erdos23Certificate89H8Core.labelsOK369_3 Erdos23Certificate89H8Core.tagsOK369_4 Erdos23Certificate89H8Core.labelsOK369_4 Erdos23Certificate89H8Core.tagsOK369_6 Erdos23Certificate89H8Core.labelsOK369_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score369_0, Erdos23Certificate89H8Core.score369_1, Erdos23Certificate89H8Core.score369_2, Erdos23Certificate89H8Core.score369_3, Erdos23Certificate89H8Core.score369_4, Erdos23Certificate89H8Core.score369_5, Erdos23Certificate89H8Core.score369_6, Erdos23Certificate89H8Core.score369_7, Erdos23Certificate89H8Core.score369_8, Erdos23Certificate89H8Core.score369_9, Erdos23Certificate89H8Core.score369_10, Erdos23Certificate89H8Core.score369_11, Erdos23Certificate89H8Core.score369_12, Erdos23Certificate89H8Core.score369_13, Erdos23Certificate89H8Core.score369_14, Erdos23Certificate89H8Core.score369_15, Erdos23Certificate89H8Core.score369_16, Erdos23Certificate89H8Core.score369_17, Erdos23Certificate89H8Core.score369_18, Erdos23Certificate89H8Core.score369_19, Erdos23Certificate89H8Core.score369_20, Erdos23Certificate89H8Core.score369_21, Erdos23Certificate89H8Core.score369_22, Erdos23Certificate89H8Core.score369_23, Erdos23Certificate89H8Core.score369_24, Erdos23Certificate89H8Core.score369_25, Erdos23Certificate89H8Core.score369_26, Erdos23Certificate89H8Core.score369_27]
  decide +kernel

end Erdos23Certificate89H8
