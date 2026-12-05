import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B374 : Matrix 8 := fromRows 8 #[102, 25, 25, 38, 70, 137, 145, 96]

def tags374_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (1, [6, 7])]
theorem tagsOK374_2 : checkFootprintTags B374 2 tags374_2 = true := by decide +kernel
theorem labelsOK374_2 : checkTagLabels models2 tags374_2 = true := by decide +kernel

def tags374_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (1, [0, 5, 4]), (3, [6, 0, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (3, [5, 0, 7]), (3, [6, 0, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (1, [5, 7, 1]), (1, [6, 7, 1]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (1, [6, 7, 2]), (1, [3, 5, 4]), (1, [4, 6, 3]), (0, [3, 4, 7]), (1, [3, 5, 6]), (3, [5, 3, 7]), (1, [6, 7, 3]), (1, [4, 6, 5]), (1, [5, 7, 4]), (3, [6, 4, 7]), (3, [7, 5, 6])]
theorem tagsOK374_3 : checkFootprintTags B374 3 tags374_3 = true := by decide +kernel
theorem labelsOK374_3 : checkTagLabels models3 tags374_3 = true := by decide +kernel

def tags374_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (3, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (30, [0, 4, 1, 6]), (3, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (13, [0, 5, 7, 1]), (13, [0, 6, 7, 1]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (30, [0, 4, 2, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (13, [0, 5, 7, 2]), (13, [0, 6, 7, 2]), (3, [5, 0, 3, 4]), (3, [6, 0, 4, 3]), (0, [0, 3, 4, 7]), (13, [0, 5, 3, 6]), (11, [5, 0, 3, 7]), (3, [6, 0, 7, 3]), (13, [0, 6, 4, 5]), (3, [5, 0, 7, 4]), (11, [6, 0, 4, 7]), (30, [0, 7, 5, 6]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (1, [5, 7, 1, 2]), (1, [6, 7, 1, 2]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (3, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (13, [3, 5, 7, 1]), (12, [1, 6, 7, 3]), (3, [4, 1, 6, 5]), (12, [1, 5, 7, 4]), (13, [4, 6, 7, 1]), (3, [7, 5, 6, 1]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (13, [3, 5, 7, 2]), (12, [2, 6, 7, 3]), (3, [4, 2, 6, 5]), (12, [2, 5, 7, 4]), (13, [4, 6, 7, 2]), (3, [7, 5, 6, 2]), (12, [3, 4, 6, 5]), (3, [5, 3, 7, 4]), (3, [6, 4, 7, 3]), (13, [5, 7, 6, 3]), (13, [6, 7, 5, 4])]
theorem tagsOK374_4 : checkFootprintTags B374 4 tags374_4 = true := by decide +kernel
theorem labelsOK374_4 : checkTagLabels models4 tags374_4 = true := by decide +kernel

def tags374_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3576, [0, 4, 3, 1, 2, 6]), (222, [1, 2, 0, 3, 4, 7]), (1246, [0, 3, 1, 2, 5, 6]), (3302, [0, 3, 5, 7, 1, 2]), (3298, [0, 3, 6, 7, 1, 2]), (1246, [0, 4, 1, 2, 6, 5]), (3298, [0, 4, 5, 7, 1, 2]), (3302, [0, 4, 6, 7, 1, 2]), (1118, [0, 7, 5, 6, 1, 2]), (3448, [0, 3, 4, 1, 6, 5]), (1182, [1, 5, 0, 3, 7, 4]), (1182, [1, 6, 0, 4, 7, 3]), (3448, [0, 3, 7, 5, 6, 1]), (3448, [0, 4, 7, 6, 5, 1]), (3448, [0, 3, 4, 2, 6, 5]), (1182, [2, 5, 0, 3, 7, 4]), (1182, [2, 6, 0, 4, 7, 3]), (3448, [0, 3, 7, 5, 6, 2]), (3448, [0, 4, 7, 6, 5, 2]), (1182, [5, 6, 0, 7, 4, 3]), (1182, [3, 4, 1, 2, 6, 5]), (3298, [3, 4, 5, 7, 1, 2]), (3298, [4, 3, 6, 7, 1, 2]), (1110, [3, 7, 5, 6, 1, 2]), (1110, [4, 7, 6, 5, 1, 2]), (3440, [1, 5, 6, 7, 4, 3]), (3440, [2, 5, 6, 7, 4, 3])]
theorem tagsOK374_6 : checkFootprintTags B374 6 tags374_6 = true := by decide +kernel
theorem labelsOK374_6 : checkTagLabels models6 tags374_6 = true := by decide +kernel


theorem score374_0 : Erdos23Certificate89H8.block0 B374 = (-47540796594370168320000000000000) := by decide +kernel


theorem score374_1 : fastTagged1 B374 tags374_4 + 0 = (-5245712406908565292427528229120) := by decide +kernel


theorem score374_2 : Erdos23Certificate89H8.independentPairScore B374 + (tg3 B374 tags374_6 + 0) = (0) := by decide +kernel


theorem score374_3 : fastTagged4 B374 tags374_4 + 0 = (121636942016715533195835284160) := by decide +kernel


theorem score374_4 : taggedBlock4 B374 tags374_6 = (31732653534468329748953051712000) := by decide +kernel


theorem score374_5 : Erdos23Certificate89H8.block5 B374 = (-1035751550351696640000000000000) := by decide +kernel


theorem score374_6 : taggedBlock6 B374 tags374_6 = (78759917431226620692704358912000) := by decide +kernel


theorem score374_7 : taggedBlock7 B374 tags374_6 = (-15827986980268786913390760960000) := by decide +kernel


theorem score374_8 : fastTagged15 B374 tags374_4 + 0 = (-8382051697709399918799251928960) := by decide +kernel


theorem score374_9 : taggedBlock9 B374 tags374_6 = (0) := by decide +kernel


theorem score374_10 : fastTagged21 B374 tags374_4 + 0 = (-10652777317709105389456899939840) := by decide +kernel


theorem score374_11 : taggedBlock11 B374 tags374_6 = (10292420985715458898987561344000) := by decide +kernel


theorem score374_12 : taggedBlock12 B374 tags374_6 = (41725773014332619520000000000000) := by decide +kernel


theorem score374_13 : fastTagged29 B374 tags374_3 + 0 = (-1160720113915779974158117824000) := by decide +kernel


theorem score374_14 : fastTagged30 B374 tags374_4 + 0 = (-1515279892697096281057179440640) := by decide +kernel


theorem score374_15 : fastTagged31 B374 tags374_4 + 0 = (5809816009937555810854795914240) := by decide +kernel


theorem score374_16 : taggedBlock16 B374 tags374_6 = (-1168874326969493760000000000000) := by decide +kernel


theorem score374_17 : fastTagged37 B374 tags374_3 + 0 = (-8008250974572598662138176966400) := by decide +kernel


theorem score374_18 : taggedBlock18 B374 tags374_6 = (-2120103479468620800000000000000) := by decide +kernel


theorem score374_19 : fastTagged43 B374 tags374_4 + 0 = (-21562582866717029365895155695360) := by decide +kernel


theorem score374_20 : taggedBlock20 B374 tags374_6 = (0) := by decide +kernel


theorem score374_21 : fastTagged48 B374 tags374_3 + 0 = (-617850560396826161766043267200) := by decide +kernel


theorem score374_22 : fastTagged49 B374 tags374_2 + 0 = (-16915014998620027451694721728000) := by decide +kernel


theorem score374_23 : taggedBlock23 B374 tags374_6 = (947707385921936640000000000000) := by decide +kernel


theorem score374_24 : fastTagged51 B374 tags374_2 + 0 = (2014991901003016606295631283200) := by decide +kernel


theorem score374_25 : Erdos23Certificate89H8.block25 B374 = (-29927361933423972864000000000000) := by decide +kernel


theorem score374_26 : taggedBlock26 B374 tags374_6 = (0) := by decide +kernel


theorem score374_27 : Erdos23Certificate89H8.compressedBlock27 B374 = (154556639313975360000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked374 : score (Erdos23Enumeration.matrix 8 0xc08a5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B374 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B374 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B374 x y = Erdos23Certificate89H8Core.B374 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B374 symmetric Erdos23Certificate89H8Core.tags374_2  Erdos23Certificate89H8Core.tags374_3  Erdos23Certificate89H8Core.tags374_4  Erdos23Certificate89H8Core.tags374_6
    Erdos23Certificate89H8Core.tagsOK374_2 Erdos23Certificate89H8Core.labelsOK374_2 Erdos23Certificate89H8Core.tagsOK374_3 Erdos23Certificate89H8Core.labelsOK374_3 Erdos23Certificate89H8Core.tagsOK374_4 Erdos23Certificate89H8Core.labelsOK374_4 Erdos23Certificate89H8Core.tagsOK374_6 Erdos23Certificate89H8Core.labelsOK374_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score374_0, Erdos23Certificate89H8Core.score374_1, Erdos23Certificate89H8Core.score374_2, Erdos23Certificate89H8Core.score374_3, Erdos23Certificate89H8Core.score374_4, Erdos23Certificate89H8Core.score374_5, Erdos23Certificate89H8Core.score374_6, Erdos23Certificate89H8Core.score374_7, Erdos23Certificate89H8Core.score374_8, Erdos23Certificate89H8Core.score374_9, Erdos23Certificate89H8Core.score374_10, Erdos23Certificate89H8Core.score374_11, Erdos23Certificate89H8Core.score374_12, Erdos23Certificate89H8Core.score374_13, Erdos23Certificate89H8Core.score374_14, Erdos23Certificate89H8Core.score374_15, Erdos23Certificate89H8Core.score374_16, Erdos23Certificate89H8Core.score374_17, Erdos23Certificate89H8Core.score374_18, Erdos23Certificate89H8Core.score374_19, Erdos23Certificate89H8Core.score374_20, Erdos23Certificate89H8Core.score374_21, Erdos23Certificate89H8Core.score374_22, Erdos23Certificate89H8Core.score374_23, Erdos23Certificate89H8Core.score374_24, Erdos23Certificate89H8Core.score374_25, Erdos23Certificate89H8Core.score374_26, Erdos23Certificate89H8Core.score374_27]
  decide +kernel

end Erdos23Certificate89H8
