import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B357 : Matrix 8 := fromRows 8 #[102, 25, 25, 166, 6, 9, 1, 8]

def tags357_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK357_2 : checkFootprintTags B357 2 tags357_2 = true := by decide +kernel
theorem labelsOK357_2 : checkTagLabels models2 tags357_2 = true := by decide +kernel

def tags357_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (1, [3, 7, 0]), (1, [0, 5, 4]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (3, [3, 1, 7]), (1, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (3, [3, 2, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 5, 4]), (0, [3, 4, 6]), (1, [3, 7, 4]), (1, [3, 5, 6]), (3, [3, 5, 7]), (1, [3, 7, 6]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK357_3 : checkFootprintTags B357 3 tags357_3 = true := by decide +kernel
theorem labelsOK357_3 : checkTagLabels models3 tags357_3 = true := by decide +kernel

def tags357_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (13, [1, 3, 7, 0]), (13, [0, 1, 4, 5]), (13, [0, 1, 4, 6]), (3, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (3, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (13, [2, 3, 7, 0]), (13, [0, 2, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (3, [0, 2, 6, 7]), (3, [5, 0, 3, 4]), (1, [0, 6, 3, 4]), (1, [3, 7, 0, 4]), (13, [0, 5, 3, 6]), (13, [3, 5, 0, 7]), (12, [0, 3, 7, 6]), (3, [0, 5, 6, 4]), (1, [0, 5, 4, 7]), (1, [0, 6, 4, 7]), (3, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (11, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 5, 4]), (3, [1, 3, 4, 6]), (13, [1, 3, 7, 4]), (3, [3, 1, 5, 6]), (11, [3, 1, 5, 7]), (3, [3, 1, 7, 6]), (1, [1, 4, 5, 6]), (1, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (13, [2, 3, 5, 4]), (3, [2, 3, 4, 6]), (13, [2, 3, 7, 4]), (3, [3, 2, 5, 6]), (11, [3, 2, 5, 7]), (3, [3, 2, 7, 6]), (1, [2, 4, 5, 6]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (1, [3, 5, 4, 6]), (3, [3, 5, 7, 4]), (1, [3, 7, 4, 6]), (3, [3, 5, 7, 6]), (0, [4, 5, 6, 7])]
theorem tagsOK357_4 : checkFootprintTags B357 4 tags357_4 = true := by decide +kernel
theorem labelsOK357_4 : checkTagLabels models4 tags357_4 = true := by decide +kernel

def tags357_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 0, 6, 3, 4]), (3302, [1, 2, 3, 7, 0, 4]), (1246, [0, 3, 1, 2, 5, 6]), (1246, [3, 0, 1, 2, 5, 7]), (1182, [0, 3, 1, 2, 7, 6]), (1118, [0, 4, 1, 2, 5, 6]), (94, [0, 4, 1, 2, 5, 7]), (94, [0, 4, 1, 2, 6, 7]), (75, [0, 1, 2, 5, 6, 7]), (1197, [0, 1, 3, 5, 4, 6]), (1197, [1, 3, 5, 0, 7, 4]), (1187, [1, 0, 3, 7, 6, 4]), (1182, [0, 3, 1, 5, 7, 6]), (77, [0, 1, 4, 5, 6, 7]), (1197, [0, 2, 3, 5, 4, 6]), (1197, [2, 3, 5, 0, 7, 4]), (1187, [2, 0, 3, 7, 6, 4]), (1182, [0, 3, 2, 5, 7, 6]), (77, [0, 2, 4, 5, 6, 7]), (86, [0, 3, 5, 7, 6, 4]), (94, [3, 4, 1, 2, 5, 6]), (1118, [3, 4, 1, 2, 5, 7]), (94, [3, 4, 1, 2, 7, 6]), (75, [3, 1, 2, 5, 7, 6]), (3, [4, 1, 2, 5, 6, 7]), (77, [3, 1, 4, 5, 7, 6]), (77, [3, 2, 4, 5, 7, 6])]
theorem tagsOK357_6 : checkFootprintTags B357 6 tags357_6 = true := by decide +kernel
theorem labelsOK357_6 : checkTagLabels models6 tags357_6 = true := by decide +kernel


theorem score357_0 : Erdos23Certificate89H8.block0 B357 = (-21796682915108344320000000000000) := by decide +kernel


theorem score357_1 : fastTagged1 B357 tags357_4 + 0 = (-905454763078079873922766715520) := by decide +kernel


theorem score357_2 : Erdos23Certificate89H8.independentPairScore B357 + (tg3 B357 tags357_6 + 0) = (0) := by decide +kernel


theorem score357_3 : fastTagged4 B357 tags357_4 + 0 = (585275933611115373033759770880) := by decide +kernel


theorem score357_4 : taggedBlock4 B357 tags357_6 = (1895661872141061692094977088000) := by decide +kernel


theorem score357_5 : Erdos23Certificate89H8.block5 B357 = (1055943012060921600000000000000) := by decide +kernel


theorem score357_6 : taggedBlock6 B357 tags357_6 = (-5717646734178234240000000000000) := by decide +kernel


theorem score357_7 : taggedBlock7 B357 tags357_6 = (0) := by decide +kernel


theorem score357_8 : fastTagged15 B357 tags357_4 + 0 = (-3550051229517312760106762797440) := by decide +kernel


theorem score357_9 : taggedBlock9 B357 tags357_6 = (-25852760178168147840000000000000) := by decide +kernel


theorem score357_10 : fastTagged21 B357 tags357_4 + 0 = (14741214649071005822748754360320) := by decide +kernel


theorem score357_11 : taggedBlock11 B357 tags357_6 = (-1677417420715787520000000000000) := by decide +kernel


theorem score357_12 : taggedBlock12 B357 tags357_6 = (-15606884675148117120000000000000) := by decide +kernel


theorem score357_13 : fastTagged29 B357 tags357_3 + 0 = (-1079490880812997726825547980800) := by decide +kernel


theorem score357_14 : fastTagged30 B357 tags357_4 + 0 = (-12274601118112008587034567037440) := by decide +kernel


theorem score357_15 : fastTagged31 B357 tags357_4 + 0 = (9836504334074629041714093450240) := by decide +kernel


theorem score357_16 : taggedBlock16 B357 tags357_6 = (-2039807201508679680000000000000) := by decide +kernel


theorem score357_17 : fastTagged37 B357 tags357_3 + 0 = (-8620673228910609164372072275200) := by decide +kernel


theorem score357_18 : taggedBlock18 B357 tags357_6 = (-140797292950591200000000000000) := by decide +kernel


theorem score357_19 : fastTagged43 B357 tags357_4 + 0 = (-7852975592544332441624457319680) := by decide +kernel


theorem score357_20 : taggedBlock20 B357 tags357_6 = (71059095100738039680000000000000) := by decide +kernel


theorem score357_21 : fastTagged48 B357 tags357_3 + 0 = (-345042509300481360634296307200) := by decide +kernel


theorem score357_22 : fastTagged49 B357 tags357_2 + 0 = (5470565303694441565735087968000) := by decide +kernel


theorem score357_23 : taggedBlock23 B357 tags357_6 = (10206079540697779200000000000000) := by decide +kernel


theorem score357_24 : fastTagged51 B357 tags357_2 + 0 = (578566958234046246689370854400) := by decide +kernel


theorem score357_25 : Erdos23Certificate89H8.block25 B357 = (-7695134319566542464000000000000) := by decide +kernel


theorem score357_26 : taggedBlock26 B357 tags357_6 = (0) := by decide +kernel


theorem score357_27 : Erdos23Certificate89H8.compressedBlock27 B357 = (-395983520865313920000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked357 : score (Erdos23Enumeration.matrix 8 0x100a5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B357 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B357 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B357 x y = Erdos23Certificate89H8Core.B357 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B357 symmetric Erdos23Certificate89H8Core.tags357_2  Erdos23Certificate89H8Core.tags357_3  Erdos23Certificate89H8Core.tags357_4  Erdos23Certificate89H8Core.tags357_6
    Erdos23Certificate89H8Core.tagsOK357_2 Erdos23Certificate89H8Core.labelsOK357_2 Erdos23Certificate89H8Core.tagsOK357_3 Erdos23Certificate89H8Core.labelsOK357_3 Erdos23Certificate89H8Core.tagsOK357_4 Erdos23Certificate89H8Core.labelsOK357_4 Erdos23Certificate89H8Core.tagsOK357_6 Erdos23Certificate89H8Core.labelsOK357_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score357_0, Erdos23Certificate89H8Core.score357_1, Erdos23Certificate89H8Core.score357_2, Erdos23Certificate89H8Core.score357_3, Erdos23Certificate89H8Core.score357_4, Erdos23Certificate89H8Core.score357_5, Erdos23Certificate89H8Core.score357_6, Erdos23Certificate89H8Core.score357_7, Erdos23Certificate89H8Core.score357_8, Erdos23Certificate89H8Core.score357_9, Erdos23Certificate89H8Core.score357_10, Erdos23Certificate89H8Core.score357_11, Erdos23Certificate89H8Core.score357_12, Erdos23Certificate89H8Core.score357_13, Erdos23Certificate89H8Core.score357_14, Erdos23Certificate89H8Core.score357_15, Erdos23Certificate89H8Core.score357_16, Erdos23Certificate89H8Core.score357_17, Erdos23Certificate89H8Core.score357_18, Erdos23Certificate89H8Core.score357_19, Erdos23Certificate89H8Core.score357_20, Erdos23Certificate89H8Core.score357_21, Erdos23Certificate89H8Core.score357_22, Erdos23Certificate89H8Core.score357_23, Erdos23Certificate89H8Core.score357_24, Erdos23Certificate89H8Core.score357_25, Erdos23Certificate89H8Core.score357_26, Erdos23Certificate89H8Core.score357_27]
  decide +kernel

end Erdos23Certificate89H8
