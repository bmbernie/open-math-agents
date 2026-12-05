import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B408 : Matrix 8 := fromRows 8 #[102, 153, 153, 102, 102, 153, 25, 38]

def tags408_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [2, 7]), (0, [3, 4]), (1, [3, 5]), (1, [3, 6]), (0, [3, 7]), (1, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK408_2 : checkFootprintTags B408 2 tags408_2 = true := by decide +kernel
theorem labelsOK408_2 : checkTagLabels models2 tags408_2 = true := by decide +kernel

def tags408_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (3, [2, 0, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (3, [6, 0, 3]), (0, [0, 3, 7]), (3, [5, 0, 4]), (3, [6, 0, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (3, [5, 0, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (3, [7, 1, 2]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [3, 1, 6]), (3, [1, 3, 7]), (3, [4, 1, 5]), (3, [4, 1, 6]), (3, [1, 4, 7]), (0, [1, 5, 6]), (3, [7, 1, 5]), (1, [1, 7, 6]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [3, 2, 6]), (3, [2, 3, 7]), (3, [4, 2, 5]), (3, [4, 2, 6]), (3, [2, 4, 7]), (0, [2, 5, 6]), (3, [7, 2, 5]), (1, [2, 7, 6]), (3, [5, 3, 4]), (3, [6, 3, 4]), (0, [3, 4, 7]), (3, [3, 5, 6]), (3, [5, 3, 7]), (1, [3, 6, 7]), (3, [4, 5, 6]), (3, [5, 4, 7]), (1, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK408_3 : checkFootprintTags B408 3 tags408_3 = true := by decide +kernel
theorem labelsOK408_3 : checkTagLabels models3 tags408_3 = true := by decide +kernel

def tags408_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (30, [0, 7, 1, 2]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (30, [0, 3, 1, 6]), (11, [1, 0, 3, 7]), (30, [0, 4, 1, 5]), (30, [0, 4, 1, 6]), (11, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (30, [0, 7, 1, 5]), (13, [0, 1, 7, 6]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (30, [0, 3, 2, 6]), (11, [2, 0, 3, 7]), (30, [0, 4, 2, 5]), (30, [0, 4, 2, 6]), (11, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (30, [0, 7, 2, 5]), (13, [0, 2, 7, 6]), (11, [5, 0, 3, 4]), (11, [6, 0, 3, 4]), (0, [0, 3, 4, 7]), (30, [0, 3, 5, 6]), (11, [5, 0, 3, 7]), (3, [6, 0, 3, 7]), (30, [0, 4, 5, 6]), (11, [5, 0, 4, 7]), (3, [6, 0, 4, 7]), (13, [0, 5, 7, 6]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (11, [3, 1, 2, 6]), (30, [1, 2, 3, 7]), (11, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (30, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (11, [7, 1, 2, 5]), (3, [7, 1, 2, 6]), (30, [1, 5, 3, 4]), (30, [1, 6, 3, 4]), (11, [1, 3, 4, 7]), (11, [3, 1, 5, 6]), (30, [1, 5, 3, 7]), (13, [1, 3, 6, 7]), (11, [4, 1, 5, 6]), (30, [1, 5, 4, 7]), (13, [1, 4, 6, 7]), (3, [7, 1, 5, 6]), (30, [2, 5, 3, 4]), (30, [2, 6, 3, 4]), (11, [2, 3, 4, 7]), (11, [3, 2, 5, 6]), (30, [2, 5, 3, 7]), (13, [2, 3, 6, 7]), (11, [4, 2, 5, 6]), (30, [2, 5, 4, 7]), (13, [2, 4, 6, 7]), (3, [7, 2, 5, 6]), (30, [3, 4, 5, 6]), (11, [5, 3, 4, 7]), (3, [6, 3, 4, 7]), (13, [3, 5, 7, 6]), (13, [4, 5, 7, 6])]
theorem tagsOK408_4 : checkFootprintTags B408 4 tags408_4 = true := by decide +kernel
theorem labelsOK408_4 : checkTagLabels models4 tags408_4 = true := by decide +kernel

def tags408_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (7672, [0, 3, 4, 1, 2, 6]), (3294, [1, 2, 0, 3, 4, 7]), (3294, [0, 3, 1, 2, 5, 6]), (7672, [0, 3, 7, 1, 2, 5]), (3576, [0, 3, 7, 1, 2, 6]), (3294, [0, 4, 1, 2, 5, 6]), (7672, [0, 4, 7, 1, 2, 5]), (3576, [0, 4, 7, 1, 2, 6]), (1246, [0, 7, 1, 2, 5, 6]), (7672, [0, 3, 4, 1, 5, 6]), (3294, [1, 5, 0, 3, 4, 7]), (1246, [1, 6, 0, 3, 4, 7]), (3576, [0, 3, 7, 1, 5, 6]), (3576, [0, 4, 7, 1, 5, 6]), (7672, [0, 3, 4, 2, 5, 6]), (3294, [2, 5, 0, 3, 4, 7]), (1246, [2, 6, 0, 3, 4, 7]), (3576, [0, 3, 7, 2, 5, 6]), (3576, [0, 4, 7, 2, 5, 6]), (1246, [5, 6, 0, 3, 4, 7]), (3294, [3, 4, 1, 2, 5, 6]), (7672, [1, 2, 5, 3, 4, 7]), (3576, [1, 2, 6, 3, 4, 7]), (1246, [3, 7, 1, 2, 5, 6]), (1246, [4, 7, 1, 2, 5, 6]), (3576, [1, 5, 6, 3, 4, 7]), (3576, [2, 5, 6, 3, 4, 7])]
theorem tagsOK408_6 : checkFootprintTags B408 6 tags408_6 = true := by decide +kernel
theorem labelsOK408_6 : checkTagLabels models6 tags408_6 = true := by decide +kernel


theorem score408_0 : Erdos23Certificate89H8.block0 B408 = (-86156967113262904320000000000000) := by decide +kernel


theorem score408_1 : fastTagged1 B408 tags408_4 + 0 = (0) := by decide +kernel


theorem score408_2 : Erdos23Certificate89H8.independentPairScore B408 + (tg3 B408 tags408_6 + 0) = (0) := by decide +kernel


theorem score408_3 : fastTagged4 B408 tags408_4 + 0 = (921113808754765159655467315200) := by decide +kernel


theorem score408_4 : taggedBlock4 B408 tags408_6 = (-75449496647944335143049552576000) := by decide +kernel


theorem score408_5 : Erdos23Certificate89H8.block5 B408 = (-12630111475777931520000000000000) := by decide +kernel


theorem score408_6 : taggedBlock6 B408 tags408_6 = (0) := by decide +kernel


theorem score408_7 : taggedBlock7 B408 tags408_6 = (0) := by decide +kernel


theorem score408_8 : fastTagged15 B408 tags408_4 + 0 = (12596911140626549748009226609920) := by decide +kernel


theorem score408_9 : taggedBlock9 B408 tags408_6 = (0) := by decide +kernel


theorem score408_10 : fastTagged21 B408 tags408_4 + 0 = (72826603958557522136430919157760) := by decide +kernel


theorem score408_11 : taggedBlock11 B408 tags408_6 = (-1559438240379909120000000000000) := by decide +kernel


theorem score408_12 : taggedBlock12 B408 tags408_6 = (0) := by decide +kernel


theorem score408_13 : fastTagged29 B408 tags408_3 + 0 = (559089946839866551945940966400) := by decide +kernel


theorem score408_14 : fastTagged30 B408 tags408_4 + 0 = (0) := by decide +kernel


theorem score408_15 : fastTagged31 B408 tags408_4 + 0 = (21879370961116515318061474536960) := by decide +kernel


theorem score408_16 : taggedBlock16 B408 tags408_6 = (0) := by decide +kernel


theorem score408_17 : fastTagged37 B408 tags408_3 + 0 = (-2371863616387280504269970112000) := by decide +kernel


theorem score408_18 : taggedBlock18 B408 tags408_6 = (-343791435369293268507884498688000) := by decide +kernel


theorem score408_19 : fastTagged43 B408 tags408_4 + 0 = (-2126232661759735936365329817600) := by decide +kernel


theorem score408_20 : taggedBlock20 B408 tags408_6 = (-44540838431700145920000000000000) := by decide +kernel


theorem score408_21 : fastTagged48 B408 tags408_3 + 0 = (4166019622953545496897702067200) := by decide +kernel


theorem score408_22 : fastTagged49 B408 tags408_2 + 0 = (-5968666278449695311667811712000) := by decide +kernel


theorem score408_23 : taggedBlock23 B408 tags408_6 = (0) := by decide +kernel


theorem score408_24 : fastTagged51 B408 tags408_2 + 0 = (-15353380603029993187048667251200) := by decide +kernel


theorem score408_25 : Erdos23Certificate89H8.block25 B408 = (-4280801188350322944000000000000) := by decide +kernel


theorem score408_26 : taggedBlock26 B408 tags408_6 = (0) := by decide +kernel


theorem score408_27 : Erdos23Certificate89H8.compressedBlock27 B408 = (0) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked408 : score (Erdos23Enumeration.matrix 8 0x4cce5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B408 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B408 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B408 x y = Erdos23Certificate89H8Core.B408 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B408 symmetric Erdos23Certificate89H8Core.tags408_2  Erdos23Certificate89H8Core.tags408_3  Erdos23Certificate89H8Core.tags408_4  Erdos23Certificate89H8Core.tags408_6
    Erdos23Certificate89H8Core.tagsOK408_2 Erdos23Certificate89H8Core.labelsOK408_2 Erdos23Certificate89H8Core.tagsOK408_3 Erdos23Certificate89H8Core.labelsOK408_3 Erdos23Certificate89H8Core.tagsOK408_4 Erdos23Certificate89H8Core.labelsOK408_4 Erdos23Certificate89H8Core.tagsOK408_6 Erdos23Certificate89H8Core.labelsOK408_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score408_0, Erdos23Certificate89H8Core.score408_1, Erdos23Certificate89H8Core.score408_2, Erdos23Certificate89H8Core.score408_3, Erdos23Certificate89H8Core.score408_4, Erdos23Certificate89H8Core.score408_5, Erdos23Certificate89H8Core.score408_6, Erdos23Certificate89H8Core.score408_7, Erdos23Certificate89H8Core.score408_8, Erdos23Certificate89H8Core.score408_9, Erdos23Certificate89H8Core.score408_10, Erdos23Certificate89H8Core.score408_11, Erdos23Certificate89H8Core.score408_12, Erdos23Certificate89H8Core.score408_13, Erdos23Certificate89H8Core.score408_14, Erdos23Certificate89H8Core.score408_15, Erdos23Certificate89H8Core.score408_16, Erdos23Certificate89H8Core.score408_17, Erdos23Certificate89H8Core.score408_18, Erdos23Certificate89H8Core.score408_19, Erdos23Certificate89H8Core.score408_20, Erdos23Certificate89H8Core.score408_21, Erdos23Certificate89H8Core.score408_22, Erdos23Certificate89H8Core.score408_23, Erdos23Certificate89H8Core.score408_24, Erdos23Certificate89H8Core.score408_25, Erdos23Certificate89H8Core.score408_26, Erdos23Certificate89H8Core.score408_27]
  decide +kernel

end Erdos23Certificate89H8
