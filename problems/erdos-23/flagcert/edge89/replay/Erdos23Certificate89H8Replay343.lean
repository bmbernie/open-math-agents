import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B343 : Matrix 8 := fromRows 8 #[70, 185, 57, 70, 6, 6, 9, 2]

def tags343_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK343_2 : checkFootprintTags B343 2 tags343_2 = true := by decide +kernel
theorem labelsOK343_2 : checkTagLabels models2 tags343_2 = true := by decide +kernel

def tags343_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (3, [6, 0, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (0, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (1, [1, 7, 2]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (3, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (3, [1, 4, 7]), (1, [1, 5, 6]), (3, [1, 5, 7]), (1, [1, 7, 6]), (3, [2, 3, 4]), (3, [2, 3, 5]), (3, [3, 2, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (1, [3, 6, 4]), (0, [3, 4, 7]), (1, [3, 6, 5]), (0, [3, 5, 7]), (1, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK343_3 : checkFootprintTags B343 3 tags343_3 = true := by decide +kernel
theorem labelsOK343_3 : checkTagLabels models3 tags343_3 = true := by decide +kernel

def tags343_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (13, [0, 1, 7, 2]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (30, [0, 3, 1, 6]), (11, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (13, [0, 1, 4, 6]), (11, [1, 0, 4, 7]), (13, [0, 1, 5, 6]), (11, [1, 0, 5, 7]), (13, [0, 1, 7, 6]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (30, [0, 3, 2, 6]), (3, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 5, 6]), (3, [2, 0, 5, 7]), (3, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (3, [6, 0, 3, 4]), (0, [0, 3, 4, 7]), (3, [6, 0, 3, 5]), (0, [0, 3, 5, 7]), (3, [6, 0, 3, 7]), (1, [0, 6, 4, 5]), (0, [0, 4, 5, 7]), (1, [0, 6, 4, 7]), (1, [0, 6, 5, 7]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (11, [3, 1, 2, 6]), (13, [1, 3, 2, 7]), (30, [1, 2, 4, 5]), (3, [4, 1, 2, 6]), (13, [1, 4, 2, 7]), (3, [5, 1, 2, 6]), (13, [1, 5, 2, 7]), (1, [1, 7, 2, 6]), (11, [1, 3, 4, 5]), (13, [1, 3, 6, 4]), (11, [1, 3, 4, 7]), (13, [1, 3, 6, 5]), (11, [1, 3, 5, 7]), (13, [1, 3, 6, 7]), (3, [1, 4, 5, 6]), (11, [1, 4, 5, 7]), (3, [1, 4, 7, 6]), (3, [1, 5, 7, 6]), (11, [2, 3, 4, 5]), (13, [2, 3, 6, 4]), (3, [2, 3, 4, 7]), (13, [2, 3, 6, 5]), (3, [2, 3, 5, 7]), (3, [3, 2, 6, 7]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (1, [3, 6, 4, 5]), (0, [3, 4, 5, 7]), (1, [3, 6, 4, 7]), (1, [3, 6, 5, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK343_4 : checkFootprintTags B343 4 tags343_4 = true := by decide +kernel
theorem labelsOK343_4 : checkTagLabels models4 tags343_4 = true := by decide +kernel

def tags343_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3576, [0, 3, 4, 1, 2, 6]), (1246, [1, 2, 0, 3, 4, 7]), (3576, [0, 3, 5, 1, 2, 6]), (1246, [1, 2, 0, 3, 5, 7]), (3302, [0, 3, 1, 7, 2, 6]), (3302, [1, 2, 0, 6, 4, 5]), (1246, [1, 2, 0, 4, 5, 7]), (1197, [0, 1, 4, 2, 7, 6]), (1197, [0, 1, 5, 2, 7, 6]), (1118, [1, 6, 0, 3, 4, 5]), (1099, [1, 0, 3, 4, 5, 7]), (1118, [1, 6, 0, 3, 4, 7]), (1118, [1, 6, 0, 3, 5, 7]), (1101, [1, 0, 6, 4, 5, 7]), (1118, [2, 6, 0, 3, 4, 5]), (75, [2, 0, 3, 4, 5, 7]), (94, [2, 6, 0, 3, 4, 7]), (94, [2, 6, 0, 3, 5, 7]), (77, [2, 0, 6, 4, 5, 7]), (3, [6, 0, 3, 4, 5, 7]), (3302, [1, 2, 3, 6, 4, 5]), (1246, [1, 2, 3, 4, 5, 7]), (1197, [1, 3, 2, 4, 6, 7]), (1197, [1, 3, 2, 5, 6, 7]), (94, [1, 2, 4, 5, 7, 6]), (1101, [1, 3, 6, 4, 5, 7]), (77, [2, 3, 6, 4, 5, 7])]
theorem tagsOK343_6 : checkFootprintTags B343 6 tags343_6 = true := by decide +kernel
theorem labelsOK343_6 : checkTagLabels models6 tags343_6 = true := by decide +kernel


theorem score343_0 : Erdos23Certificate89H8.block0 B343 = (-34668739754739256320000000000000) := by decide +kernel


theorem score343_1 : fastTagged1 B343 tags343_4 + 0 = (0) := by decide +kernel


theorem score343_2 : Erdos23Certificate89H8.independentPairScore B343 + (tg3 B343 tags343_6 + 0) = (0) := by decide +kernel


theorem score343_3 : fastTagged4 B343 tags343_4 + 0 = (-2789366868801646011783988997760) := by decide +kernel


theorem score343_4 : taggedBlock4 B343 tags343_6 = (-7866724452480934104603014784000) := by decide +kernel


theorem score343_5 : Erdos23Certificate89H8.block5 B343 = (-2827685080935792000000000000000) := by decide +kernel


theorem score343_6 : taggedBlock6 B343 tags343_6 = (-5581031539038056640000000000000) := by decide +kernel


theorem score343_7 : taggedBlock7 B343 tags343_6 = (0) := by decide +kernel


theorem score343_8 : fastTagged15 B343 tags343_4 + 0 = (5570339921236167163502166938880) := by decide +kernel


theorem score343_9 : taggedBlock9 B343 tags343_6 = (-21515293765590831360000000000000) := by decide +kernel


theorem score343_10 : fastTagged21 B343 tags343_4 + 0 = (6915331094231389892828199920640) := by decide +kernel


theorem score343_11 : taggedBlock11 B343 tags343_6 = (-4331772889944192000000000000000) := by decide +kernel


theorem score343_12 : taggedBlock12 B343 tags343_6 = (-23850283702377686400000000000000) := by decide +kernel


theorem score343_13 : fastTagged29 B343 tags343_3 + 0 = (-1370991231097648231077104313600) := by decide +kernel


theorem score343_14 : fastTagged30 B343 tags343_4 + 0 = (-13527549439283209409681320857600) := by decide +kernel


theorem score343_15 : fastTagged31 B343 tags343_4 + 0 = (1156659377462232493991619287040) := by decide +kernel


theorem score343_16 : taggedBlock16 B343 tags343_6 = (0) := by decide +kernel


theorem score343_17 : fastTagged37 B343 tags343_3 + 0 = (2394189428597509814516244384000) := by decide +kernel


theorem score343_18 : taggedBlock18 B343 tags343_6 = (1119760357245092640000000000000) := by decide +kernel


theorem score343_19 : fastTagged43 B343 tags343_4 + 0 = (-2270087990545092428511709413120) := by decide +kernel


theorem score343_20 : taggedBlock20 B343 tags343_6 = (86409419080737836160000000000000) := by decide +kernel


theorem score343_21 : fastTagged48 B343 tags343_3 + 0 = (-1689136210702701770423801587200) := by decide +kernel


theorem score343_22 : fastTagged49 B343 tags343_2 + 0 = (3960376343822496232814433408000) := by decide +kernel


theorem score343_23 : taggedBlock23 B343 tags343_6 = (20412159081395558400000000000000) := by decide +kernel


theorem score343_24 : fastTagged51 B343 tags343_2 + 0 = (-2025423782809780224236837472000) := by decide +kernel


theorem score343_25 : Erdos23Certificate89H8.block25 B343 = (-4510166019374784384000000000000) := by decide +kernel


theorem score343_26 : taggedBlock26 B343 tags343_6 = (1700484991796384640000000000000) := by decide +kernel


theorem score343_27 : Erdos23Certificate89H8.compressedBlock27 B343 = (-952315030527094080000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked343 : score (Erdos23Enumeration.matrix 8 0x4499b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B343 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B343 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B343 x y = Erdos23Certificate89H8Core.B343 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B343 symmetric Erdos23Certificate89H8Core.tags343_2  Erdos23Certificate89H8Core.tags343_3  Erdos23Certificate89H8Core.tags343_4  Erdos23Certificate89H8Core.tags343_6
    Erdos23Certificate89H8Core.tagsOK343_2 Erdos23Certificate89H8Core.labelsOK343_2 Erdos23Certificate89H8Core.tagsOK343_3 Erdos23Certificate89H8Core.labelsOK343_3 Erdos23Certificate89H8Core.tagsOK343_4 Erdos23Certificate89H8Core.labelsOK343_4 Erdos23Certificate89H8Core.tagsOK343_6 Erdos23Certificate89H8Core.labelsOK343_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score343_0, Erdos23Certificate89H8Core.score343_1, Erdos23Certificate89H8Core.score343_2, Erdos23Certificate89H8Core.score343_3, Erdos23Certificate89H8Core.score343_4, Erdos23Certificate89H8Core.score343_5, Erdos23Certificate89H8Core.score343_6, Erdos23Certificate89H8Core.score343_7, Erdos23Certificate89H8Core.score343_8, Erdos23Certificate89H8Core.score343_9, Erdos23Certificate89H8Core.score343_10, Erdos23Certificate89H8Core.score343_11, Erdos23Certificate89H8Core.score343_12, Erdos23Certificate89H8Core.score343_13, Erdos23Certificate89H8Core.score343_14, Erdos23Certificate89H8Core.score343_15, Erdos23Certificate89H8Core.score343_16, Erdos23Certificate89H8Core.score343_17, Erdos23Certificate89H8Core.score343_18, Erdos23Certificate89H8Core.score343_19, Erdos23Certificate89H8Core.score343_20, Erdos23Certificate89H8Core.score343_21, Erdos23Certificate89H8Core.score343_22, Erdos23Certificate89H8Core.score343_23, Erdos23Certificate89H8Core.score343_24, Erdos23Certificate89H8Core.score343_25, Erdos23Certificate89H8Core.score343_26, Erdos23Certificate89H8Core.score343_27]
  decide +kernel

end Erdos23Certificate89H8
