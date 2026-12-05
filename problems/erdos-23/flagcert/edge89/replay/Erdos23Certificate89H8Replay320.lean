import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B320 : Matrix 8 := fromRows 8 #[6, 57, 89, 6, 6, 2, 4, 0]

def tags320_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK320_2 : checkFootprintTags B320 2 tags320_2 = true := by decide +kernel
theorem labelsOK320_2 : checkTagLabels models2 tags320_2 = true := by decide +kernel

def tags320_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (1, [1, 5, 2]), (1, [2, 6, 1]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (1, [2, 3, 5]), (3, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK320_3 : checkFootprintTags B320 3 tags320_3 = true := by decide +kernel
theorem labelsOK320_3 : checkTagLabels models3 tags320_3 = true := by decide +kernel

def tags320_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (13, [0, 1, 5, 2]), (13, [0, 2, 6, 1]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (3, [2, 0, 3, 5]), (11, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (3, [2, 0, 4, 5]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (3, [2, 0, 6, 5]), (1, [0, 2, 5, 7]), (3, [2, 0, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (13, [1, 3, 2, 5]), (13, [2, 3, 1, 6]), (3, [3, 1, 2, 7]), (13, [1, 4, 2, 5]), (13, [2, 4, 1, 6]), (3, [4, 1, 2, 7]), (12, [1, 2, 6, 5]), (1, [1, 5, 2, 7]), (1, [2, 6, 1, 7]), (11, [1, 3, 4, 5]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (3, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (3, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (3, [2, 3, 4, 5]), (11, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [2, 3, 6, 5]), (1, [2, 3, 5, 7]), (3, [2, 3, 6, 7]), (3, [2, 4, 6, 5]), (1, [2, 4, 5, 7]), (3, [2, 4, 6, 7]), (1, [2, 6, 5, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK320_4 : checkFootprintTags B320 4 tags320_4 = true := by decide +kernel
theorem labelsOK320_4 : checkTagLabels models4 tags320_4 = true := by decide +kernel

def tags320_6 : List (RootTag 8) := [(1246, [1, 2, 0, 3, 4, 5]), (1246, [2, 1, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (1182, [1, 2, 0, 3, 6, 5]), (94, [1, 2, 0, 3, 5, 7]), (94, [2, 1, 0, 3, 6, 7]), (1182, [1, 2, 0, 4, 6, 5]), (94, [1, 2, 0, 4, 5, 7]), (94, [2, 1, 0, 4, 6, 7]), (86, [1, 2, 0, 6, 5, 7]), (75, [1, 0, 3, 4, 5, 6]), (75, [1, 0, 3, 4, 5, 7]), (11, [1, 0, 3, 4, 6, 7]), (11, [1, 0, 3, 5, 6, 7]), (11, [1, 0, 4, 5, 6, 7]), (75, [2, 0, 3, 4, 6, 5]), (11, [2, 0, 3, 4, 5, 7]), (75, [2, 0, 3, 4, 6, 7]), (11, [2, 0, 3, 6, 5, 7]), (11, [2, 0, 4, 6, 5, 7]), (0, [0, 3, 4, 5, 6, 7]), (1182, [1, 2, 3, 4, 6, 5]), (94, [1, 2, 3, 4, 5, 7]), (94, [2, 1, 3, 4, 6, 7]), (86, [1, 2, 3, 6, 5, 7]), (86, [1, 2, 4, 6, 5, 7]), (11, [1, 3, 4, 5, 6, 7]), (11, [2, 3, 4, 6, 5, 7])]
theorem tagsOK320_6 : checkFootprintTags B320 6 tags320_6 = true := by decide +kernel
theorem labelsOK320_6 : checkTagLabels models6 tags320_6 = true := by decide +kernel


theorem score320_0 : Erdos23Certificate89H8.block0 B320 = (3947430764153479680000000000000) := by decide +kernel


theorem score320_1 : fastTagged1 B320 tags320_4 + 0 = (9309185031768019591339211788800) := by decide +kernel


theorem score320_2 : Erdos23Certificate89H8.independentPairScore B320 + (tg3 B320 tags320_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score320_3 : fastTagged4 B320 tags320_4 + 0 = (4129947296863992530709431140800) := by decide +kernel


theorem score320_4 : taggedBlock4 B320 tags320_6 = (0) := by decide +kernel


theorem score320_5 : Erdos23Certificate89H8.block5 B320 = (3604058522877415680000000000000) := by decide +kernel


theorem score320_6 : taggedBlock6 B320 tags320_6 = (-12202160832157297126046289984000) := by decide +kernel


theorem score320_7 : taggedBlock7 B320 tags320_6 = (0) := by decide +kernel


theorem score320_8 : fastTagged15 B320 tags320_4 + 0 = (7933468022435671496526456627840) := by decide +kernel


theorem score320_9 : taggedBlock9 B320 tags320_6 = (-342315711302906880000000000000) := by decide +kernel


theorem score320_10 : fastTagged21 B320 tags320_4 + 0 = (5915821689436002970283803031040) := by decide +kernel


theorem score320_11 : taggedBlock11 B320 tags320_6 = (2090051071343262720000000000000) := by decide +kernel


theorem score320_12 : taggedBlock12 B320 tags320_6 = (0) := by decide +kernel


theorem score320_13 : fastTagged29 B320 tags320_3 + 0 = (-4581896224105102303254534912000) := by decide +kernel


theorem score320_14 : fastTagged30 B320 tags320_4 + 0 = (14705955332647741313135738772480) := by decide +kernel


theorem score320_15 : fastTagged31 B320 tags320_4 + 0 = (258146371474580329963145763840) := by decide +kernel


theorem score320_16 : taggedBlock16 B320 tags320_6 = (-2039807201508679680000000000000) := by decide +kernel


theorem score320_17 : fastTagged37 B320 tags320_3 + 0 = (32254895364789442203661332499200) := by decide +kernel


theorem score320_18 : taggedBlock18 B320 tags320_6 = (12570285466047909600000000000000) := by decide +kernel


theorem score320_19 : fastTagged43 B320 tags320_4 + 0 = (3101924964297072429440611948800) := by decide +kernel


theorem score320_20 : taggedBlock20 B320 tags320_6 = (-31854554779016027520000000000000) := by decide +kernel


theorem score320_21 : fastTagged48 B320 tags320_3 + 0 = (7370443139506119896505091286400) := by decide +kernel


theorem score320_22 : fastTagged49 B320 tags320_2 + 0 = (5199339907207585767026599200000) := by decide +kernel


theorem score320_23 : taggedBlock23 B320 tags320_6 = (0) := by decide +kernel


theorem score320_24 : fastTagged51 B320 tags320_2 + 0 = (151379168581605402712045094400) := by decide +kernel


theorem score320_25 : Erdos23Certificate89H8.block25 B320 = (17923103596078547328000000000000) := by decide +kernel


theorem score320_26 : taggedBlock26 B320 tags320_6 = (0) := by decide +kernel


theorem score320_27 : Erdos23Certificate89H8.compressedBlock27 B320 = (-22437859651225603200000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked320 : score (Erdos23Enumeration.matrix 8 0x209b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B320 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B320 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B320 x y = Erdos23Certificate89H8Core.B320 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B320 symmetric Erdos23Certificate89H8Core.tags320_2  Erdos23Certificate89H8Core.tags320_3  Erdos23Certificate89H8Core.tags320_4  Erdos23Certificate89H8Core.tags320_6
    Erdos23Certificate89H8Core.tagsOK320_2 Erdos23Certificate89H8Core.labelsOK320_2 Erdos23Certificate89H8Core.tagsOK320_3 Erdos23Certificate89H8Core.labelsOK320_3 Erdos23Certificate89H8Core.tagsOK320_4 Erdos23Certificate89H8Core.labelsOK320_4 Erdos23Certificate89H8Core.tagsOK320_6 Erdos23Certificate89H8Core.labelsOK320_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score320_0, Erdos23Certificate89H8Core.score320_1, Erdos23Certificate89H8Core.score320_2, Erdos23Certificate89H8Core.score320_3, Erdos23Certificate89H8Core.score320_4, Erdos23Certificate89H8Core.score320_5, Erdos23Certificate89H8Core.score320_6, Erdos23Certificate89H8Core.score320_7, Erdos23Certificate89H8Core.score320_8, Erdos23Certificate89H8Core.score320_9, Erdos23Certificate89H8Core.score320_10, Erdos23Certificate89H8Core.score320_11, Erdos23Certificate89H8Core.score320_12, Erdos23Certificate89H8Core.score320_13, Erdos23Certificate89H8Core.score320_14, Erdos23Certificate89H8Core.score320_15, Erdos23Certificate89H8Core.score320_16, Erdos23Certificate89H8Core.score320_17, Erdos23Certificate89H8Core.score320_18, Erdos23Certificate89H8Core.score320_19, Erdos23Certificate89H8Core.score320_20, Erdos23Certificate89H8Core.score320_21, Erdos23Certificate89H8Core.score320_22, Erdos23Certificate89H8Core.score320_23, Erdos23Certificate89H8Core.score320_24, Erdos23Certificate89H8Core.score320_25, Erdos23Certificate89H8Core.score320_26, Erdos23Certificate89H8Core.score320_27]
  decide +kernel

end Erdos23Certificate89H8
