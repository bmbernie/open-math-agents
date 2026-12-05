import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags140_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (3, [1, 0, 6, 4]),
  (1, [0, 1, 4, 7]),
  (30, [0, 6, 1, 5]),
  (13, [0, 5, 7, 1]),
  (3, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 5, 6, 2]),
  (13, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (3, [5, 0, 6, 3]),
  (3, [5, 0, 7, 3]),
  (0, [0, 3, 6, 7]),
  (3, [5, 0, 6, 4]),
  (3, [5, 0, 7, 4]),
  (0, [0, 4, 6, 7]),
  (11, [5, 0, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (3, [1, 3, 6, 2]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (12, [1, 2, 4, 6]),
  (1, [2, 4, 1, 7]),
  (3, [6, 1, 5, 2]),
  (1, [5, 7, 1, 2]),
  (1, [1, 6, 2, 7]),
  (3, [3, 1, 4, 5]),
  (13, [1, 3, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 6, 5, 3]),
  (12, [1, 5, 7, 3]),
  (3, [1, 3, 6, 7]),
  (3, [6, 1, 5, 4]),
  (1, [5, 7, 1, 4]),
  (1, [1, 6, 4, 7]),
  (13, [5, 6, 1, 7]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (1, [5, 6, 2, 3]),
  (1, [5, 7, 2, 3]),
  (0, [2, 3, 6, 7]),
  (12, [2, 5, 6, 4]),
  (12, [2, 5, 7, 4]),
  (1, [2, 4, 6, 7]),
  (3, [5, 6, 7, 2]),
  (12, [3, 5, 6, 4]),
  (12, [3, 5, 7, 4]),
  (1, [3, 4, 6, 7]),
  (3, [5, 6, 7, 3]),
  (3, [5, 6, 7, 4])
]
theorem tagsOK140_4 : checkFootprintTags host140 4 tags140_4 = true := by decide +kernel
theorem tagLabelsOK140_4 : checkTagLabels models4 tags140_4 = true := by decide +kernel

def tags140_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [1, 0, 2, 3, 6]),
  (13, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (86, [1, 2, 0, 4, 6]),
  (13, [0, 2, 4, 1, 7]),
  (94, [0, 6, 1, 5, 2]),
  (77, [0, 5, 7, 1, 2]),
  (13, [0, 1, 6, 2, 7]),
  (86, [0, 3, 1, 4, 5]),
  (77, [1, 3, 4, 0, 6]),
  (13, [1, 3, 4, 0, 7]),
  (94, [1, 5, 0, 6, 3]),
  (86, [1, 5, 0, 7, 3]),
  (11, [1, 0, 3, 6, 7]),
  (30, [0, 6, 1, 5, 4]),
  (13, [0, 5, 7, 1, 4]),
  (3, [1, 0, 6, 4, 7]),
  (94, [5, 1, 0, 6, 7]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (13, [2, 4, 3, 0, 7]),
  (13, [0, 5, 6, 2, 3]),
  (13, [0, 5, 7, 2, 3]),
  (1, [0, 2, 3, 6, 7]),
  (86, [2, 5, 0, 6, 4]),
  (86, [2, 5, 0, 7, 4]),
  (3, [2, 0, 4, 6, 7]),
  (77, [5, 0, 2, 6, 7]),
  (76, [5, 3, 4, 0, 6]),
  (76, [5, 3, 4, 0, 7]),
  (1, [3, 4, 0, 6, 7]),
  (11, [5, 0, 6, 7, 3]),
  (11, [5, 0, 6, 7, 4]),
  (13, [3, 4, 2, 1, 5]),
  (86, [1, 4, 3, 2, 6]),
  (13, [3, 4, 2, 1, 7]),
  (13, [1, 6, 5, 3, 2]),
  (12, [1, 5, 7, 3, 2]),
  (3, [1, 3, 6, 2, 7]),
  (76, [6, 2, 4, 1, 5]),
  (12, [2, 5, 7, 4, 1]),
  (12, [1, 2, 4, 6, 7]),
  (13, [5, 6, 1, 7, 2]),
  (86, [3, 6, 1, 5, 4]),
  (76, [3, 5, 7, 1, 4]),
  (13, [1, 3, 4, 6, 7]),
  (86, [1, 5, 6, 7, 3]),
  (13, [5, 6, 1, 7, 4]),
  (76, [4, 5, 6, 2, 3]),
  (76, [4, 5, 7, 2, 3]),
  (3, [4, 2, 3, 6, 7]),
  (3, [5, 6, 7, 2, 3]),
  (76, [5, 2, 4, 6, 7]),
  (76, [5, 3, 4, 6, 7])
]
theorem tagsOK140_5 : checkFootprintTags host140 5 tags140_5 = true := by decide +kernel
theorem tagLabelsOK140_5 : checkTagLabels models5 tags140_5 = true := by decide +kernel

def tags140_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1197, [0, 1, 6, 5, 3, 2]),
  (1187, [0, 1, 5, 7, 3, 2]),
  (77, [1, 0, 2, 3, 6, 7]),
  (3298, [0, 6, 2, 4, 1, 5]),
  (1187, [0, 2, 5, 7, 4, 1]),
  (86, [1, 2, 0, 4, 6, 7]),
  (1197, [0, 5, 6, 1, 7, 2]),
  (3298, [1, 5, 3, 4, 0, 6]),
  (1196, [3, 5, 0, 1, 7, 4]),
  (77, [1, 3, 4, 0, 6, 7]),
  (1182, [1, 5, 0, 6, 7, 3]),
  (94, [5, 1, 0, 6, 7, 4]),
  (1196, [4, 5, 0, 2, 6, 3]),
  (1196, [4, 5, 0, 2, 7, 3]),
  (13, [2, 4, 3, 0, 6, 7]),
  (77, [5, 0, 2, 6, 7, 3]),
  (1110, [5, 2, 0, 4, 6, 7]),
  (1100, [5, 3, 4, 0, 6, 7]),
  (1196, [4, 6, 1, 3, 5, 2]),
  (1185, [3, 4, 5, 7, 2, 1]),
  (86, [1, 4, 3, 2, 6, 7]),
  (86, [1, 5, 6, 7, 3, 2]),
  (1185, [5, 6, 2, 4, 1, 7]),
  (1196, [3, 5, 6, 1, 7, 4]),
  (1108, [4, 5, 6, 7, 2, 3])
]
theorem tagsOK140_6 : checkFootprintTags host140 6 tags140_6 = true := by decide +kernel
theorem tagLabelsOK140_6 : checkTagLabels models6 tags140_6 = true := by decide +kernel

theorem valueTagged140_0 : bTagged0 host140 tags140_4 tags140_5 tags140_6 = -4390744803379200000000000 := by decide +kernel
theorem valueTagged140_1 : bTagged1 host140 tags140_4 tags140_5 tags140_6 = 0 := by decide +kernel
theorem valueTagged140_2 : bTagged2 host140 tags140_4 tags140_5 tags140_6 = -385597662048000000000000 := by decide +kernel
theorem valueTagged140_3 : bTagged3 host140 tags140_4 tags140_5 tags140_6 = 0 := by decide +kernel
theorem valueTagged140_4 : bTagged4 host140 tags140_4 tags140_5 tags140_6 = 0 := by decide +kernel
theorem valueTagged140_5 : bTagged5 host140 tags140_4 tags140_5 tags140_6 = 0 := by decide +kernel
theorem valueTagged140_6 : bTagged6 host140 tags140_4 tags140_5 tags140_6 = -13391367103547965077840000 := by decide +kernel
theorem valueTagged140_7 : bTagged7 host140 tags140_4 tags140_5 tags140_6 = -7005174065037939362284800 := by decide +kernel
theorem valueTagged140_8 : bTagged8 host140 tags140_4 tags140_5 tags140_6 = 12105489456474449440982400 := by decide +kernel
theorem valueTagged140_9 : bTagged9 host140 tags140_4 tags140_5 tags140_6 = 7653406247925318782481600 := by decide +kernel
theorem valueTagged140_10 : bTagged10 host140 tags140_4 tags140_5 tags140_6 = -115483341734908810272000 := by decide +kernel
theorem valueTagged140_11 : bTagged11 host140 tags140_4 tags140_5 tags140_6 = 12162951715518004813747200 := by decide +kernel
theorem valueTagged140_12 : bTagged12 host140 tags140_4 tags140_5 tags140_6 = -5121478519350375341664000 := by decide +kernel
theorem valueTagged140_13 : bTagged13 host140 tags140_4 tags140_5 tags140_6 = 0 := by decide +kernel
theorem valueTagged140_14 : bTagged14 host140 tags140_4 tags140_5 tags140_6 = 0 := by decide +kernel
theorem valueTagged140_15 : bTagged15 host140 tags140_4 tags140_5 tags140_6 = -1972221290896918357929600 := by decide +kernel
theorem valueTagged140_16 : bTagged16 host140 tags140_4 tags140_5 tags140_6 = 1488624533861429676326400 := by decide +kernel
theorem valueTagged140_17 : bTagged17 host140 tags140_4 tags140_5 tags140_6 = -195110236708376463750720 := by decide +kernel
theorem valueTagged140_18 : bTagged18 host140 tags140_4 tags140_5 tags140_6 = 125898633276799786273440 := by decide +kernel
theorem valueTagged140_19 : bTagged19 host140 tags140_4 tags140_5 tags140_6 = -1017379147376010975469440 := by decide +kernel
end Erdos23Certificate103R1H8Core
