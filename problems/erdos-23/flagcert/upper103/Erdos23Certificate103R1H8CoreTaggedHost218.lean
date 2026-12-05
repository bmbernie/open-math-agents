import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags218_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (13, [0, 1, 7, 2]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (11, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (13, [0, 1, 6, 4]),
  (13, [0, 1, 7, 4]),
  (13, [0, 1, 6, 5]),
  (13, [0, 1, 7, 5]),
  (11, [1, 0, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (1, [0, 5, 3, 6]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (3, [0, 4, 5, 6]),
  (3, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (13, [1, 3, 2, 6]),
  (13, [1, 3, 2, 7]),
  (0, [1, 2, 4, 5]),
  (1, [1, 6, 2, 4]),
  (1, [1, 7, 2, 4]),
  (1, [1, 6, 2, 5]),
  (1, [1, 7, 2, 5]),
  (3, [1, 6, 7, 2]),
  (1, [1, 3, 4, 5]),
  (3, [1, 3, 6, 4]),
  (3, [1, 3, 7, 4]),
  (3, [1, 3, 6, 5]),
  (3, [1, 3, 7, 5]),
  (11, [1, 3, 6, 7]),
  (1, [1, 6, 4, 5]),
  (1, [1, 7, 4, 5]),
  (3, [1, 6, 7, 4]),
  (3, [1, 6, 7, 5]),
  (1, [2, 3, 4, 5]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (0, [2, 4, 5, 6]),
  (0, [2, 4, 5, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK218_4 : checkFootprintTags host218 4 tags218_4 = true := by decide +kernel
theorem tagLabelsOK218_4 : checkTagLabels models4 tags218_4 = true := by decide +kernel

def tags218_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [1, 2, 0, 3, 6]),
  (94, [1, 2, 0, 3, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 1, 6, 2, 4]),
  (77, [0, 1, 7, 2, 4]),
  (77, [0, 1, 6, 2, 5]),
  (77, [0, 1, 7, 2, 5]),
  (77, [1, 0, 2, 6, 7]),
  (77, [0, 1, 3, 4, 5]),
  (77, [1, 0, 4, 3, 6]),
  (77, [1, 0, 4, 3, 7]),
  (77, [1, 0, 5, 3, 6]),
  (77, [1, 0, 5, 3, 7]),
  (75, [1, 0, 3, 6, 7]),
  (77, [0, 1, 6, 4, 5]),
  (77, [0, 1, 7, 4, 5]),
  (77, [1, 0, 4, 6, 7]),
  (77, [1, 0, 5, 6, 7]),
  (77, [0, 2, 3, 4, 5]),
  (13, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (13, [0, 2, 3, 5, 6]),
  (13, [0, 2, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (11, [0, 2, 4, 5, 6]),
  (11, [0, 2, 4, 5, 7]),
  (3, [0, 2, 4, 6, 7]),
  (3, [0, 2, 5, 6, 7]),
  (3, [0, 4, 5, 3, 6]),
  (3, [0, 4, 5, 3, 7]),
  (1, [0, 4, 3, 6, 7]),
  (1, [0, 5, 3, 6, 7]),
  (3, [0, 4, 5, 6, 7]),
  (3, [3, 1, 2, 4, 5]),
  (13, [1, 3, 2, 6, 4]),
  (13, [1, 3, 2, 7, 4]),
  (13, [1, 3, 2, 6, 5]),
  (13, [1, 3, 2, 7, 5]),
  (77, [1, 3, 2, 6, 7]),
  (1, [1, 6, 2, 4, 5]),
  (1, [1, 7, 2, 4, 5]),
  (3, [1, 6, 7, 2, 4]),
  (3, [1, 6, 7, 2, 5]),
  (3, [1, 3, 6, 4, 5]),
  (3, [1, 3, 7, 4, 5]),
  (11, [1, 3, 6, 7, 4]),
  (11, [1, 3, 6, 7, 5]),
  (3, [1, 6, 7, 4, 5]),
  (1, [2, 3, 4, 5, 6]),
  (1, [2, 3, 4, 5, 7]),
  (1, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK218_5 : checkFootprintTags host218 5 tags218_5 = true := by decide +kernel
theorem tagLabelsOK218_5 : checkTagLabels models5 tags218_5 = true := by decide +kernel

def tags218_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (1197, [0, 1, 3, 2, 6, 4]),
  (1197, [0, 1, 3, 2, 7, 4]),
  (1197, [0, 1, 3, 2, 6, 5]),
  (1197, [0, 1, 3, 2, 7, 5]),
  (1118, [1, 2, 0, 3, 6, 7]),
  (1101, [0, 1, 6, 2, 4, 5]),
  (1101, [0, 1, 7, 2, 4, 5]),
  (1109, [0, 1, 6, 7, 2, 4]),
  (1109, [0, 1, 6, 7, 2, 5]),
  (1109, [0, 1, 3, 6, 4, 5]),
  (1109, [0, 1, 3, 7, 4, 5]),
  (1101, [1, 0, 4, 3, 6, 7]),
  (1101, [1, 0, 5, 3, 6, 7]),
  (1109, [0, 1, 6, 7, 4, 5]),
  (77, [0, 2, 3, 4, 5, 6]),
  (77, [0, 2, 3, 4, 5, 7]),
  (13, [0, 2, 3, 4, 6, 7]),
  (13, [0, 2, 3, 5, 6, 7]),
  (11, [0, 2, 4, 5, 6, 7]),
  (3, [0, 4, 5, 3, 6, 7]),
  (13, [1, 3, 2, 6, 4, 5]),
  (13, [1, 3, 2, 7, 4, 5]),
  (77, [1, 3, 2, 6, 7, 4]),
  (77, [1, 3, 2, 6, 7, 5]),
  (3, [1, 6, 7, 2, 4, 5]),
  (11, [1, 3, 6, 7, 4, 5]),
  (1, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK218_6 : checkFootprintTags host218 6 tags218_6 = true := by decide +kernel
theorem tagLabelsOK218_6 : checkTagLabels models6 tags218_6 = true := by decide +kernel

theorem valueTagged218_0 : bTagged0 host218 tags218_4 tags218_5 tags218_6 = -2439322501017600000000000 := by decide +kernel
theorem valueTagged218_1 : bTagged1 host218 tags218_4 tags218_5 tags218_6 = -840491728896000000000000 := by decide +kernel
theorem valueTagged218_2 : bTagged2 host218 tags218_4 tags218_5 tags218_6 = 1288552152384000000000000 := by decide +kernel
theorem valueTagged218_3 : bTagged3 host218 tags218_4 tags218_5 tags218_6 = 0 := by decide +kernel
theorem valueTagged218_4 : bTagged4 host218 tags218_4 tags218_5 tags218_6 = 0 := by decide +kernel
theorem valueTagged218_5 : bTagged5 host218 tags218_4 tags218_5 tags218_6 = -10365113169363523445203200 := by decide +kernel
theorem valueTagged218_6 : bTagged6 host218 tags218_4 tags218_5 tags218_6 = 12158567255539362048537600 := by decide +kernel
theorem valueTagged218_7 : bTagged7 host218 tags218_4 tags218_5 tags218_6 = -2402791216733203834176000 := by decide +kernel
theorem valueTagged218_8 : bTagged8 host218 tags218_4 tags218_5 tags218_6 = -1383938612453617374931200 := by decide +kernel
theorem valueTagged218_9 : bTagged9 host218 tags218_4 tags218_5 tags218_6 = 0 := by decide +kernel
theorem valueTagged218_10 : bTagged10 host218 tags218_4 tags218_5 tags218_6 = 0 := by decide +kernel
theorem valueTagged218_11 : bTagged11 host218 tags218_4 tags218_5 tags218_6 = 6464819322691969773772800 := by decide +kernel
theorem valueTagged218_12 : bTagged12 host218 tags218_4 tags218_5 tags218_6 = 0 := by decide +kernel
theorem valueTagged218_13 : bTagged13 host218 tags218_4 tags218_5 tags218_6 = 0 := by decide +kernel
theorem valueTagged218_14 : bTagged14 host218 tags218_4 tags218_5 tags218_6 = 23358168427408906444800 := by decide +kernel
theorem valueTagged218_15 : bTagged15 host218 tags218_4 tags218_5 tags218_6 = 0 := by decide +kernel
theorem valueTagged218_16 : bTagged16 host218 tags218_4 tags218_5 tags218_6 = 0 := by decide +kernel
theorem valueTagged218_17 : bTagged17 host218 tags218_4 tags218_5 tags218_6 = -1034749175029376596968960 := by decide +kernel
theorem valueTagged218_18 : bTagged18 host218 tags218_4 tags218_5 tags218_6 = 1170338573630229300374400 := by decide +kernel
theorem valueTagged218_19 : bTagged19 host218 tags218_4 tags218_5 tags218_6 = -2697470253879040057977600 := by decide +kernel
end Erdos23Certificate103R1H8Core
