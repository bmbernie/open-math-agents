import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags189_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (13, [0, 2, 6, 1]),
  (11, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [1, 3, 6, 0]),
  (13, [0, 1, 3, 7]),
  (3, [1, 0, 5, 4]),
  (1, [0, 1, 4, 6]),
  (3, [0, 1, 7, 4]),
  (3, [1, 0, 5, 6]),
  (30, [0, 5, 1, 7]),
  (3, [0, 1, 7, 6]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (13, [2, 6, 3, 0]),
  (3, [0, 2, 7, 3]),
  (11, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (13, [0, 2, 4, 7]),
  (11, [2, 0, 5, 6]),
  (30, [0, 5, 2, 7]),
  (13, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (3, [3, 4, 6, 0]),
  (12, [0, 3, 4, 7]),
  (1, [3, 6, 0, 5]),
  (3, [7, 0, 5, 3]),
  (12, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (3, [7, 0, 5, 4]),
  (1, [0, 7, 4, 6]),
  (3, [7, 0, 5, 6]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (13, [3, 6, 2, 1]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (3, [2, 4, 6, 1]),
  (1, [2, 4, 1, 7]),
  (13, [2, 5, 1, 6]),
  (11, [5, 1, 2, 7]),
  (1, [2, 6, 1, 7]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 3, 6, 5]),
  (13, [1, 5, 7, 3]),
  (3, [3, 1, 6, 7]),
  (1, [1, 5, 4, 6]),
  (3, [5, 1, 7, 4]),
  (0, [1, 4, 6, 7]),
  (3, [5, 1, 7, 6]),
  (13, [2, 4, 3, 5]),
  (30, [2, 3, 4, 6]),
  (3, [4, 2, 3, 7]),
  (13, [2, 6, 3, 5]),
  (3, [5, 2, 7, 3]),
  (3, [6, 2, 3, 7]),
  (11, [2, 4, 5, 6]),
  (13, [2, 5, 7, 4]),
  (3, [2, 4, 6, 7]),
  (13, [2, 5, 7, 6]),
  (3, [3, 4, 6, 5]),
  (12, [3, 5, 7, 4]),
  (3, [3, 4, 6, 7]),
  (12, [3, 5, 7, 6]),
  (1, [5, 7, 4, 6])
]
theorem tagsOK189_4 : checkFootprintTags host189 4 tags189_4 = true := by decide +kernel
theorem tagLabelsOK189_4 : checkTagLabels models4 tags189_4 = true := by decide +kernel

def tags189_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (236, [0, 3, 6, 2, 1]),
  (77, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [2, 0, 1, 4, 6]),
  (77, [0, 2, 4, 1, 7]),
  (94, [2, 1, 0, 5, 6]),
  (222, [0, 5, 1, 2, 7]),
  (77, [0, 2, 6, 1, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [3, 1, 0, 4, 6]),
  (86, [0, 3, 1, 4, 7]),
  (77, [1, 3, 6, 0, 5]),
  (94, [1, 7, 0, 5, 3]),
  (86, [0, 3, 1, 6, 7]),
  (3, [1, 0, 5, 4, 6]),
  (30, [0, 5, 1, 7, 4]),
  (3, [0, 1, 7, 4, 6]),
  (30, [0, 5, 1, 7, 6]),
  (77, [2, 4, 3, 0, 5]),
  (94, [2, 3, 4, 6, 0]),
  (86, [0, 4, 2, 3, 7]),
  (77, [2, 6, 3, 0, 5]),
  (30, [0, 5, 2, 7, 3]),
  (86, [0, 6, 2, 3, 7]),
  (75, [2, 0, 4, 5, 6]),
  (94, [2, 7, 0, 5, 4]),
  (77, [2, 0, 7, 4, 6]),
  (94, [2, 7, 0, 5, 6]),
  (3, [3, 4, 6, 0, 5]),
  (76, [7, 3, 4, 0, 5]),
  (76, [3, 0, 7, 4, 6]),
  (76, [7, 3, 6, 0, 5]),
  (3, [7, 0, 5, 4, 6]),
  (236, [1, 2, 4, 3, 5]),
  (94, [3, 2, 4, 6, 1]),
  (13, [3, 4, 2, 1, 7]),
  (236, [1, 2, 6, 3, 5]),
  (77, [5, 1, 3, 2, 7]),
  (13, [3, 6, 2, 1, 7]),
  (77, [2, 5, 1, 4, 6]),
  (77, [5, 2, 4, 1, 7]),
  (3, [2, 4, 6, 1, 7]),
  (77, [5, 2, 6, 1, 7]),
  (77, [3, 1, 5, 4, 6]),
  (86, [3, 5, 1, 7, 4]),
  (11, [3, 1, 4, 6, 7]),
  (86, [3, 5, 1, 7, 6]),
  (3, [5, 1, 7, 4, 6]),
  (94, [2, 3, 4, 6, 5]),
  (86, [4, 5, 2, 7, 3]),
  (30, [2, 3, 4, 6, 7]),
  (86, [5, 6, 2, 3, 7]),
  (77, [2, 5, 7, 4, 6]),
  (76, [3, 5, 7, 4, 6])
]
theorem tagsOK189_5 : checkFootprintTags host189 5 tags189_5 = true := by decide +kernel
theorem tagLabelsOK189_5 : checkTagLabels models5 tags189_5 = true := by decide +kernel

def tags189_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [2, 3, 1, 0, 4, 6]),
  (1260, [0, 3, 4, 2, 1, 7]),
  (3308, [1, 2, 6, 3, 0, 5]),
  (3302, [0, 5, 1, 3, 2, 7]),
  (1260, [0, 3, 6, 2, 1, 7]),
  (1118, [2, 1, 0, 5, 4, 6]),
  (3302, [0, 5, 2, 4, 1, 7]),
  (1109, [0, 2, 4, 6, 1, 7]),
  (3302, [0, 5, 2, 6, 1, 7]),
  (1109, [1, 3, 4, 6, 0, 5]),
  (3298, [1, 7, 3, 4, 0, 5]),
  (1110, [3, 0, 1, 7, 4, 6]),
  (3298, [1, 7, 3, 6, 0, 5]),
  (30, [0, 5, 1, 7, 4, 6]),
  (1118, [2, 3, 4, 6, 0, 5]),
  (3298, [2, 7, 4, 3, 0, 5]),
  (3298, [2, 3, 0, 7, 4, 6]),
  (3298, [2, 7, 6, 3, 0, 5]),
  (1118, [2, 7, 0, 5, 4, 6]),
  (1108, [3, 7, 0, 5, 4, 6]),
  (3308, [2, 3, 1, 5, 4, 6]),
  (1260, [5, 3, 4, 2, 1, 7]),
  (94, [3, 2, 4, 6, 1, 7]),
  (1260, [5, 3, 6, 2, 1, 7]),
  (1109, [2, 5, 1, 7, 4, 6]),
  (1110, [3, 5, 1, 7, 4, 6]),
  (3298, [2, 3, 5, 7, 4, 6])
]
theorem tagsOK189_6 : checkFootprintTags host189 6 tags189_6 = true := by decide +kernel
theorem tagLabelsOK189_6 : checkTagLabels models6 tags189_6 = true := by decide +kernel

theorem valueTagged189_0 : bTagged0 host189 tags189_4 tags189_5 tags189_6 = 8790369638400000000000 := by decide +kernel
theorem valueTagged189_1 : bTagged1 host189 tags189_4 tags189_5 tags189_6 = 0 := by decide +kernel
theorem valueTagged189_2 : bTagged2 host189 tags189_4 tags189_5 tags189_6 = -785707766688000000000000 := by decide +kernel
theorem valueTagged189_3 : bTagged3 host189 tags189_4 tags189_5 tags189_6 = -903124124900025838627200 := by decide +kernel
theorem valueTagged189_4 : bTagged4 host189 tags189_4 tags189_5 tags189_6 = 0 := by decide +kernel
theorem valueTagged189_5 : bTagged5 host189 tags189_4 tags189_5 tags189_6 = 0 := by decide +kernel
theorem valueTagged189_6 : bTagged6 host189 tags189_4 tags189_5 tags189_6 = 0 := by decide +kernel
theorem valueTagged189_7 : bTagged7 host189 tags189_4 tags189_5 tags189_6 = 2806719303974729292979200 := by decide +kernel
theorem valueTagged189_8 : bTagged8 host189 tags189_4 tags189_5 tags189_6 = -3661387073847931103942400 := by decide +kernel
theorem valueTagged189_9 : bTagged9 host189 tags189_4 tags189_5 tags189_6 = 0 := by decide +kernel
theorem valueTagged189_10 : bTagged10 host189 tags189_4 tags189_5 tags189_6 = 0 := by decide +kernel
theorem valueTagged189_11 : bTagged11 host189 tags189_4 tags189_5 tags189_6 = 5957426513991688617024000 := by decide +kernel
theorem valueTagged189_12 : bTagged12 host189 tags189_4 tags189_5 tags189_6 = 3699779067167431079577600 := by decide +kernel
theorem valueTagged189_13 : bTagged13 host189 tags189_4 tags189_5 tags189_6 = -9579536746283435722732800 := by decide +kernel
theorem valueTagged189_14 : bTagged14 host189 tags189_4 tags189_5 tags189_6 = 0 := by decide +kernel
theorem valueTagged189_15 : bTagged15 host189 tags189_4 tags189_5 tags189_6 = -2734539594986151722649600 := by decide +kernel
theorem valueTagged189_16 : bTagged16 host189 tags189_4 tags189_5 tags189_6 = 898109855679034925913600 := by decide +kernel
theorem valueTagged189_17 : bTagged17 host189 tags189_4 tags189_5 tags189_6 = 4557049523856876307958400 := by decide +kernel
theorem valueTagged189_18 : bTagged18 host189 tags189_4 tags189_5 tags189_6 = -1645361420959122394962240 := by decide +kernel
theorem valueTagged189_19 : bTagged19 host189 tags189_4 tags189_5 tags189_6 = 1323543816701292495229440 := by decide +kernel
end Erdos23Certificate103R1H8Core
