import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags117_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (11, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (13, [0, 1, 3, 6]),
  (13, [0, 1, 3, 7]),
  (3, [0, 1, 5, 4]),
  (3, [0, 1, 6, 4]),
  (3, [0, 1, 7, 4]),
  (11, [0, 1, 5, 6]),
  (11, [0, 1, 5, 7]),
  (11, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (3, [0, 2, 6, 3]),
  (3, [0, 2, 7, 3]),
  (13, [0, 2, 4, 5]),
  (13, [0, 2, 4, 6]),
  (13, [0, 2, 4, 7]),
  (11, [0, 2, 5, 6]),
  (11, [0, 2, 5, 7]),
  (11, [0, 2, 6, 7]),
  (12, [0, 3, 4, 5]),
  (12, [0, 3, 4, 6]),
  (12, [0, 3, 4, 7]),
  (3, [0, 5, 6, 3]),
  (3, [0, 5, 7, 3]),
  (3, [0, 6, 7, 3]),
  (3, [0, 5, 6, 4]),
  (3, [0, 5, 7, 4]),
  (3, [0, 6, 7, 4]),
  (11, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [3, 1, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (0, [2, 3, 5, 6]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (1, [2, 4, 5, 6]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK117_4 : checkFootprintTags host117 4 tags117_4 = true := by decide +kernel
theorem tagLabelsOK117_4 : checkTagLabels models4 tags117_4 = true := by decide +kernel

def tags117_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [0, 1, 3, 2, 6]),
  (77, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (77, [0, 2, 4, 1, 6]),
  (77, [0, 2, 4, 1, 7]),
  (75, [0, 1, 2, 5, 6]),
  (75, [0, 1, 2, 5, 7]),
  (75, [0, 1, 2, 6, 7]),
  (86, [0, 3, 1, 4, 5]),
  (86, [0, 3, 1, 4, 6]),
  (86, [0, 3, 1, 4, 7]),
  (77, [0, 1, 3, 5, 6]),
  (77, [0, 1, 3, 5, 7]),
  (77, [0, 1, 3, 6, 7]),
  (11, [0, 1, 5, 6, 4]),
  (11, [0, 1, 5, 7, 4]),
  (11, [0, 1, 6, 7, 4]),
  (75, [0, 1, 5, 6, 7]),
  (86, [0, 4, 2, 3, 5]),
  (86, [0, 4, 2, 3, 6]),
  (86, [0, 4, 2, 3, 7]),
  (11, [0, 2, 5, 6, 3]),
  (11, [0, 2, 5, 7, 3]),
  (11, [0, 2, 6, 7, 3]),
  (77, [0, 2, 4, 5, 6]),
  (77, [0, 2, 4, 5, 7]),
  (77, [0, 2, 4, 6, 7]),
  (75, [0, 2, 5, 6, 7]),
  (76, [0, 3, 4, 5, 6]),
  (76, [0, 3, 4, 5, 7]),
  (76, [0, 3, 4, 6, 7]),
  (11, [0, 5, 6, 7, 3]),
  (11, [0, 5, 6, 7, 4]),
  (13, [3, 4, 2, 1, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (1, [1, 3, 2, 5, 6]),
  (1, [1, 3, 2, 5, 7]),
  (1, [1, 3, 2, 6, 7]),
  (1, [2, 4, 1, 5, 6]),
  (1, [2, 4, 1, 5, 7]),
  (1, [2, 4, 1, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (3, [3, 1, 4, 5, 6]),
  (3, [3, 1, 4, 5, 7]),
  (3, [3, 1, 4, 6, 7]),
  (1, [1, 3, 5, 6, 7]),
  (0, [1, 4, 5, 6, 7]),
  (3, [4, 2, 3, 5, 6]),
  (3, [4, 2, 3, 5, 7]),
  (3, [4, 2, 3, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (1, [2, 4, 5, 6, 7]),
  (1, [3, 4, 5, 6, 7])
]
theorem tagsOK117_5 : checkFootprintTags host117 5 tags117_5 = true := by decide +kernel
theorem tagLabelsOK117_5 : checkTagLabels models5 tags117_5 = true := by decide +kernel

def tags117_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (1260, [0, 3, 4, 2, 1, 7]),
  (1101, [0, 1, 3, 2, 5, 6]),
  (1101, [0, 1, 3, 2, 5, 7]),
  (1101, [0, 1, 3, 2, 6, 7]),
  (1101, [0, 2, 4, 1, 5, 6]),
  (1101, [0, 2, 4, 1, 5, 7]),
  (1101, [0, 2, 4, 1, 6, 7]),
  (1099, [0, 1, 2, 5, 6, 7]),
  (1110, [0, 3, 1, 4, 5, 6]),
  (1110, [0, 3, 1, 4, 5, 7]),
  (1110, [0, 3, 1, 4, 6, 7]),
  (1101, [0, 1, 3, 5, 6, 7]),
  (75, [0, 1, 5, 6, 7, 4]),
  (1110, [0, 4, 2, 3, 5, 6]),
  (1110, [0, 4, 2, 3, 5, 7]),
  (1110, [0, 4, 2, 3, 6, 7]),
  (75, [0, 2, 5, 6, 7, 3]),
  (1101, [0, 2, 4, 5, 6, 7]),
  (1100, [0, 3, 4, 5, 6, 7]),
  (13, [3, 4, 2, 1, 5, 6]),
  (13, [3, 4, 2, 1, 5, 7]),
  (13, [3, 4, 2, 1, 6, 7]),
  (1, [1, 3, 2, 5, 6, 7]),
  (1, [2, 4, 1, 5, 6, 7]),
  (3, [3, 1, 4, 5, 6, 7]),
  (3, [4, 2, 3, 5, 6, 7])
]
theorem tagsOK117_6 : checkFootprintTags host117 6 tags117_6 = true := by decide +kernel
theorem tagLabelsOK117_6 : checkTagLabels models6 tags117_6 = true := by decide +kernel

theorem valueTagged117_0 : bTagged0 host117 tags117_4 tags117_5 tags117_6 = 2504103131980800000000000 := by decide +kernel
theorem valueTagged117_1 : bTagged1 host117 tags117_4 tags117_5 tags117_6 = -138615128064000000000000 := by decide +kernel
theorem valueTagged117_2 : bTagged2 host117 tags117_4 tags117_5 tags117_6 = 662745575520000000000000 := by decide +kernel
theorem valueTagged117_3 : bTagged3 host117 tags117_4 tags117_5 tags117_6 = 0 := by decide +kernel
theorem valueTagged117_4 : bTagged4 host117 tags117_4 tags117_5 tags117_6 = 0 := by decide +kernel
theorem valueTagged117_5 : bTagged5 host117 tags117_4 tags117_5 tags117_6 = -375466392345904123219200 := by decide +kernel
theorem valueTagged117_6 : bTagged6 host117 tags117_4 tags117_5 tags117_6 = -16856660308717389587328000 := by decide +kernel
theorem valueTagged117_7 : bTagged7 host117 tags117_4 tags117_5 tags117_6 = 7543978658198780722848000 := by decide +kernel
theorem valueTagged117_8 : bTagged8 host117 tags117_4 tags117_5 tags117_6 = 0 := by decide +kernel
theorem valueTagged117_9 : bTagged9 host117 tags117_4 tags117_5 tags117_6 = 0 := by decide +kernel
theorem valueTagged117_10 : bTagged10 host117 tags117_4 tags117_5 tags117_6 = 0 := by decide +kernel
theorem valueTagged117_11 : bTagged11 host117 tags117_4 tags117_5 tags117_6 = 6250485199979984699750400 := by decide +kernel
theorem valueTagged117_12 : bTagged12 host117 tags117_4 tags117_5 tags117_6 = 0 := by decide +kernel
theorem valueTagged117_13 : bTagged13 host117 tags117_4 tags117_5 tags117_6 = 0 := by decide +kernel
theorem valueTagged117_14 : bTagged14 host117 tags117_4 tags117_5 tags117_6 = -4316118231672395731886400 := by decide +kernel
theorem valueTagged117_15 : bTagged15 host117 tags117_4 tags117_5 tags117_6 = 1028302643034300795897600 := by decide +kernel
theorem valueTagged117_16 : bTagged16 host117 tags117_4 tags117_5 tags117_6 = 6241375107056431481472000 := by decide +kernel
theorem valueTagged117_17 : bTagged17 host117 tags117_4 tags117_5 tags117_6 = -1030956804568762904563200 := by decide +kernel
theorem valueTagged117_18 : bTagged18 host117 tags117_4 tags117_5 tags117_6 = 914770979641019271162240 := by decide +kernel
theorem valueTagged117_19 : bTagged19 host117 tags117_4 tags117_5 tags117_6 = -2486258314840144757630400 := by decide +kernel
end Erdos23Certificate103R1H8Core
