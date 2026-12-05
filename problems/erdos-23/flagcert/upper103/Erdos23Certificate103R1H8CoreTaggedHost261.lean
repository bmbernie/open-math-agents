import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags261_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (3, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (11, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (13, [0, 2, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (11, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (3, [4, 0, 5, 3]),
  (3, [0, 4, 6, 3]),
  (1, [0, 4, 3, 7]),
  (1, [0, 6, 3, 5]),
  (0, [0, 3, 5, 7]),
  (1, [0, 6, 3, 7]),
  (13, [0, 4, 5, 6]),
  (3, [4, 0, 5, 7]),
  (3, [0, 4, 6, 7]),
  (1, [0, 6, 5, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (1, [1, 5, 2, 6]),
  (1, [1, 5, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 5, 4, 3]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (3, [5, 1, 4, 6]),
  (3, [5, 1, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [4, 5, 2, 6]),
  (1, [4, 5, 2, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK261_4 : checkFootprintTags host261 4 tags261_4 = true := by decide +kernel
theorem tagLabelsOK261_4 : checkTagLabels models4 tags261_4 = true := by decide +kernel

def tags261_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (75, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (77, [0, 1, 5, 2, 6]),
  (13, [0, 1, 5, 2, 7]),
  (11, [0, 1, 2, 6, 7]),
  (94, [1, 4, 0, 5, 3]),
  (77, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (77, [1, 0, 6, 3, 5]),
  (11, [1, 0, 3, 5, 7]),
  (13, [0, 1, 3, 6, 7]),
  (94, [0, 5, 1, 4, 6]),
  (30, [0, 5, 1, 4, 7]),
  (11, [0, 1, 4, 6, 7]),
  (13, [0, 1, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (77, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (13, [0, 2, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (13, [0, 2, 3, 6, 7]),
  (77, [0, 4, 5, 2, 6]),
  (13, [0, 4, 5, 2, 7]),
  (11, [0, 2, 4, 6, 7]),
  (3, [0, 2, 6, 5, 7]),
  (13, [0, 4, 5, 6, 3]),
  (3, [4, 0, 5, 3, 7]),
  (3, [0, 4, 6, 3, 7]),
  (1, [0, 6, 3, 5, 7]),
  (13, [0, 4, 5, 6, 7]),
  (86, [3, 5, 1, 4, 2]),
  (3, [3, 1, 2, 4, 6]),
  (3, [3, 1, 2, 4, 7]),
  (13, [1, 3, 2, 5, 6]),
  (13, [1, 3, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (3, [5, 1, 4, 2, 6]),
  (3, [5, 1, 4, 2, 7]),
  (0, [1, 2, 4, 6, 7]),
  (1, [1, 5, 2, 6, 7]),
  (13, [1, 5, 4, 3, 6]),
  (13, [1, 5, 4, 3, 7]),
  (1, [1, 3, 4, 6, 7]),
  (3, [1, 3, 5, 6, 7]),
  (3, [5, 1, 4, 6, 7]),
  (12, [2, 4, 5, 3, 6]),
  (12, [2, 4, 5, 3, 7]),
  (1, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [4, 5, 2, 6, 7]),
  (1, [4, 5, 3, 6, 7])
]
theorem tagsOK261_5 : checkFootprintTags host261 5 tags261_5 = true := by decide +kernel
theorem tagLabelsOK261_5 : checkTagLabels models5 tags261_5 = true := by decide +kernel

def tags261_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (1118, [0, 3, 1, 2, 4, 6]),
  (94, [0, 3, 1, 2, 4, 7]),
  (1197, [0, 1, 3, 2, 5, 6]),
  (94, [1, 2, 0, 3, 5, 7]),
  (94, [0, 3, 1, 2, 6, 7]),
  (1118, [0, 5, 1, 4, 2, 6]),
  (94, [0, 5, 1, 4, 2, 7]),
  (75, [0, 1, 2, 4, 6, 7]),
  (77, [0, 1, 5, 2, 6, 7]),
  (1197, [0, 1, 5, 4, 3, 6]),
  (94, [1, 4, 0, 5, 3, 7]),
  (77, [0, 1, 3, 4, 6, 7]),
  (77, [1, 0, 6, 3, 5, 7]),
  (94, [0, 5, 1, 4, 6, 7]),
  (1187, [0, 2, 4, 5, 3, 6]),
  (86, [2, 4, 0, 5, 3, 7]),
  (77, [0, 2, 3, 4, 6, 7]),
  (13, [0, 2, 3, 6, 5, 7]),
  (77, [0, 4, 5, 2, 6, 7]),
  (13, [0, 4, 5, 6, 3, 7]),
  (86, [3, 5, 1, 4, 2, 6]),
  (86, [3, 5, 1, 4, 2, 7]),
  (3, [3, 1, 2, 4, 6, 7]),
  (13, [1, 3, 2, 5, 6, 7]),
  (3, [5, 1, 4, 2, 6, 7]),
  (13, [1, 5, 4, 3, 6, 7]),
  (12, [2, 4, 5, 3, 6, 7])
]
theorem tagsOK261_6 : checkFootprintTags host261 6 tags261_6 = true := by decide +kernel
theorem tagLabelsOK261_6 : checkTagLabels models6 tags261_6 = true := by decide +kernel

theorem valueTagged261_0 : bTagged0 host261 tags261_4 tags261_5 tags261_6 = 52368723187200000000000 := by decide +kernel
theorem valueTagged261_1 : bTagged1 host261 tags261_4 tags261_5 tags261_6 = 327835779072000000000000 := by decide +kernel
theorem valueTagged261_2 : bTagged2 host261 tags261_4 tags261_5 tags261_6 = 752354555040000000000000 := by decide +kernel
theorem valueTagged261_3 : bTagged3 host261 tags261_4 tags261_5 tags261_6 = 0 := by decide +kernel
theorem valueTagged261_4 : bTagged4 host261 tags261_4 tags261_5 tags261_6 = 0 := by decide +kernel
theorem valueTagged261_5 : bTagged5 host261 tags261_4 tags261_5 tags261_6 = -90336660595339931366400 := by decide +kernel
theorem valueTagged261_6 : bTagged6 host261 tags261_4 tags261_5 tags261_6 = 15533995955395469581152000 := by decide +kernel
theorem valueTagged261_7 : bTagged7 host261 tags261_4 tags261_5 tags261_6 = -6347600610309897727824000 := by decide +kernel
theorem valueTagged261_8 : bTagged8 host261 tags261_4 tags261_5 tags261_6 = 1188987843023788513363200 := by decide +kernel
theorem valueTagged261_9 : bTagged9 host261 tags261_4 tags261_5 tags261_6 = 230301064623010773945600 := by decide +kernel
theorem valueTagged261_10 : bTagged10 host261 tags261_4 tags261_5 tags261_6 = 0 := by decide +kernel
theorem valueTagged261_11 : bTagged11 host261 tags261_4 tags261_5 tags261_6 = -3223304034581845198713600 := by decide +kernel
theorem valueTagged261_12 : bTagged12 host261 tags261_4 tags261_5 tags261_6 = 0 := by decide +kernel
theorem valueTagged261_13 : bTagged13 host261 tags261_4 tags261_5 tags261_6 = 0 := by decide +kernel
theorem valueTagged261_14 : bTagged14 host261 tags261_4 tags261_5 tags261_6 = -1579358467934591919062400 := by decide +kernel
theorem valueTagged261_15 : bTagged15 host261 tags261_4 tags261_5 tags261_6 = -6675434224608178400644800 := by decide +kernel
theorem valueTagged261_16 : bTagged16 host261 tags261_4 tags261_5 tags261_6 = 0 := by decide +kernel
theorem valueTagged261_17 : bTagged17 host261 tags261_4 tags261_5 tags261_6 = 122624165811075140878080 := by decide +kernel
theorem valueTagged261_18 : bTagged18 host261 tags261_4 tags261_5 tags261_6 = -702749332449584848946880 := by decide +kernel
theorem valueTagged261_19 : bTagged19 host261 tags261_4 tags261_5 tags261_6 = 352079574358131099584640 := by decide +kernel
end Erdos23Certificate103R1H8Core
