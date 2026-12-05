import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags257_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 4, 5, 1]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (12, [0, 5, 6, 1]),
  (12, [0, 5, 7, 1]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (12, [0, 5, 6, 2]),
  (12, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (1, [5, 6, 0, 3]),
  (1, [5, 7, 0, 3]),
  (0, [0, 3, 6, 7]),
  (13, [4, 5, 6, 0]),
  (13, [4, 5, 7, 0]),
  (1, [0, 4, 6, 7]),
  (3, [5, 6, 7, 0]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [4, 5, 1, 2]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (1, [5, 6, 1, 2]),
  (1, [5, 7, 1, 2]),
  (0, [1, 2, 6, 7]),
  (12, [1, 4, 5, 3]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (12, [1, 5, 6, 3]),
  (12, [1, 5, 7, 3]),
  (1, [1, 3, 6, 7]),
  (3, [5, 4, 6, 1]),
  (3, [5, 4, 7, 1]),
  (0, [1, 4, 6, 7]),
  (3, [5, 6, 7, 1]),
  (12, [2, 4, 5, 3]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (12, [2, 5, 6, 3]),
  (12, [2, 5, 7, 3]),
  (1, [2, 3, 6, 7]),
  (3, [5, 4, 6, 2]),
  (3, [5, 4, 7, 2]),
  (0, [2, 4, 6, 7]),
  (3, [5, 6, 7, 2]),
  (3, [5, 4, 6, 3]),
  (3, [5, 4, 7, 3]),
  (0, [3, 4, 6, 7]),
  (3, [5, 6, 7, 3]),
  (11, [5, 4, 6, 7])
]
theorem tagsOK257_4 : checkFootprintTags host257 4 tags257_4 = true := by decide +kernel
theorem tagLabelsOK257_4 : checkTagLabels models4 tags257_4 = true := by decide +kernel

def tags257_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (77, [0, 4, 5, 1, 2]),
  (11, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (76, [0, 5, 6, 1, 2]),
  (76, [0, 5, 7, 1, 2]),
  (3, [0, 1, 2, 6, 7]),
  (86, [1, 4, 0, 5, 3]),
  (13, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (76, [1, 5, 6, 0, 3]),
  (76, [1, 5, 7, 0, 3]),
  (3, [1, 0, 3, 6, 7]),
  (86, [0, 5, 4, 6, 1]),
  (86, [0, 5, 4, 7, 1]),
  (3, [0, 1, 4, 6, 7]),
  (76, [5, 0, 1, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (13, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (76, [2, 5, 6, 0, 3]),
  (76, [2, 5, 7, 0, 3]),
  (3, [2, 0, 3, 6, 7]),
  (86, [0, 5, 4, 6, 2]),
  (86, [0, 5, 4, 7, 2]),
  (3, [0, 2, 4, 6, 7]),
  (76, [5, 0, 2, 6, 7]),
  (13, [4, 5, 6, 0, 3]),
  (13, [4, 5, 7, 0, 3]),
  (1, [0, 4, 3, 6, 7]),
  (3, [5, 6, 7, 0, 3]),
  (77, [5, 4, 0, 6, 7]),
  (76, [3, 4, 5, 1, 2]),
  (3, [3, 1, 2, 4, 6]),
  (3, [3, 1, 2, 4, 7]),
  (76, [3, 5, 6, 1, 2]),
  (76, [3, 5, 7, 1, 2]),
  (3, [3, 1, 2, 6, 7]),
  (3, [5, 4, 6, 1, 2]),
  (3, [5, 4, 7, 1, 2]),
  (0, [1, 2, 4, 6, 7]),
  (3, [5, 6, 7, 1, 2]),
  (76, [5, 1, 3, 4, 6]),
  (76, [5, 1, 3, 4, 7]),
  (1, [1, 3, 4, 6, 7]),
  (76, [5, 1, 3, 6, 7]),
  (11, [5, 4, 6, 7, 1]),
  (76, [5, 2, 3, 4, 6]),
  (76, [5, 2, 3, 4, 7]),
  (1, [2, 3, 4, 6, 7]),
  (76, [5, 2, 3, 6, 7]),
  (11, [5, 4, 6, 7, 2]),
  (11, [5, 4, 6, 7, 3])
]
theorem tagsOK257_5 : checkFootprintTags host257 5 tags257_5 = true := by decide +kernel
theorem tagLabelsOK257_5 : checkTagLabels models5 tags257_5 = true := by decide +kernel

def tags257_6 : List (RootTag 8) := [
  (3298, [0, 3, 4, 5, 1, 2]),
  (94, [0, 3, 1, 2, 4, 6]),
  (94, [0, 3, 1, 2, 4, 7]),
  (3296, [0, 3, 5, 6, 1, 2]),
  (3296, [0, 3, 5, 7, 1, 2]),
  (30, [0, 3, 1, 2, 6, 7]),
  (1110, [0, 5, 4, 6, 1, 2]),
  (1110, [0, 5, 4, 7, 1, 2]),
  (11, [0, 1, 2, 4, 6, 7]),
  (1108, [0, 5, 6, 7, 1, 2]),
  (1196, [1, 5, 4, 0, 6, 3]),
  (1196, [1, 5, 4, 0, 7, 3]),
  (13, [0, 1, 3, 4, 6, 7]),
  (1108, [1, 5, 6, 7, 0, 3]),
  (1110, [5, 0, 4, 1, 6, 7]),
  (1196, [2, 5, 4, 0, 6, 3]),
  (1196, [2, 5, 4, 0, 7, 3]),
  (13, [0, 2, 3, 4, 6, 7]),
  (1108, [2, 5, 6, 7, 0, 3]),
  (1110, [5, 0, 4, 2, 6, 7]),
  (77, [5, 4, 0, 6, 7, 3]),
  (1108, [3, 5, 4, 6, 1, 2]),
  (1108, [3, 5, 4, 7, 1, 2]),
  (3, [3, 1, 2, 4, 6, 7]),
  (1108, [3, 5, 6, 7, 1, 2]),
  (11, [5, 4, 6, 7, 1, 2]),
  (1100, [5, 1, 3, 4, 6, 7]),
  (1100, [5, 2, 3, 4, 6, 7])
]
theorem tagsOK257_6 : checkFootprintTags host257 6 tags257_6 = true := by decide +kernel
theorem tagLabelsOK257_6 : checkTagLabels models6 tags257_6 = true := by decide +kernel

theorem valueTagged257_0 : bTagged0 host257 tags257_4 tags257_5 tags257_6 = -7084584794419200000000000 := by decide +kernel
theorem valueTagged257_1 : bTagged1 host257 tags257_4 tags257_5 tags257_6 = 327835779072000000000000 := by decide +kernel
theorem valueTagged257_2 : bTagged2 host257 tags257_4 tags257_5 tags257_6 = 2208848678400000000000000 := by decide +kernel
theorem valueTagged257_3 : bTagged3 host257 tags257_4 tags257_5 tags257_6 = 0 := by decide +kernel
theorem valueTagged257_4 : bTagged4 host257 tags257_4 tags257_5 tags257_6 = 0 := by decide +kernel
theorem valueTagged257_5 : bTagged5 host257 tags257_4 tags257_5 tags257_6 = -1191674124989792198515200 := by decide +kernel
theorem valueTagged257_6 : bTagged6 host257 tags257_4 tags257_5 tags257_6 = -10406830473643682938348800 := by decide +kernel
theorem valueTagged257_7 : bTagged7 host257 tags257_4 tags257_5 tags257_6 = 3905976873088164358195200 := by decide +kernel
theorem valueTagged257_8 : bTagged8 host257 tags257_4 tags257_5 tags257_6 = -5156578233883117581292800 := by decide +kernel
theorem valueTagged257_9 : bTagged9 host257 tags257_4 tags257_5 tags257_6 = 0 := by decide +kernel
theorem valueTagged257_10 : bTagged10 host257 tags257_4 tags257_5 tags257_6 = 7585208822722198051929600 := by decide +kernel
theorem valueTagged257_11 : bTagged11 host257 tags257_4 tags257_5 tags257_6 = 0 := by decide +kernel
theorem valueTagged257_12 : bTagged12 host257 tags257_4 tags257_5 tags257_6 = 13537057549814290779840000 := by decide +kernel
theorem valueTagged257_13 : bTagged13 host257 tags257_4 tags257_5 tags257_6 = 0 := by decide +kernel
theorem valueTagged257_14 : bTagged14 host257 tags257_4 tags257_5 tags257_6 = 0 := by decide +kernel
theorem valueTagged257_15 : bTagged15 host257 tags257_4 tags257_5 tags257_6 = 4408318966510937521382400 := by decide +kernel
theorem valueTagged257_16 : bTagged16 host257 tags257_4 tags257_5 tags257_6 = -8402822643437824758912000 := by decide +kernel
theorem valueTagged257_17 : bTagged17 host257 tags257_4 tags257_5 tags257_6 = 232330886043716296043520 := by decide +kernel
theorem valueTagged257_18 : bTagged18 host257 tags257_4 tags257_5 tags257_6 = -143213434926450748323840 := by decide +kernel
theorem valueTagged257_19 : bTagged19 host257 tags257_4 tags257_5 tags257_6 = 121926281880912677244480 := by decide +kernel
end Erdos23Certificate103R1H8Core
