import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags152_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (13, [1, 3, 7, 0]),
  (30, [0, 5, 1, 4]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (12, [0, 6, 7, 1]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (13, [2, 3, 7, 0]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (1, [0, 2, 5, 7]),
  (13, [2, 6, 7, 0]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (12, [0, 3, 7, 4]),
  (0, [0, 3, 5, 6]),
  (1, [3, 7, 0, 5]),
  (3, [7, 3, 6, 0]),
  (3, [4, 0, 5, 6]),
  (3, [4, 0, 5, 7]),
  (12, [0, 6, 7, 4]),
  (1, [6, 7, 0, 5]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (11, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (1, [2, 6, 1, 4]),
  (0, [1, 2, 4, 7]),
  (12, [1, 2, 6, 5]),
  (1, [1, 5, 2, 7]),
  (3, [6, 2, 7, 1]),
  (13, [1, 5, 4, 3]),
  (1, [1, 3, 4, 6]),
  (3, [3, 1, 7, 4]),
  (3, [1, 3, 5, 6]),
  (13, [1, 3, 7, 5]),
  (13, [3, 7, 6, 1]),
  (3, [5, 1, 4, 6]),
  (3, [5, 1, 4, 7]),
  (1, [6, 7, 1, 4]),
  (12, [1, 6, 7, 5]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (3, [3, 2, 7, 4]),
  (3, [2, 3, 6, 5]),
  (3, [3, 2, 7, 5]),
  (30, [2, 7, 3, 6]),
  (12, [2, 4, 5, 6]),
  (1, [4, 5, 2, 7]),
  (3, [6, 2, 7, 4]),
  (3, [6, 2, 7, 5]),
  (1, [4, 5, 3, 6]),
  (12, [3, 4, 5, 7]),
  (3, [7, 3, 6, 4]),
  (3, [7, 3, 6, 5]),
  (12, [4, 6, 7, 5])
]
theorem tagsOK152_4 : checkFootprintTags host152 4 tags152_4 = true := by decide +kernel
theorem tagLabelsOK152_4 : checkTagLabels models4 tags152_4 = true := by decide +kernel

def tags152_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (94, [3, 0, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (77, [0, 2, 6, 1, 4]),
  (11, [0, 1, 2, 4, 7]),
  (86, [1, 2, 0, 6, 5]),
  (13, [0, 1, 5, 2, 7]),
  (86, [0, 6, 2, 7, 1]),
  (94, [1, 4, 0, 5, 3]),
  (13, [0, 1, 3, 4, 6]),
  (86, [0, 3, 1, 7, 4]),
  (11, [1, 0, 3, 5, 6]),
  (77, [1, 3, 7, 0, 5]),
  (86, [1, 7, 3, 6, 0]),
  (30, [0, 5, 1, 4, 6]),
  (30, [0, 5, 1, 4, 7]),
  (76, [0, 6, 7, 1, 4]),
  (76, [1, 6, 7, 0, 5]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (86, [0, 3, 2, 7, 4]),
  (11, [2, 0, 3, 6, 5]),
  (13, [2, 3, 7, 0, 5]),
  (94, [2, 7, 3, 6, 0]),
  (86, [2, 4, 0, 5, 6]),
  (13, [0, 4, 5, 2, 7]),
  (86, [0, 6, 2, 7, 4]),
  (13, [2, 6, 7, 0, 5]),
  (3, [4, 0, 5, 3, 6]),
  (76, [4, 3, 7, 0, 5]),
  (76, [7, 0, 4, 3, 6]),
  (3, [7, 3, 6, 0, 5]),
  (76, [4, 6, 7, 0, 5]),
  (86, [3, 5, 1, 4, 2]),
  (13, [2, 3, 1, 6, 4]),
  (11, [3, 1, 2, 7, 4]),
  (86, [1, 2, 3, 6, 5]),
  (77, [3, 1, 5, 2, 7]),
  (94, [3, 6, 2, 7, 1]),
  (76, [5, 2, 6, 1, 4]),
  (3, [5, 1, 4, 2, 7]),
  (3, [6, 2, 7, 1, 4]),
  (76, [6, 1, 5, 2, 7]),
  (13, [1, 5, 4, 3, 6]),
  (86, [3, 5, 1, 4, 7]),
  (13, [3, 7, 6, 1, 4]),
  (86, [1, 7, 3, 6, 5]),
  (76, [5, 6, 7, 1, 4]),
  (76, [2, 4, 5, 3, 6]),
  (76, [3, 4, 5, 2, 7]),
  (30, [2, 7, 3, 6, 4]),
  (30, [2, 7, 3, 6, 5]),
  (76, [6, 4, 5, 2, 7]),
  (76, [7, 4, 5, 3, 6])
]
theorem tagsOK152_5 : checkFootprintTags host152 5 tags152_5 = true := by decide +kernel
theorem tagLabelsOK152_5 : checkTagLabels models5 tags152_5 = true := by decide +kernel

def tags152_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (1197, [0, 2, 3, 1, 6, 4]),
  (1182, [0, 3, 1, 2, 7, 4]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (1197, [1, 3, 2, 0, 7, 5]),
  (3448, [2, 1, 7, 3, 6, 0]),
  (3298, [0, 5, 2, 6, 1, 4]),
  (94, [0, 5, 1, 4, 2, 7]),
  (1110, [0, 6, 2, 7, 1, 4]),
  (1196, [1, 6, 2, 0, 7, 5]),
  (94, [1, 4, 0, 5, 3, 6]),
  (3298, [1, 4, 3, 7, 0, 5]),
  (1196, [0, 7, 3, 1, 6, 4]),
  (1110, [1, 7, 3, 6, 0, 5]),
  (3296, [0, 5, 6, 7, 1, 4]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (1196, [3, 4, 0, 2, 5, 7]),
  (3298, [2, 7, 0, 4, 3, 6]),
  (94, [2, 7, 3, 6, 0, 5]),
  (1196, [4, 6, 2, 0, 7, 5]),
  (1108, [4, 7, 3, 6, 0, 5]),
  (1196, [2, 5, 1, 3, 4, 6]),
  (1110, [3, 5, 1, 4, 2, 7]),
  (94, [3, 6, 2, 7, 1, 4]),
  (3298, [3, 6, 1, 5, 2, 7]),
  (1108, [5, 6, 2, 7, 1, 4]),
  (1196, [5, 7, 3, 1, 6, 4]),
  (3296, [2, 7, 4, 5, 3, 6])
]
theorem tagsOK152_6 : checkFootprintTags host152 6 tags152_6 = true := by decide +kernel
theorem tagLabelsOK152_6 : checkTagLabels models6 tags152_6 = true := by decide +kernel

theorem valueTagged152_0 : bTagged0 host152 tags152_4 tags152_5 tags152_6 = -1684704957696000000000000 := by decide +kernel
theorem valueTagged152_1 : bTagged1 host152 tags152_4 tags152_5 tags152_6 = 0 := by decide +kernel
theorem valueTagged152_2 : bTagged2 host152 tags152_4 tags152_5 tags152_6 = -1299322752000000000000000 := by decide +kernel
theorem valueTagged152_3 : bTagged3 host152 tags152_4 tags152_5 tags152_6 = 0 := by decide +kernel
theorem valueTagged152_4 : bTagged4 host152 tags152_4 tags152_5 tags152_6 = 0 := by decide +kernel
theorem valueTagged152_5 : bTagged5 host152 tags152_4 tags152_5 tags152_6 = 0 := by decide +kernel
theorem valueTagged152_6 : bTagged6 host152 tags152_4 tags152_5 tags152_6 = 0 := by decide +kernel
theorem valueTagged152_7 : bTagged7 host152 tags152_4 tags152_5 tags152_6 = -1923945724998448197811200 := by decide +kernel
theorem valueTagged152_8 : bTagged8 host152 tags152_4 tags152_5 tags152_6 = -8686220499755385586617600 := by decide +kernel
theorem valueTagged152_9 : bTagged9 host152 tags152_4 tags152_5 tags152_6 = -896427114099862631731200 := by decide +kernel
theorem valueTagged152_10 : bTagged10 host152 tags152_4 tags152_5 tags152_6 = 2108510907154746011251200 := by decide +kernel
theorem valueTagged152_11 : bTagged11 host152 tags152_4 tags152_5 tags152_6 = -6678974524547031977318400 := by decide +kernel
theorem valueTagged152_12 : bTagged12 host152 tags152_4 tags152_5 tags152_6 = 17876562703405043291136000 := by decide +kernel
theorem valueTagged152_13 : bTagged13 host152 tags152_4 tags152_5 tags152_6 = 0 := by decide +kernel
theorem valueTagged152_14 : bTagged14 host152 tags152_4 tags152_5 tags152_6 = 7206571021537665079603200 := by decide +kernel
theorem valueTagged152_15 : bTagged15 host152 tags152_4 tags152_5 tags152_6 = 0 := by decide +kernel
theorem valueTagged152_16 : bTagged16 host152 tags152_4 tags152_5 tags152_6 = -5810873508143924147596800 := by decide +kernel
theorem valueTagged152_17 : bTagged17 host152 tags152_4 tags152_5 tags152_6 = -86135818189812603644160 := by decide +kernel
theorem valueTagged152_18 : bTagged18 host152 tags152_4 tags152_5 tags152_6 = -717020177524857551126400 := by decide +kernel
theorem valueTagged152_19 : bTagged19 host152 tags152_4 tags152_5 tags152_6 = 533647236207798785913600 := by decide +kernel
end Erdos23Certificate103R1H8Core
