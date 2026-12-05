import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags244_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 1, 5, 4]),
  (13, [0, 4, 6, 1]),
  (13, [0, 4, 7, 1]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (13, [0, 4, 7, 2]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [0, 4, 3, 5]),
  (3, [4, 0, 6, 3]),
  (3, [4, 0, 7, 3]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 6, 5]),
  (3, [4, 0, 7, 5]),
  (11, [4, 0, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [1, 5, 2, 4]),
  (1, [4, 6, 1, 2]),
  (1, [4, 7, 1, 2]),
  (1, [1, 5, 2, 6]),
  (1, [1, 5, 2, 7]),
  (0, [1, 2, 6, 7]),
  (3, [1, 3, 5, 4]),
  (12, [1, 4, 6, 3]),
  (12, [1, 4, 7, 3]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (12, [1, 4, 6, 5]),
  (12, [1, 4, 7, 5]),
  (3, [4, 6, 7, 1]),
  (1, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (12, [2, 4, 6, 3]),
  (12, [2, 4, 7, 3]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [4, 6, 2, 5]),
  (1, [4, 7, 2, 5]),
  (3, [4, 6, 7, 2]),
  (0, [2, 5, 6, 7]),
  (1, [4, 6, 3, 5]),
  (1, [4, 7, 3, 5]),
  (3, [4, 6, 7, 3]),
  (0, [3, 5, 6, 7]),
  (3, [4, 6, 7, 5])
]
theorem tagsOK244_4 : checkFootprintTags host244 4 tags244_4 = true := by decide +kernel
theorem tagLabelsOK244_4 : checkTagLabels models4 tags244_4 = true := by decide +kernel

def tags244_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (77, [0, 1, 5, 2, 4]),
  (77, [0, 4, 6, 1, 2]),
  (77, [0, 4, 7, 1, 2]),
  (13, [0, 1, 5, 2, 6]),
  (13, [0, 1, 5, 2, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [1, 0, 4, 3, 5]),
  (86, [1, 4, 0, 6, 3]),
  (86, [1, 4, 0, 7, 3]),
  (11, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (86, [1, 4, 0, 6, 5]),
  (86, [1, 4, 0, 7, 5]),
  (77, [4, 0, 1, 6, 7]),
  (3, [1, 0, 5, 6, 7]),
  (13, [0, 2, 3, 4, 5]),
  (86, [2, 4, 0, 6, 3]),
  (86, [2, 4, 0, 7, 3]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (13, [0, 4, 6, 2, 5]),
  (13, [0, 4, 7, 2, 5]),
  (77, [4, 0, 2, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (3, [4, 0, 6, 3, 5]),
  (3, [4, 0, 7, 3, 5]),
  (11, [4, 0, 6, 7, 3]),
  (0, [0, 3, 5, 6, 7]),
  (11, [4, 0, 6, 7, 5]),
  (13, [1, 3, 2, 5, 4]),
  (76, [3, 4, 6, 1, 2]),
  (76, [3, 4, 7, 1, 2]),
  (13, [1, 3, 2, 5, 6]),
  (13, [1, 3, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (12, [1, 4, 6, 5, 2]),
  (12, [1, 4, 7, 5, 2]),
  (3, [4, 6, 7, 1, 2]),
  (1, [1, 5, 2, 6, 7]),
  (76, [1, 4, 6, 3, 5]),
  (76, [1, 4, 7, 3, 5]),
  (76, [4, 1, 3, 6, 7]),
  (3, [1, 3, 5, 6, 7]),
  (76, [4, 1, 5, 6, 7]),
  (12, [2, 4, 6, 3, 5]),
  (12, [2, 4, 7, 3, 5]),
  (76, [4, 2, 3, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (3, [4, 6, 7, 2, 5]),
  (3, [4, 6, 7, 3, 5])
]
theorem tagsOK244_5 : checkFootprintTags host244 5 tags244_5 = true := by decide +kernel
theorem tagLabelsOK244_5 : checkTagLabels models5 tags244_5 = true := by decide +kernel

def tags244_6 : List (RootTag 8) := [
  (1197, [0, 1, 3, 2, 5, 4]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (3298, [0, 3, 4, 7, 1, 2]),
  (94, [1, 2, 0, 3, 5, 6]),
  (94, [1, 2, 0, 3, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (1187, [0, 1, 4, 6, 5, 2]),
  (1187, [0, 1, 4, 7, 5, 2]),
  (1109, [0, 4, 6, 7, 1, 2]),
  (13, [0, 1, 5, 2, 6, 7]),
  (1110, [1, 4, 0, 6, 3, 5]),
  (1110, [1, 4, 0, 7, 3, 5]),
  (1110, [4, 1, 0, 3, 6, 7]),
  (11, [1, 0, 3, 5, 6, 7]),
  (1110, [4, 1, 0, 5, 6, 7]),
  (86, [2, 4, 0, 6, 3, 5]),
  (86, [2, 4, 0, 7, 3, 5]),
  (1110, [4, 2, 0, 3, 6, 7]),
  (3, [2, 0, 3, 5, 6, 7]),
  (77, [4, 0, 2, 6, 7, 5]),
  (11, [4, 0, 6, 7, 3, 5]),
  (1185, [1, 3, 4, 6, 2, 5]),
  (1185, [1, 3, 4, 7, 2, 5]),
  (1108, [3, 4, 6, 7, 1, 2]),
  (13, [1, 3, 2, 5, 6, 7]),
  (76, [4, 1, 5, 6, 7, 2]),
  (1108, [1, 4, 6, 7, 3, 5]),
  (76, [4, 2, 3, 6, 7, 5])
]
theorem tagsOK244_6 : checkFootprintTags host244 6 tags244_6 = true := by decide +kernel
theorem tagLabelsOK244_6 : checkTagLabels models6 tags244_6 = true := by decide +kernel

theorem valueTagged244_0 : bTagged0 host244 tags244_4 tags244_5 tags244_6 = -5714239394534400000000000 := by decide +kernel
theorem valueTagged244_1 : bTagged1 host244 tags244_4 tags244_5 tags244_6 = 327835779072000000000000 := by decide +kernel
theorem valueTagged244_2 : bTagged2 host244 tags244_4 tags244_5 tags244_6 = 46858585536000000000000 := by decide +kernel
theorem valueTagged244_3 : bTagged3 host244 tags244_4 tags244_5 tags244_6 = 0 := by decide +kernel
theorem valueTagged244_4 : bTagged4 host244 tags244_4 tags244_5 tags244_6 = 0 := by decide +kernel
theorem valueTagged244_5 : bTagged5 host244 tags244_4 tags244_5 tags244_6 = -311862140795989255545600 := by decide +kernel
theorem valueTagged244_6 : bTagged6 host244 tags244_4 tags244_5 tags244_6 = 16091131285398068393241600 := by decide +kernel
theorem valueTagged244_7 : bTagged7 host244 tags244_4 tags244_5 tags244_6 = 582826176085738318617600 := by decide +kernel
theorem valueTagged244_8 : bTagged8 host244 tags244_4 tags244_5 tags244_6 = -8072160645919230469987200 := by decide +kernel
theorem valueTagged244_9 : bTagged9 host244 tags244_4 tags244_5 tags244_6 = -6301405252752326834313600 := by decide +kernel
theorem valueTagged244_10 : bTagged10 host244 tags244_4 tags244_5 tags244_6 = 0 := by decide +kernel
theorem valueTagged244_11 : bTagged11 host244 tags244_4 tags244_5 tags244_6 = -777462876630213403622400 := by decide +kernel
theorem valueTagged244_12 : bTagged12 host244 tags244_4 tags244_5 tags244_6 = 1456395366145296992025600 := by decide +kernel
theorem valueTagged244_13 : bTagged13 host244 tags244_4 tags244_5 tags244_6 = 0 := by decide +kernel
theorem valueTagged244_14 : bTagged14 host244 tags244_4 tags244_5 tags244_6 = 0 := by decide +kernel
theorem valueTagged244_15 : bTagged15 host244 tags244_4 tags244_5 tags244_6 = -1718096698934432139571200 := by decide +kernel
theorem valueTagged244_16 : bTagged16 host244 tags244_4 tags244_5 tags244_6 = 873344720688688431878400 := by decide +kernel
theorem valueTagged244_17 : bTagged17 host244 tags244_4 tags244_5 tags244_6 = 461658042711083505805440 := by decide +kernel
theorem valueTagged244_18 : bTagged18 host244 tags244_4 tags244_5 tags244_6 = 1558959646547584544314560 := by decide +kernel
theorem valueTagged244_19 : bTagged19 host244 tags244_4 tags244_5 tags244_6 = 1437944856017148266644800 := by decide +kernel
end Erdos23Certificate103R1H8Core
