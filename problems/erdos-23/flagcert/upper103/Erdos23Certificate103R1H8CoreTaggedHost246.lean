import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags246_4 : List (RootTag 8) := [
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
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (12, [0, 6, 7, 1]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (3, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (12, [0, 6, 7, 2]),
  (1, [0, 4, 3, 5]),
  (3, [4, 0, 6, 3]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (1, [6, 7, 0, 3]),
  (3, [4, 0, 6, 5]),
  (1, [0, 4, 5, 7]),
  (13, [4, 6, 7, 0]),
  (1, [6, 7, 0, 5]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [1, 5, 2, 4]),
  (1, [4, 6, 1, 2]),
  (0, [1, 2, 4, 7]),
  (1, [1, 5, 2, 6]),
  (1, [1, 5, 2, 7]),
  (1, [6, 7, 1, 2]),
  (3, [1, 3, 5, 4]),
  (12, [1, 4, 6, 3]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (12, [1, 6, 7, 3]),
  (12, [1, 4, 6, 5]),
  (1, [1, 5, 4, 7]),
  (3, [6, 4, 7, 1]),
  (12, [1, 6, 7, 5]),
  (1, [2, 3, 4, 5]),
  (12, [2, 4, 6, 3]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (12, [2, 6, 7, 3]),
  (1, [4, 6, 2, 5]),
  (0, [2, 4, 5, 7]),
  (3, [6, 4, 7, 2]),
  (1, [6, 7, 2, 5]),
  (1, [4, 6, 3, 5]),
  (0, [3, 4, 5, 7]),
  (3, [6, 4, 7, 3]),
  (1, [6, 7, 3, 5]),
  (3, [6, 4, 7, 5])
]
theorem tagsOK246_4 : checkFootprintTags host246 4 tags246_4 = true := by decide +kernel
theorem tagLabelsOK246_4 : checkTagLabels models4 tags246_4 = true := by decide +kernel

def tags246_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (77, [0, 1, 5, 2, 4]),
  (77, [0, 4, 6, 1, 2]),
  (11, [0, 1, 2, 4, 7]),
  (13, [0, 1, 5, 2, 6]),
  (13, [0, 1, 5, 2, 7]),
  (76, [0, 6, 7, 1, 2]),
  (77, [1, 0, 4, 3, 5]),
  (86, [1, 4, 0, 6, 3]),
  (13, [0, 1, 3, 4, 7]),
  (11, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (76, [1, 6, 7, 0, 3]),
  (86, [1, 4, 0, 6, 5]),
  (13, [0, 1, 5, 4, 7]),
  (86, [0, 6, 4, 7, 1]),
  (76, [1, 6, 7, 0, 5]),
  (13, [0, 2, 3, 4, 5]),
  (86, [2, 4, 0, 6, 3]),
  (13, [0, 2, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (76, [2, 6, 7, 0, 3]),
  (13, [0, 4, 6, 2, 5]),
  (3, [0, 2, 4, 5, 7]),
  (86, [0, 6, 4, 7, 2]),
  (12, [0, 6, 7, 2, 5]),
  (3, [4, 0, 6, 3, 5]),
  (1, [0, 4, 3, 5, 7]),
  (13, [4, 6, 7, 0, 3]),
  (1, [6, 7, 0, 3, 5]),
  (13, [4, 6, 7, 0, 5]),
  (13, [1, 3, 2, 5, 4]),
  (76, [3, 4, 6, 1, 2]),
  (3, [3, 1, 2, 4, 7]),
  (13, [1, 3, 2, 5, 6]),
  (13, [1, 3, 2, 5, 7]),
  (76, [3, 6, 7, 1, 2]),
  (12, [1, 4, 6, 5, 2]),
  (1, [1, 5, 2, 4, 7]),
  (3, [6, 4, 7, 1, 2]),
  (12, [1, 6, 7, 5, 2]),
  (76, [1, 4, 6, 3, 5]),
  (3, [1, 3, 5, 4, 7]),
  (76, [6, 1, 3, 4, 7]),
  (76, [1, 6, 7, 3, 5]),
  (76, [6, 1, 5, 4, 7]),
  (12, [2, 4, 6, 3, 5]),
  (1, [2, 3, 4, 5, 7]),
  (76, [6, 2, 3, 4, 7]),
  (12, [2, 6, 7, 3, 5]),
  (3, [6, 4, 7, 2, 5]),
  (3, [6, 4, 7, 3, 5])
]
theorem tagsOK246_5 : checkFootprintTags host246 5 tags246_5 = true := by decide +kernel
theorem tagLabelsOK246_5 : checkTagLabels models5 tags246_5 = true := by decide +kernel

def tags246_6 : List (RootTag 8) := [
  (1197, [0, 1, 3, 2, 5, 4]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (94, [0, 3, 1, 2, 4, 7]),
  (94, [1, 2, 0, 3, 5, 6]),
  (94, [1, 2, 0, 3, 5, 7]),
  (3296, [0, 3, 6, 7, 1, 2]),
  (1187, [0, 1, 4, 6, 5, 2]),
  (77, [0, 1, 5, 2, 4, 7]),
  (1110, [0, 6, 4, 7, 1, 2]),
  (1185, [0, 1, 6, 7, 5, 2]),
  (1110, [1, 4, 0, 6, 3, 5]),
  (77, [1, 0, 4, 3, 5, 7]),
  (1196, [1, 6, 4, 0, 7, 3]),
  (1100, [1, 6, 7, 0, 3, 5]),
  (1196, [1, 6, 4, 0, 7, 5]),
  (86, [2, 4, 0, 6, 3, 5]),
  (13, [0, 2, 3, 4, 5, 7]),
  (1196, [2, 6, 4, 0, 7, 3]),
  (76, [2, 6, 7, 0, 3, 5]),
  (86, [0, 6, 4, 7, 2, 5]),
  (13, [4, 6, 7, 0, 3, 5]),
  (1185, [1, 3, 4, 6, 2, 5]),
  (13, [1, 3, 2, 5, 4, 7]),
  (1108, [3, 6, 4, 7, 1, 2]),
  (1185, [1, 3, 6, 7, 2, 5]),
  (76, [6, 1, 5, 4, 7, 2]),
  (1108, [1, 6, 4, 7, 3, 5]),
  (76, [6, 2, 3, 4, 7, 5])
]
theorem tagsOK246_6 : checkFootprintTags host246 6 tags246_6 = true := by decide +kernel
theorem tagLabelsOK246_6 : checkTagLabels models6 tags246_6 = true := by decide +kernel

theorem valueTagged246_0 : bTagged0 host246 tags246_4 tags246_5 tags246_6 = -6792301011571200000000000 := by decide +kernel
theorem valueTagged246_1 : bTagged1 host246 tags246_4 tags246_5 tags246_6 = 0 := by decide +kernel
theorem valueTagged246_2 : bTagged2 host246 tags246_4 tags246_5 tags246_6 = 487185210720000000000000 := by decide +kernel
theorem valueTagged246_3 : bTagged3 host246 tags246_4 tags246_5 tags246_6 = 0 := by decide +kernel
theorem valueTagged246_4 : bTagged4 host246 tags246_4 tags246_5 tags246_6 = 0 := by decide +kernel
theorem valueTagged246_5 : bTagged5 host246 tags246_4 tags246_5 tags246_6 = 0 := by decide +kernel
theorem valueTagged246_6 : bTagged6 host246 tags246_4 tags246_5 tags246_6 = -17974757231171458336224000 := by decide +kernel
theorem valueTagged246_7 : bTagged7 host246 tags246_4 tags246_5 tags246_6 = -3845995316385047031340800 := by decide +kernel
theorem valueTagged246_8 : bTagged8 host246 tags246_4 tags246_5 tags246_6 = 1198511218159337718936000 := by decide +kernel
theorem valueTagged246_9 : bTagged9 host246 tags246_4 tags246_5 tags246_6 = -9752213336540999254689600 := by decide +kernel
theorem valueTagged246_10 : bTagged10 host246 tags246_4 tags246_5 tags246_6 = -3609779124004075470758400 := by decide +kernel
theorem valueTagged246_11 : bTagged11 host246 tags246_4 tags246_5 tags246_6 = 5050559095108360515532800 := by decide +kernel
theorem valueTagged246_12 : bTagged12 host246 tags246_4 tags246_5 tags246_6 = 2474260347319360398316800 := by decide +kernel
theorem valueTagged246_13 : bTagged13 host246 tags246_4 tags246_5 tags246_6 = 0 := by decide +kernel
theorem valueTagged246_14 : bTagged14 host246 tags246_4 tags246_5 tags246_6 = 0 := by decide +kernel
theorem valueTagged246_15 : bTagged15 host246 tags246_4 tags246_5 tags246_6 = -2382663925774923106982400 := by decide +kernel
theorem valueTagged246_16 : bTagged16 host246 tags246_4 tags246_5 tags246_6 = 982897827453584490931200 := by decide +kernel
theorem valueTagged246_17 : bTagged17 host246 tags246_4 tags246_5 tags246_6 = -166425712332540202668480 := by decide +kernel
theorem valueTagged246_18 : bTagged18 host246 tags246_4 tags246_5 tags246_6 = -94838781565957458254880 := by decide +kernel
theorem valueTagged246_19 : bTagged19 host246 tags246_4 tags246_5 tags246_6 = -922565902277394702234240 := by decide +kernel
end Erdos23Certificate103R1H8Core
