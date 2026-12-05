import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags294_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (11, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (13, [0, 1, 3, 7]),
  (3, [1, 0, 4, 5]),
  (3, [1, 0, 4, 6]),
  (13, [0, 1, 4, 7]),
  (12, [0, 5, 6, 1]),
  (3, [0, 1, 7, 5]),
  (3, [0, 1, 7, 6]),
  (11, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (13, [0, 2, 3, 7]),
  (3, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (13, [0, 2, 4, 7]),
  (12, [0, 5, 6, 2]),
  (3, [0, 2, 7, 5]),
  (3, [0, 2, 7, 6]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (1, [0, 7, 3, 4]),
  (1, [5, 6, 0, 3]),
  (1, [0, 7, 3, 5]),
  (1, [0, 7, 3, 6]),
  (1, [5, 6, 0, 4]),
  (1, [0, 7, 4, 5]),
  (1, [0, 7, 4, 6]),
  (12, [0, 5, 6, 7]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [4, 1, 2, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (1, [5, 6, 1, 2]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (12, [1, 5, 6, 3]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (12, [1, 5, 6, 4]),
  (1, [1, 4, 5, 7]),
  (1, [1, 4, 6, 7]),
  (1, [5, 6, 1, 7]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (12, [2, 5, 6, 3]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (12, [2, 5, 6, 4]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [5, 6, 2, 7]),
  (1, [5, 6, 3, 4]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (1, [5, 6, 3, 7]),
  (1, [5, 6, 4, 7])
]
theorem tagsOK294_4 : checkFootprintTags host294 4 tags294_4 = true := by decide +kernel
theorem tagLabelsOK294_4 : checkTagLabels models4 tags294_4 = true := by decide +kernel

def tags294_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (94, [0, 3, 1, 2, 7]),
  (30, [0, 4, 1, 2, 5]),
  (30, [0, 4, 1, 2, 6]),
  (94, [0, 4, 1, 2, 7]),
  (76, [0, 5, 6, 1, 2]),
  (11, [0, 1, 2, 7, 5]),
  (11, [0, 1, 2, 7, 6]),
  (11, [1, 0, 3, 4, 5]),
  (11, [1, 0, 3, 4, 6]),
  (77, [1, 0, 7, 3, 4]),
  (76, [1, 5, 6, 0, 3]),
  (13, [0, 1, 3, 7, 5]),
  (13, [0, 1, 3, 7, 6]),
  (76, [1, 5, 6, 0, 4]),
  (13, [0, 1, 4, 7, 5]),
  (13, [0, 1, 4, 7, 6]),
  (76, [0, 5, 6, 1, 7]),
  (11, [2, 0, 3, 4, 5]),
  (11, [2, 0, 3, 4, 6]),
  (77, [2, 0, 7, 3, 4]),
  (76, [2, 5, 6, 0, 3]),
  (13, [0, 2, 3, 7, 5]),
  (13, [0, 2, 3, 7, 6]),
  (76, [2, 5, 6, 0, 4]),
  (13, [0, 2, 4, 7, 5]),
  (13, [0, 2, 4, 7, 6]),
  (76, [0, 5, 6, 2, 7]),
  (1, [5, 6, 0, 3, 4]),
  (1, [0, 7, 3, 4, 5]),
  (1, [0, 7, 3, 4, 6]),
  (12, [0, 5, 6, 7, 3]),
  (12, [0, 5, 6, 7, 4]),
  (30, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (76, [3, 5, 6, 1, 2]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (76, [4, 5, 6, 1, 2]),
  (3, [4, 1, 2, 5, 7]),
  (3, [4, 1, 2, 6, 7]),
  (1, [5, 6, 1, 2, 7]),
  (76, [1, 5, 6, 3, 4]),
  (3, [1, 3, 4, 5, 7]),
  (3, [1, 3, 4, 6, 7]),
  (12, [1, 5, 6, 3, 7]),
  (12, [1, 5, 6, 4, 7]),
  (76, [2, 5, 6, 3, 4]),
  (3, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (12, [2, 5, 6, 3, 7]),
  (12, [2, 5, 6, 4, 7]),
  (1, [5, 6, 3, 4, 7])
]
theorem tagsOK294_5 : checkFootprintTags host294 5 tags294_5 = true := by decide +kernel
theorem tagLabelsOK294_5 : checkTagLabels models5 tags294_5 = true := by decide +kernel

def tags294_6 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4, 5]),
  (222, [1, 2, 0, 3, 4, 6]),
  (3302, [1, 2, 0, 7, 3, 4]),
  (3296, [0, 3, 5, 6, 1, 2]),
  (94, [0, 3, 1, 2, 7, 5]),
  (94, [0, 3, 1, 2, 7, 6]),
  (3296, [0, 4, 5, 6, 1, 2]),
  (94, [0, 4, 1, 2, 7, 5]),
  (94, [0, 4, 1, 2, 7, 6]),
  (1100, [0, 5, 6, 1, 2, 7]),
  (1100, [1, 5, 6, 0, 3, 4]),
  (77, [1, 0, 7, 3, 4, 5]),
  (77, [1, 0, 7, 3, 4, 6]),
  (1185, [0, 1, 5, 6, 3, 7]),
  (1185, [0, 1, 5, 6, 4, 7]),
  (1100, [2, 5, 6, 0, 3, 4]),
  (77, [2, 0, 7, 3, 4, 5]),
  (77, [2, 0, 7, 3, 4, 6]),
  (1185, [0, 2, 5, 6, 3, 7]),
  (1185, [0, 2, 5, 6, 4, 7]),
  (12, [0, 5, 6, 7, 3, 4]),
  (3296, [1, 2, 5, 6, 3, 4]),
  (30, [1, 2, 3, 4, 5, 7]),
  (30, [1, 2, 3, 4, 6, 7]),
  (76, [3, 5, 6, 1, 2, 7]),
  (76, [4, 5, 6, 1, 2, 7]),
  (76, [1, 5, 6, 3, 4, 7]),
  (76, [2, 5, 6, 3, 4, 7])
]
theorem tagsOK294_6 : checkFootprintTags host294 6 tags294_6 = true := by decide +kernel
theorem tagLabelsOK294_6 : checkTagLabels models6 tags294_6 = true := by decide +kernel

theorem valueTagged294_0 : bTagged0 host294 tags294_4 tags294_5 tags294_6 = -1365921603072000000000000 := by decide +kernel
theorem valueTagged294_1 : bTagged1 host294 tags294_4 tags294_5 tags294_6 = 0 := by decide +kernel
theorem valueTagged294_2 : bTagged2 host294 tags294_4 tags294_5 tags294_6 = 414665763264000000000000 := by decide +kernel
theorem valueTagged294_3 : bTagged3 host294 tags294_4 tags294_5 tags294_6 = 699515176986176705364480 := by decide +kernel
theorem valueTagged294_4 : bTagged4 host294 tags294_4 tags294_5 tags294_6 = 0 := by decide +kernel
theorem valueTagged294_5 : bTagged5 host294 tags294_4 tags294_5 tags294_6 = 0 := by decide +kernel
theorem valueTagged294_6 : bTagged6 host294 tags294_4 tags294_5 tags294_6 = -37323842130223280684928000 := by decide +kernel
theorem valueTagged294_7 : bTagged7 host294 tags294_4 tags294_5 tags294_6 = -12837134987791395248908800 := by decide +kernel
theorem valueTagged294_8 : bTagged8 host294 tags294_4 tags294_5 tags294_6 = 0 := by decide +kernel
theorem valueTagged294_9 : bTagged9 host294 tags294_4 tags294_5 tags294_6 = 198579997819777590374400 := by decide +kernel
theorem valueTagged294_10 : bTagged10 host294 tags294_4 tags294_5 tags294_6 = -3003062399687455358803200 := by decide +kernel
theorem valueTagged294_11 : bTagged11 host294 tags294_4 tags294_5 tags294_6 = 0 := by decide +kernel
theorem valueTagged294_12 : bTagged12 host294 tags294_4 tags294_5 tags294_6 = 7441225823489796173491200 := by decide +kernel
theorem valueTagged294_13 : bTagged13 host294 tags294_4 tags294_5 tags294_6 = 0 := by decide +kernel
theorem valueTagged294_14 : bTagged14 host294 tags294_4 tags294_5 tags294_6 = 0 := by decide +kernel
theorem valueTagged294_15 : bTagged15 host294 tags294_4 tags294_5 tags294_6 = 9923896033542950433580800 := by decide +kernel
theorem valueTagged294_16 : bTagged16 host294 tags294_4 tags294_5 tags294_6 = 0 := by decide +kernel
theorem valueTagged294_17 : bTagged17 host294 tags294_4 tags294_5 tags294_6 = 634897060988254922511360 := by decide +kernel
theorem valueTagged294_18 : bTagged18 host294 tags294_4 tags294_5 tags294_6 = -419320493182172653440000 := by decide +kernel
theorem valueTagged294_19 : bTagged19 host294 tags294_4 tags294_5 tags294_6 = 34335137841868216790400 := by decide +kernel
end Erdos23Certificate103R1H8Core
