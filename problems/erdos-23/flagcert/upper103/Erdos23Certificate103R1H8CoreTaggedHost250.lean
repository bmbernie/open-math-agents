import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags250_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [1, 3, 5, 0]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 4, 5]),
  (13, [0, 4, 6, 1]),
  (3, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (12, [0, 5, 7, 1]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [2, 3, 5, 0]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (3, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (12, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (12, [0, 3, 5, 4]),
  (3, [4, 0, 6, 3]),
  (1, [0, 4, 3, 7]),
  (1, [3, 5, 0, 6]),
  (3, [5, 3, 7, 0]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 6, 5]),
  (12, [0, 5, 7, 4]),
  (3, [4, 0, 6, 7]),
  (1, [5, 7, 0, 6]),
  (3, [3, 1, 2, 4]),
  (11, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (1, [4, 6, 1, 2]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (1, [5, 7, 1, 2]),
  (0, [1, 2, 6, 7]),
  (3, [3, 1, 5, 4]),
  (12, [1, 4, 6, 3]),
  (1, [1, 3, 4, 7]),
  (3, [3, 1, 5, 6]),
  (13, [3, 5, 7, 1]),
  (1, [1, 3, 6, 7]),
  (1, [4, 6, 1, 5]),
  (1, [5, 7, 1, 4]),
  (1, [4, 6, 1, 7]),
  (1, [5, 7, 1, 6]),
  (3, [3, 2, 5, 4]),
  (12, [2, 4, 6, 3]),
  (1, [2, 3, 4, 7]),
  (3, [3, 2, 5, 6]),
  (13, [3, 5, 7, 2]),
  (1, [2, 3, 6, 7]),
  (1, [4, 6, 2, 5]),
  (1, [5, 7, 2, 4]),
  (1, [4, 6, 2, 7]),
  (1, [5, 7, 2, 6]),
  (12, [3, 4, 6, 5]),
  (3, [5, 3, 7, 4]),
  (1, [4, 6, 3, 7]),
  (3, [5, 3, 7, 6]),
  (12, [4, 5, 7, 6])
]
theorem tagsOK250_4 : checkFootprintTags host250 4 tags250_4 = true := by decide +kernel
theorem tagLabelsOK250_4 : checkTagLabels models4 tags250_4 = true := by decide +kernel

def tags250_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [3, 0, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (11, [0, 1, 2, 4, 5]),
  (77, [0, 4, 6, 1, 2]),
  (11, [0, 1, 2, 4, 7]),
  (3, [0, 1, 2, 5, 6]),
  (76, [0, 5, 7, 1, 2]),
  (3, [0, 1, 2, 6, 7]),
  (86, [0, 3, 1, 5, 4]),
  (86, [1, 4, 0, 6, 3]),
  (13, [0, 1, 3, 4, 7]),
  (13, [1, 3, 5, 0, 6]),
  (86, [1, 5, 3, 7, 0]),
  (3, [1, 0, 3, 6, 7]),
  (13, [0, 4, 6, 1, 5]),
  (76, [0, 5, 7, 1, 4]),
  (13, [0, 4, 6, 1, 7]),
  (12, [0, 5, 7, 1, 6]),
  (86, [0, 3, 2, 5, 4]),
  (86, [2, 4, 0, 6, 3]),
  (13, [0, 2, 3, 4, 7]),
  (13, [2, 3, 5, 0, 6]),
  (86, [2, 5, 3, 7, 0]),
  (3, [2, 0, 3, 6, 7]),
  (13, [0, 4, 6, 2, 5]),
  (76, [0, 5, 7, 2, 4]),
  (13, [0, 4, 6, 2, 7]),
  (12, [0, 5, 7, 2, 6]),
  (76, [4, 3, 5, 0, 6]),
  (76, [5, 0, 4, 3, 7]),
  (3, [4, 0, 6, 3, 7]),
  (3, [5, 3, 7, 0, 6]),
  (76, [4, 5, 7, 0, 6]),
  (11, [3, 1, 2, 5, 4]),
  (76, [3, 4, 6, 1, 2]),
  (3, [3, 1, 2, 4, 7]),
  (11, [3, 1, 2, 5, 6]),
  (77, [3, 5, 7, 1, 2]),
  (3, [3, 1, 2, 6, 7]),
  (1, [4, 6, 1, 2, 5]),
  (1, [5, 7, 1, 2, 4]),
  (1, [4, 6, 1, 2, 7]),
  (1, [5, 7, 1, 2, 6]),
  (76, [3, 4, 6, 1, 5]),
  (13, [3, 5, 7, 1, 4]),
  (12, [1, 4, 6, 3, 7]),
  (13, [3, 5, 7, 1, 6]),
  (12, [4, 5, 7, 6, 1]),
  (76, [3, 4, 6, 2, 5]),
  (13, [3, 5, 7, 2, 4]),
  (12, [2, 4, 6, 3, 7]),
  (13, [3, 5, 7, 2, 6]),
  (12, [4, 5, 7, 6, 2]),
  (76, [5, 4, 6, 3, 7])
]
theorem tagsOK250_5 : checkFootprintTags host250 5 tags250_5 = true := by decide +kernel
theorem tagLabelsOK250_5 : checkTagLabels models5 tags250_5 = true := by decide +kernel

def tags250_6 : List (RootTag 8) := [
  (1182, [0, 3, 1, 2, 5, 4]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (94, [0, 3, 1, 2, 4, 7]),
  (94, [3, 0, 1, 2, 5, 6]),
  (3298, [3, 0, 5, 7, 1, 2]),
  (30, [0, 3, 1, 2, 6, 7]),
  (77, [0, 4, 6, 1, 2, 5]),
  (1100, [0, 5, 7, 1, 2, 4]),
  (77, [0, 4, 6, 1, 2, 7]),
  (76, [0, 5, 7, 1, 2, 6]),
  (1196, [3, 4, 0, 1, 6, 5]),
  (1196, [0, 5, 3, 1, 7, 4]),
  (86, [1, 4, 0, 6, 3, 7]),
  (86, [1, 5, 3, 7, 0, 6]),
  (1185, [0, 4, 5, 7, 6, 1]),
  (1196, [3, 4, 0, 2, 6, 5]),
  (1196, [0, 5, 3, 2, 7, 4]),
  (86, [2, 4, 0, 6, 3, 7]),
  (86, [2, 5, 3, 7, 0, 6]),
  (1185, [0, 4, 5, 7, 6, 2]),
  (1108, [4, 5, 3, 7, 0, 6]),
  (1100, [3, 4, 6, 1, 2, 5]),
  (77, [3, 5, 7, 1, 2, 4]),
  (76, [3, 4, 6, 1, 2, 7]),
  (77, [3, 5, 7, 1, 2, 6]),
  (12, [4, 5, 7, 6, 1, 2]),
  (1185, [3, 5, 4, 6, 7, 1]),
  (1185, [3, 5, 4, 6, 7, 2])
]
theorem tagsOK250_6 : checkFootprintTags host250 6 tags250_6 = true := by decide +kernel
theorem tagLabelsOK250_6 : checkTagLabels models6 tags250_6 = true := by decide +kernel

theorem valueTagged250_0 : bTagged0 host250 tags250_4 tags250_5 tags250_6 = -5757188991206400000000000 := by decide +kernel
theorem valueTagged250_1 : bTagged1 host250 tags250_4 tags250_5 tags250_6 = 0 := by decide +kernel
theorem valueTagged250_2 : bTagged2 host250 tags250_4 tags250_5 tags250_6 = 683888819904000000000000 := by decide +kernel
theorem valueTagged250_3 : bTagged3 host250 tags250_4 tags250_5 tags250_6 = 0 := by decide +kernel
theorem valueTagged250_4 : bTagged4 host250 tags250_4 tags250_5 tags250_6 = 0 := by decide +kernel
theorem valueTagged250_5 : bTagged5 host250 tags250_4 tags250_5 tags250_6 = 0 := by decide +kernel
theorem valueTagged250_6 : bTagged6 host250 tags250_4 tags250_5 tags250_6 = -25041377771492229188928000 := by decide +kernel
theorem valueTagged250_7 : bTagged7 host250 tags250_4 tags250_5 tags250_6 = -5938146613789567745932800 := by decide +kernel
theorem valueTagged250_8 : bTagged8 host250 tags250_4 tags250_5 tags250_6 = 23297920154471112171609600 := by decide +kernel
theorem valueTagged250_9 : bTagged9 host250 tags250_4 tags250_5 tags250_6 = 16630838578760444589081600 := by decide +kernel
theorem valueTagged250_10 : bTagged10 host250 tags250_4 tags250_5 tags250_6 = -5001475805365917303014400 := by decide +kernel
theorem valueTagged250_11 : bTagged11 host250 tags250_4 tags250_5 tags250_6 = 0 := by decide +kernel
theorem valueTagged250_12 : bTagged12 host250 tags250_4 tags250_5 tags250_6 = 3192909361259048407065600 := by decide +kernel
theorem valueTagged250_13 : bTagged13 host250 tags250_4 tags250_5 tags250_6 = 0 := by decide +kernel
theorem valueTagged250_14 : bTagged14 host250 tags250_4 tags250_5 tags250_6 = 0 := by decide +kernel
theorem valueTagged250_15 : bTagged15 host250 tags250_4 tags250_5 tags250_6 = -3220844538664149623136000 := by decide +kernel
theorem valueTagged250_16 : bTagged16 host250 tags250_4 tags250_5 tags250_6 = 0 := by decide +kernel
theorem valueTagged250_17 : bTagged17 host250 tags250_4 tags250_5 tags250_6 = 58755942060832744387200 := by decide +kernel
theorem valueTagged250_18 : bTagged18 host250 tags250_4 tags250_5 tags250_6 = 1285491214890415350047040 := by decide +kernel
theorem valueTagged250_19 : bTagged19 host250 tags250_4 tags250_5 tags250_6 = -248910284495003675938560 := by decide +kernel
end Erdos23Certificate103R1H8Core
