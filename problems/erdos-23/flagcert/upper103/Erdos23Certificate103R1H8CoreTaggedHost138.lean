import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags138_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (3, [1, 0, 6, 4]),
  (12, [0, 4, 7, 1]),
  (30, [0, 6, 1, 5]),
  (3, [0, 1, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (13, [2, 4, 7, 0]),
  (13, [0, 5, 6, 2]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (3, [4, 3, 7, 0]),
  (3, [5, 0, 6, 3]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (3, [5, 0, 6, 4]),
  (12, [0, 4, 7, 5]),
  (1, [4, 7, 0, 6]),
  (3, [5, 0, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (3, [1, 3, 6, 2]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (12, [1, 2, 4, 6]),
  (3, [4, 2, 7, 1]),
  (3, [6, 1, 5, 2]),
  (0, [1, 2, 5, 7]),
  (1, [1, 6, 2, 7]),
  (3, [3, 1, 4, 5]),
  (13, [1, 3, 4, 6]),
  (13, [3, 4, 7, 1]),
  (13, [1, 6, 5, 3]),
  (1, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (3, [6, 1, 5, 4]),
  (1, [4, 7, 1, 5]),
  (12, [1, 4, 7, 6]),
  (3, [6, 1, 5, 7]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (11, [4, 2, 3, 7]),
  (1, [5, 6, 2, 3]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (12, [2, 5, 6, 4]),
  (3, [4, 2, 7, 5]),
  (3, [4, 2, 7, 6]),
  (1, [5, 6, 2, 7]),
  (12, [3, 5, 6, 4]),
  (3, [4, 3, 7, 5]),
  (3, [4, 3, 7, 6]),
  (1, [5, 6, 3, 7]),
  (12, [4, 5, 6, 7])
]
theorem tagsOK138_4 : checkFootprintTags host138 4 tags138_4 = true := by decide +kernel
theorem tagLabelsOK138_4 : checkTagLabels models4 tags138_4 = true := by decide +kernel

def tags138_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [1, 0, 2, 3, 6]),
  (13, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (86, [1, 2, 0, 4, 6]),
  (86, [0, 4, 2, 7, 1]),
  (94, [0, 6, 1, 5, 2]),
  (11, [0, 1, 2, 5, 7]),
  (13, [0, 1, 6, 2, 7]),
  (86, [0, 3, 1, 4, 5]),
  (77, [1, 3, 4, 0, 6]),
  (86, [1, 4, 3, 7, 0]),
  (94, [1, 5, 0, 6, 3]),
  (13, [0, 1, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (30, [0, 6, 1, 5, 4]),
  (76, [0, 4, 7, 1, 5]),
  (76, [1, 4, 7, 0, 6]),
  (30, [0, 6, 1, 5, 7]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (77, [4, 2, 0, 3, 7]),
  (13, [0, 5, 6, 2, 3]),
  (3, [0, 2, 5, 3, 7]),
  (1, [0, 2, 3, 6, 7]),
  (86, [2, 5, 0, 6, 4]),
  (86, [0, 4, 2, 7, 5]),
  (13, [2, 4, 7, 0, 6]),
  (13, [0, 5, 6, 2, 7]),
  (76, [5, 3, 4, 0, 6]),
  (76, [4, 0, 5, 3, 7]),
  (3, [4, 3, 7, 0, 6]),
  (3, [5, 0, 6, 3, 7]),
  (76, [5, 4, 7, 0, 6]),
  (13, [3, 4, 2, 1, 5]),
  (86, [1, 4, 3, 2, 6]),
  (77, [4, 3, 1, 2, 7]),
  (13, [1, 6, 5, 3, 2]),
  (1, [1, 3, 2, 5, 7]),
  (3, [1, 3, 6, 2, 7]),
  (76, [6, 2, 4, 1, 5]),
  (3, [4, 2, 7, 1, 5]),
  (76, [4, 1, 6, 2, 7]),
  (3, [6, 1, 5, 2, 7]),
  (86, [3, 6, 1, 5, 4]),
  (13, [3, 4, 7, 1, 5]),
  (86, [1, 4, 3, 7, 6]),
  (13, [1, 6, 5, 3, 7]),
  (76, [6, 4, 7, 1, 5]),
  (76, [4, 5, 6, 2, 3]),
  (11, [4, 2, 3, 7, 5]),
  (11, [4, 2, 3, 7, 6]),
  (1, [5, 6, 2, 3, 7]),
  (76, [4, 5, 6, 2, 7]),
  (76, [4, 5, 6, 3, 7])
]
theorem tagsOK138_5 : checkFootprintTags host138 5 tags138_5 = true := by decide +kernel
theorem tagLabelsOK138_5 : checkTagLabels models5 tags138_5 = true := by decide +kernel

def tags138_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (1260, [4, 0, 1, 3, 2, 7]),
  (1197, [0, 1, 6, 5, 3, 2]),
  (77, [0, 1, 3, 2, 5, 7]),
  (77, [1, 0, 2, 3, 6, 7]),
  (3298, [0, 6, 2, 4, 1, 5]),
  (1110, [0, 4, 2, 7, 1, 5]),
  (1196, [1, 4, 2, 0, 7, 6]),
  (94, [0, 6, 1, 5, 2, 7]),
  (3298, [1, 5, 3, 4, 0, 6]),
  (1196, [0, 4, 3, 1, 7, 5]),
  (1110, [1, 4, 3, 7, 0, 6]),
  (94, [1, 5, 0, 6, 3, 7]),
  (3296, [0, 6, 4, 7, 1, 5]),
  (1196, [4, 5, 0, 2, 6, 3]),
  (1110, [4, 0, 2, 5, 3, 7]),
  (77, [4, 2, 0, 3, 7, 6]),
  (13, [0, 5, 6, 2, 3, 7]),
  (1196, [4, 5, 0, 2, 6, 7]),
  (1108, [4, 5, 0, 6, 3, 7]),
  (1196, [4, 6, 1, 3, 5, 2]),
  (77, [4, 3, 1, 2, 7, 5]),
  (1110, [4, 1, 3, 6, 2, 7]),
  (13, [1, 6, 5, 3, 2, 7]),
  (1108, [4, 6, 1, 5, 2, 7]),
  (1196, [4, 6, 1, 3, 5, 7]),
  (1100, [4, 5, 6, 2, 3, 7])
]
theorem tagsOK138_6 : checkFootprintTags host138 6 tags138_6 = true := by decide +kernel
theorem tagLabelsOK138_6 : checkTagLabels models6 tags138_6 = true := by decide +kernel

theorem valueTagged138_0 : bTagged0 host138 tags138_4 tags138_5 tags138_6 = -3747922636492800000000000 := by decide +kernel
theorem valueTagged138_1 : bTagged1 host138 tags138_4 tags138_5 tags138_6 = 0 := by decide +kernel
theorem valueTagged138_2 : bTagged2 host138 tags138_4 tags138_5 tags138_6 = 730869048000000000000000 := by decide +kernel
theorem valueTagged138_3 : bTagged3 host138 tags138_4 tags138_5 tags138_6 = 0 := by decide +kernel
theorem valueTagged138_4 : bTagged4 host138 tags138_4 tags138_5 tags138_6 = 0 := by decide +kernel
theorem valueTagged138_5 : bTagged5 host138 tags138_4 tags138_5 tags138_6 = 0 := by decide +kernel
theorem valueTagged138_6 : bTagged6 host138 tags138_4 tags138_5 tags138_6 = -21359903983542201888345600 := by decide +kernel
theorem valueTagged138_7 : bTagged7 host138 tags138_4 tags138_5 tags138_6 = 9862513765126231049856000 := by decide +kernel
theorem valueTagged138_8 : bTagged8 host138 tags138_4 tags138_5 tags138_6 = -6837440183332104163132800 := by decide +kernel
theorem valueTagged138_9 : bTagged9 host138 tags138_4 tags138_5 tags138_6 = 0 := by decide +kernel
theorem valueTagged138_10 : bTagged10 host138 tags138_4 tags138_5 tags138_6 = -14705550296103432934137600 := by decide +kernel
theorem valueTagged138_11 : bTagged11 host138 tags138_4 tags138_5 tags138_6 = 12257163172957948884921600 := by decide +kernel
theorem valueTagged138_12 : bTagged12 host138 tags138_4 tags138_5 tags138_6 = 3366284774018323588761600 := by decide +kernel
theorem valueTagged138_13 : bTagged13 host138 tags138_4 tags138_5 tags138_6 = 0 := by decide +kernel
theorem valueTagged138_14 : bTagged14 host138 tags138_4 tags138_5 tags138_6 = 0 := by decide +kernel
theorem valueTagged138_15 : bTagged15 host138 tags138_4 tags138_5 tags138_6 = 11775923141698062665625600 := by decide +kernel
theorem valueTagged138_16 : bTagged16 host138 tags138_4 tags138_5 tags138_6 = 5304319276453676080588800 := by decide +kernel
theorem valueTagged138_17 : bTagged17 host138 tags138_4 tags138_5 tags138_6 = 290234368203173416245120 := by decide +kernel
theorem valueTagged138_18 : bTagged18 host138 tags138_4 tags138_5 tags138_6 = -111629749900002406129920 := by decide +kernel
theorem valueTagged138_19 : bTagged19 host138 tags138_4 tags138_5 tags138_6 = -1866879369449243043960000 := by decide +kernel
end Erdos23Certificate103R1H8Core
