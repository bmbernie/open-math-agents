import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags234_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (30, [0, 7, 1, 2]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (11, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (13, [0, 4, 6, 1]),
  (13, [0, 1, 7, 4]),
  (13, [0, 5, 6, 1]),
  (13, [0, 1, 7, 5]),
  (3, [1, 0, 7, 6]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (11, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (13, [0, 2, 7, 4]),
  (13, [0, 5, 6, 2]),
  (13, [0, 2, 7, 5]),
  (3, [2, 0, 7, 6]),
  (3, [0, 4, 5, 3]),
  (3, [4, 0, 6, 3]),
  (1, [0, 4, 3, 7]),
  (3, [5, 0, 6, 3]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (30, [0, 6, 4, 5]),
  (3, [0, 4, 5, 7]),
  (3, [4, 0, 6, 7]),
  (3, [5, 0, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (30, [1, 2, 3, 7]),
  (0, [1, 2, 4, 5]),
  (1, [4, 6, 1, 2]),
  (3, [7, 1, 2, 4]),
  (1, [5, 6, 1, 2]),
  (3, [7, 1, 2, 5]),
  (3, [7, 1, 2, 6]),
  (1, [1, 3, 4, 5]),
  (12, [1, 4, 6, 3]),
  (3, [1, 3, 7, 4]),
  (12, [1, 5, 6, 3]),
  (3, [1, 3, 7, 5]),
  (3, [1, 3, 7, 6]),
  (3, [6, 4, 5, 1]),
  (1, [1, 7, 4, 5]),
  (12, [1, 4, 6, 7]),
  (12, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (12, [2, 4, 6, 3]),
  (3, [2, 3, 7, 4]),
  (12, [2, 5, 6, 3]),
  (3, [2, 3, 7, 5]),
  (3, [2, 3, 7, 6]),
  (3, [6, 4, 5, 2]),
  (1, [2, 7, 4, 5]),
  (12, [2, 4, 6, 7]),
  (12, [2, 5, 6, 7]),
  (3, [6, 4, 5, 3]),
  (0, [3, 4, 5, 7]),
  (1, [4, 6, 3, 7]),
  (1, [5, 6, 3, 7]),
  (3, [6, 4, 5, 7])
]
theorem tagsOK234_4 : checkFootprintTags host234 4 tags234_4 = true := by decide +kernel
theorem tagLabelsOK234_4 : checkTagLabels models4 tags234_4 = true := by decide +kernel

def tags234_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (222, [1, 2, 0, 3, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 4, 6, 1, 2]),
  (94, [0, 7, 1, 2, 4]),
  (77, [0, 5, 6, 1, 2]),
  (94, [0, 7, 1, 2, 5]),
  (30, [0, 7, 1, 2, 6]),
  (77, [0, 1, 3, 4, 5]),
  (86, [1, 4, 0, 6, 3]),
  (77, [1, 0, 4, 3, 7]),
  (86, [1, 5, 0, 6, 3]),
  (77, [1, 0, 5, 3, 7]),
  (11, [1, 0, 3, 7, 6]),
  (94, [0, 6, 4, 5, 1]),
  (77, [0, 1, 7, 4, 5]),
  (86, [1, 4, 0, 6, 7]),
  (86, [1, 5, 0, 6, 7]),
  (77, [0, 2, 3, 4, 5]),
  (86, [2, 4, 0, 6, 3]),
  (77, [2, 0, 4, 3, 7]),
  (86, [2, 5, 0, 6, 3]),
  (77, [2, 0, 5, 3, 7]),
  (11, [2, 0, 3, 7, 6]),
  (94, [0, 6, 4, 5, 2]),
  (77, [0, 2, 7, 4, 5]),
  (86, [2, 4, 0, 6, 7]),
  (86, [2, 5, 0, 6, 7]),
  (30, [0, 6, 4, 5, 3]),
  (3, [0, 4, 5, 3, 7]),
  (3, [4, 0, 6, 3, 7]),
  (3, [5, 0, 6, 3, 7]),
  (30, [0, 6, 4, 5, 7]),
  (3, [3, 1, 2, 4, 5]),
  (76, [3, 4, 6, 1, 2]),
  (30, [1, 2, 3, 7, 4]),
  (76, [3, 5, 6, 1, 2]),
  (30, [1, 2, 3, 7, 5]),
  (30, [1, 2, 3, 7, 6]),
  (3, [6, 4, 5, 1, 2]),
  (3, [7, 1, 2, 4, 5]),
  (76, [7, 4, 6, 1, 2]),
  (76, [7, 5, 6, 1, 2]),
  (76, [6, 1, 3, 4, 5]),
  (3, [1, 3, 7, 4, 5]),
  (76, [1, 4, 6, 3, 7]),
  (76, [1, 5, 6, 3, 7]),
  (76, [6, 1, 7, 4, 5]),
  (76, [6, 2, 3, 4, 5]),
  (3, [2, 3, 7, 4, 5]),
  (76, [2, 4, 6, 3, 7]),
  (76, [2, 5, 6, 3, 7]),
  (76, [6, 2, 7, 4, 5]),
  (3, [6, 4, 5, 3, 7])
]
theorem tagsOK234_5 : checkFootprintTags host234 5 tags234_5 = true := by decide +kernel
theorem tagLabelsOK234_5 : checkTagLabels models5 tags234_5 = true := by decide +kernel

def tags234_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (3302, [1, 2, 0, 4, 3, 7]),
  (3298, [0, 3, 5, 6, 1, 2]),
  (3302, [1, 2, 0, 5, 3, 7]),
  (222, [1, 2, 0, 3, 7, 6]),
  (1118, [0, 6, 4, 5, 1, 2]),
  (1118, [0, 7, 1, 2, 4, 5]),
  (3298, [0, 7, 4, 6, 1, 2]),
  (3298, [0, 7, 5, 6, 1, 2]),
  (3298, [0, 6, 1, 3, 4, 5]),
  (1109, [0, 1, 3, 7, 4, 5]),
  (1110, [1, 4, 0, 6, 3, 7]),
  (1110, [1, 5, 0, 6, 3, 7]),
  (3298, [0, 6, 1, 7, 4, 5]),
  (3298, [0, 6, 2, 3, 4, 5]),
  (1109, [0, 2, 3, 7, 4, 5]),
  (1110, [2, 4, 0, 6, 3, 7]),
  (1110, [2, 5, 0, 6, 3, 7]),
  (3298, [0, 6, 2, 7, 4, 5]),
  (30, [0, 6, 4, 5, 3, 7]),
  (1108, [3, 6, 4, 5, 1, 2]),
  (30, [1, 2, 3, 7, 4, 5]),
  (3296, [1, 2, 4, 6, 3, 7]),
  (3296, [1, 2, 5, 6, 3, 7]),
  (1108, [6, 7, 1, 2, 4, 5]),
  (1108, [1, 6, 4, 5, 3, 7]),
  (1108, [2, 6, 4, 5, 3, 7])
]
theorem tagsOK234_6 : checkFootprintTags host234 6 tags234_6 = true := by decide +kernel
theorem tagLabelsOK234_6 : checkTagLabels models6 tags234_6 = true := by decide +kernel

theorem valueTagged234_0 : bTagged0 host234 tags234_4 tags234_5 tags234_6 = 924197336064000000000000 := by decide +kernel
theorem valueTagged234_1 : bTagged1 host234 tags234_4 tags234_5 tags234_6 = 0 := by decide +kernel
theorem valueTagged234_2 : bTagged2 host234 tags234_4 tags234_5 tags234_6 = -1878231582048000000000000 := by decide +kernel
theorem valueTagged234_3 : bTagged3 host234 tags234_4 tags234_5 tags234_6 = -752656435276385467537920 := by decide +kernel
theorem valueTagged234_4 : bTagged4 host234 tags234_4 tags234_5 tags234_6 = 0 := by decide +kernel
theorem valueTagged234_5 : bTagged5 host234 tags234_4 tags234_5 tags234_6 = 0 := by decide +kernel
theorem valueTagged234_6 : bTagged6 host234 tags234_4 tags234_5 tags234_6 = 0 := by decide +kernel
theorem valueTagged234_7 : bTagged7 host234 tags234_4 tags234_5 tags234_6 = 0 := by decide +kernel
theorem valueTagged234_8 : bTagged8 host234 tags234_4 tags234_5 tags234_6 = -8615301313852178543520000 := by decide +kernel
theorem valueTagged234_9 : bTagged9 host234 tags234_4 tags234_5 tags234_6 = 0 := by decide +kernel
theorem valueTagged234_10 : bTagged10 host234 tags234_4 tags234_5 tags234_6 = -1302401477589766565356800 := by decide +kernel
theorem valueTagged234_11 : bTagged11 host234 tags234_4 tags234_5 tags234_6 = 0 := by decide +kernel
theorem valueTagged234_12 : bTagged12 host234 tags234_4 tags234_5 tags234_6 = 8745858014034432209760000 := by decide +kernel
theorem valueTagged234_13 : bTagged13 host234 tags234_4 tags234_5 tags234_6 = 0 := by decide +kernel
theorem valueTagged234_14 : bTagged14 host234 tags234_4 tags234_5 tags234_6 = 0 := by decide +kernel
theorem valueTagged234_15 : bTagged15 host234 tags234_4 tags234_5 tags234_6 = 999469303661595986841600 := by decide +kernel
theorem valueTagged234_16 : bTagged16 host234 tags234_4 tags234_5 tags234_6 = -1880106462180222598195200 := by decide +kernel
theorem valueTagged234_17 : bTagged17 host234 tags234_4 tags234_5 tags234_6 = 962543158879323946199040 := by decide +kernel
theorem valueTagged234_18 : bTagged18 host234 tags234_4 tags234_5 tags234_6 = 1479143672237046841576320 := by decide +kernel
theorem valueTagged234_19 : bTagged19 host234 tags234_4 tags234_5 tags234_6 = 1259106085372064120169600 := by decide +kernel
end Erdos23Certificate103R1H8Core
