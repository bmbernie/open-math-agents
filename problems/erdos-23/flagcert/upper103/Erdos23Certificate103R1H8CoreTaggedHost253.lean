import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags253_4 : List (RootTag 8) := [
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
  (13, [0, 4, 6, 1]),
  (3, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 4, 6, 2]),
  (3, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [4, 0, 5, 3]),
  (3, [4, 0, 6, 3]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (11, [4, 0, 5, 6]),
  (3, [4, 0, 5, 7]),
  (3, [4, 0, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [4, 5, 1, 2]),
  (1, [4, 6, 1, 2]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (12, [1, 4, 5, 3]),
  (12, [1, 4, 6, 3]),
  (1, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (3, [4, 5, 6, 1]),
  (1, [4, 5, 1, 7]),
  (1, [4, 6, 1, 7]),
  (0, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (12, [2, 4, 6, 3]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (3, [4, 5, 6, 2]),
  (1, [4, 5, 2, 7]),
  (1, [4, 6, 2, 7]),
  (0, [2, 5, 6, 7]),
  (3, [4, 5, 6, 3]),
  (1, [4, 5, 3, 7]),
  (1, [4, 6, 3, 7]),
  (0, [3, 5, 6, 7]),
  (3, [4, 5, 6, 7])
]
theorem tagsOK253_4 : checkFootprintTags host253 4 tags253_4 = true := by decide +kernel
theorem tagLabelsOK253_4 : checkTagLabels models4 tags253_4 = true := by decide +kernel

def tags253_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (77, [0, 4, 5, 1, 2]),
  (77, [0, 4, 6, 1, 2]),
  (11, [0, 1, 2, 4, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (86, [1, 4, 0, 5, 3]),
  (86, [1, 4, 0, 6, 3]),
  (13, [0, 1, 3, 4, 7]),
  (3, [1, 0, 3, 5, 6]),
  (3, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (77, [4, 0, 1, 5, 6]),
  (13, [0, 4, 5, 1, 7]),
  (13, [0, 4, 6, 1, 7]),
  (1, [0, 1, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (86, [2, 4, 0, 6, 3]),
  (13, [0, 2, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (77, [4, 0, 2, 5, 6]),
  (13, [0, 4, 5, 2, 7]),
  (13, [0, 4, 6, 2, 7]),
  (1, [0, 2, 5, 6, 7]),
  (11, [4, 0, 5, 6, 3]),
  (3, [4, 0, 5, 3, 7]),
  (3, [4, 0, 6, 3, 7]),
  (0, [0, 3, 5, 6, 7]),
  (11, [4, 0, 5, 6, 7]),
  (76, [3, 4, 5, 1, 2]),
  (76, [3, 4, 6, 1, 2]),
  (3, [3, 1, 2, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (3, [4, 5, 6, 1, 2]),
  (1, [4, 5, 1, 2, 7]),
  (1, [4, 6, 1, 2, 7]),
  (0, [1, 2, 5, 6, 7]),
  (76, [4, 1, 3, 5, 6]),
  (12, [1, 4, 5, 3, 7]),
  (12, [1, 4, 6, 3, 7]),
  (1, [1, 3, 5, 6, 7]),
  (3, [4, 5, 6, 1, 7]),
  (76, [4, 2, 3, 5, 6]),
  (12, [2, 4, 5, 3, 7]),
  (12, [2, 4, 6, 3, 7]),
  (1, [2, 3, 5, 6, 7]),
  (3, [4, 5, 6, 2, 7]),
  (3, [4, 5, 6, 3, 7])
]
theorem tagsOK253_5 : checkFootprintTags host253 5 tags253_5 = true := by decide +kernel
theorem tagLabelsOK253_5 : checkTagLabels models5 tags253_5 = true := by decide +kernel

def tags253_6 : List (RootTag 8) := [
  (3298, [0, 3, 4, 5, 1, 2]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (94, [0, 3, 1, 2, 4, 7]),
  (30, [0, 3, 1, 2, 5, 6]),
  (30, [0, 3, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (1109, [0, 4, 5, 6, 1, 2]),
  (77, [0, 4, 5, 1, 2, 7]),
  (77, [0, 4, 6, 1, 2, 7]),
  (3, [0, 1, 2, 5, 6, 7]),
  (1110, [4, 1, 0, 3, 5, 6]),
  (86, [1, 4, 0, 5, 3, 7]),
  (86, [1, 4, 0, 6, 3, 7]),
  (3, [1, 0, 3, 5, 6, 7]),
  (77, [4, 0, 1, 5, 6, 7]),
  (1110, [4, 2, 0, 3, 5, 6]),
  (86, [2, 4, 0, 5, 3, 7]),
  (86, [2, 4, 0, 6, 3, 7]),
  (3, [2, 0, 3, 5, 6, 7]),
  (77, [4, 0, 2, 5, 6, 7]),
  (11, [4, 0, 5, 6, 3, 7]),
  (1108, [3, 4, 5, 6, 1, 2]),
  (76, [3, 4, 5, 1, 2, 7]),
  (76, [3, 4, 6, 1, 2, 7]),
  (3, [3, 1, 2, 5, 6, 7]),
  (3, [4, 5, 6, 1, 2, 7]),
  (76, [4, 1, 3, 5, 6, 7]),
  (76, [4, 2, 3, 5, 6, 7])
]
theorem tagsOK253_6 : checkFootprintTags host253 6 tags253_6 = true := by decide +kernel
theorem tagLabelsOK253_6 : checkTagLabels models6 tags253_6 = true := by decide +kernel

theorem valueTagged253_0 : bTagged0 host253 tags253_4 tags253_5 tags253_6 = -8946355656729600000000000 := by decide +kernel
theorem valueTagged253_1 : bTagged1 host253 tags253_4 tags253_5 tags253_6 = 369640341504000000000000 := by decide +kernel
theorem valueTagged253_2 : bTagged2 host253 tags253_4 tags253_5 tags253_6 = 777970918656000000000000 := by decide +kernel
theorem valueTagged253_3 : bTagged3 host253 tags253_4 tags253_5 tags253_6 = 0 := by decide +kernel
theorem valueTagged253_4 : bTagged4 host253 tags253_4 tags253_5 tags253_6 = 0 := by decide +kernel
theorem valueTagged253_5 : bTagged5 host253 tags253_4 tags253_5 tags253_6 = 35882977115994859142400 := by decide +kernel
theorem valueTagged253_6 : bTagged6 host253 tags253_4 tags253_5 tags253_6 = -3753542341299922137734400 := by decide +kernel
theorem valueTagged253_7 : bTagged7 host253 tags253_4 tags253_5 tags253_6 = 6713678926415040920640000 := by decide +kernel
theorem valueTagged253_8 : bTagged8 host253 tags253_4 tags253_5 tags253_6 = -9167800055392281757996800 := by decide +kernel
theorem valueTagged253_9 : bTagged9 host253 tags253_4 tags253_5 tags253_6 = 0 := by decide +kernel
theorem valueTagged253_10 : bTagged10 host253 tags253_4 tags253_5 tags253_6 = 0 := by decide +kernel
theorem valueTagged253_11 : bTagged11 host253 tags253_4 tags253_5 tags253_6 = 0 := by decide +kernel
theorem valueTagged253_12 : bTagged12 host253 tags253_4 tags253_5 tags253_6 = 1799323762445110343001600 := by decide +kernel
theorem valueTagged253_13 : bTagged13 host253 tags253_4 tags253_5 tags253_6 = 0 := by decide +kernel
theorem valueTagged253_14 : bTagged14 host253 tags253_4 tags253_5 tags253_6 = 0 := by decide +kernel
theorem valueTagged253_15 : bTagged15 host253 tags253_4 tags253_5 tags253_6 = 3321780849589495460659200 := by decide +kernel
theorem valueTagged253_16 : bTagged16 host253 tags253_4 tags253_5 tags253_6 = -890836495445129123289600 := by decide +kernel
theorem valueTagged253_17 : bTagged17 host253 tags253_4 tags253_5 tags253_6 = -450654580490006298890880 := by decide +kernel
theorem valueTagged253_18 : bTagged18 host253 tags253_4 tags253_5 tags253_6 = 7899528597941127572881920 := by decide +kernel
theorem valueTagged253_19 : bTagged19 host253 tags253_4 tags253_5 tags253_6 = 2233124275175205911076480 := by decide +kernel
end Erdos23Certificate103R1H8Core
