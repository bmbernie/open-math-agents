import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags154_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (13, [0, 1, 6, 2]),
  (13, [0, 1, 7, 2]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (11, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [1, 0, 6, 4]),
  (3, [1, 0, 7, 4]),
  (11, [1, 0, 5, 6]),
  (11, [1, 0, 5, 7]),
  (11, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [1, 3, 6, 2]),
  (3, [1, 3, 7, 2]),
  (13, [2, 5, 1, 4]),
  (12, [1, 2, 4, 6]),
  (12, [1, 2, 4, 7]),
  (13, [1, 5, 2, 6]),
  (13, [1, 5, 2, 7]),
  (3, [1, 6, 7, 2]),
  (13, [1, 3, 4, 5]),
  (13, [1, 3, 4, 6]),
  (13, [1, 3, 4, 7]),
  (11, [1, 3, 5, 6]),
  (11, [1, 3, 5, 7]),
  (11, [1, 3, 6, 7]),
  (3, [1, 5, 6, 4]),
  (3, [1, 5, 7, 4]),
  (3, [1, 6, 7, 4]),
  (11, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (1, [2, 5, 3, 6]),
  (1, [2, 5, 3, 7]),
  (0, [2, 3, 6, 7]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK154_4 : checkFootprintTags host154 4 tags154_4 = true := by decide +kernel
theorem tagLabelsOK154_4 : checkTagLabels models4 tags154_4 = true := by decide +kernel

def tags154_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [1, 0, 2, 3, 6]),
  (77, [1, 0, 2, 3, 7]),
  (94, [2, 1, 0, 5, 4]),
  (86, [1, 2, 0, 4, 6]),
  (86, [1, 2, 0, 4, 7]),
  (94, [1, 2, 0, 5, 6]),
  (94, [1, 2, 0, 5, 7]),
  (77, [1, 0, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [1, 3, 4, 0, 6]),
  (77, [1, 3, 4, 0, 7]),
  (75, [1, 0, 3, 5, 6]),
  (75, [1, 0, 3, 5, 7]),
  (75, [1, 0, 3, 6, 7]),
  (11, [1, 0, 5, 6, 4]),
  (11, [1, 0, 5, 7, 4]),
  (11, [1, 0, 6, 7, 4]),
  (75, [1, 0, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (13, [2, 4, 3, 0, 6]),
  (13, [2, 4, 3, 0, 7]),
  (3, [2, 0, 5, 3, 6]),
  (3, [2, 0, 5, 3, 7]),
  (1, [0, 2, 3, 6, 7]),
  (11, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (3, [2, 0, 5, 6, 7]),
  (1, [3, 4, 0, 5, 6]),
  (1, [3, 4, 0, 5, 7]),
  (1, [3, 4, 0, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (236, [1, 2, 4, 3, 5]),
  (86, [1, 4, 3, 2, 6]),
  (86, [1, 4, 3, 2, 7]),
  (77, [1, 5, 2, 3, 6]),
  (77, [1, 5, 2, 3, 7]),
  (11, [1, 3, 6, 7, 2]),
  (86, [1, 2, 5, 4, 6]),
  (86, [1, 2, 5, 4, 7]),
  (76, [1, 2, 4, 6, 7]),
  (77, [1, 5, 2, 6, 7]),
  (77, [1, 3, 4, 5, 6]),
  (77, [1, 3, 4, 5, 7]),
  (77, [1, 3, 4, 6, 7]),
  (75, [1, 3, 5, 6, 7]),
  (11, [1, 5, 6, 7, 4]),
  (13, [2, 4, 3, 5, 6]),
  (13, [2, 4, 3, 5, 7]),
  (3, [4, 2, 3, 6, 7]),
  (1, [2, 5, 3, 6, 7]),
  (3, [2, 4, 5, 6, 7]),
  (1, [3, 4, 5, 6, 7])
]
theorem tagsOK154_5 : checkFootprintTags host154 5 tags154_5 = true := by decide +kernel
theorem tagLabelsOK154_5 : checkTagLabels models5 tags154_5 = true := by decide +kernel

def tags154_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (1260, [1, 2, 4, 3, 0, 7]),
  (1118, [1, 2, 0, 5, 3, 6]),
  (1118, [1, 2, 0, 5, 3, 7]),
  (1101, [1, 0, 2, 3, 6, 7]),
  (1182, [1, 2, 0, 5, 4, 6]),
  (1182, [1, 2, 0, 5, 4, 7]),
  (1110, [1, 2, 0, 4, 6, 7]),
  (1118, [1, 2, 0, 5, 6, 7]),
  (1101, [1, 3, 4, 0, 5, 6]),
  (1101, [1, 3, 4, 0, 5, 7]),
  (1101, [1, 3, 4, 0, 6, 7]),
  (1099, [1, 0, 3, 5, 6, 7]),
  (75, [1, 0, 5, 6, 7, 4]),
  (77, [2, 4, 3, 0, 5, 6]),
  (77, [2, 4, 3, 0, 5, 7]),
  (13, [2, 4, 3, 0, 6, 7]),
  (3, [2, 0, 5, 3, 6, 7]),
  (11, [2, 0, 4, 5, 6, 7]),
  (1, [3, 4, 0, 5, 6, 7]),
  (1260, [1, 2, 4, 3, 5, 6]),
  (1260, [1, 2, 4, 3, 5, 7]),
  (1110, [1, 4, 3, 2, 6, 7]),
  (1101, [1, 5, 2, 3, 6, 7]),
  (1110, [1, 2, 5, 4, 6, 7]),
  (1101, [1, 3, 4, 5, 6, 7]),
  (13, [2, 4, 3, 5, 6, 7])
]
theorem tagsOK154_6 : checkFootprintTags host154 6 tags154_6 = true := by decide +kernel
theorem tagLabelsOK154_6 : checkTagLabels models6 tags154_6 = true := by decide +kernel

theorem valueTagged154_0 : bTagged0 host154 tags154_4 tags154_5 tags154_6 = 3897051299827200000000000 := by decide +kernel
theorem valueTagged154_1 : bTagged1 host154 tags154_4 tags154_5 tags154_6 = -180419690496000000000000 := by decide +kernel
theorem valueTagged154_2 : bTagged2 host154 tags154_4 tags154_5 tags154_6 = -821032696800000000000000 := by decide +kernel
theorem valueTagged154_3 : bTagged3 host154 tags154_4 tags154_5 tags154_6 = 0 := by decide +kernel
theorem valueTagged154_4 : bTagged4 host154 tags154_4 tags154_5 tags154_6 = 0 := by decide +kernel
theorem valueTagged154_5 : bTagged5 host154 tags154_4 tags154_5 tags154_6 = 271645424876409798844800 := by decide +kernel
theorem valueTagged154_6 : bTagged6 host154 tags154_4 tags154_5 tags154_6 = -12301838836090588837555200 := by decide +kernel
theorem valueTagged154_7 : bTagged7 host154 tags154_4 tags154_5 tags154_6 = 9086162831381889192960000 := by decide +kernel
theorem valueTagged154_8 : bTagged8 host154 tags154_4 tags154_5 tags154_6 = 24779188265039614886400 := by decide +kernel
theorem valueTagged154_9 : bTagged9 host154 tags154_4 tags154_5 tags154_6 = 2070336253030467851404800 := by decide +kernel
theorem valueTagged154_10 : bTagged10 host154 tags154_4 tags154_5 tags154_6 = 0 := by decide +kernel
theorem valueTagged154_11 : bTagged11 host154 tags154_4 tags154_5 tags154_6 = 4312557066142683179596800 := by decide +kernel
theorem valueTagged154_12 : bTagged12 host154 tags154_4 tags154_5 tags154_6 = 0 := by decide +kernel
theorem valueTagged154_13 : bTagged13 host154 tags154_4 tags154_5 tags154_6 = -929322574735834364486400 := by decide +kernel
theorem valueTagged154_14 : bTagged14 host154 tags154_4 tags154_5 tags154_6 = -2778425753970582589747200 := by decide +kernel
theorem valueTagged154_15 : bTagged15 host154 tags154_4 tags154_5 tags154_6 = 0 := by decide +kernel
theorem valueTagged154_16 : bTagged16 host154 tags154_4 tags154_5 tags154_6 = 1967753701507542947481600 := by decide +kernel
theorem valueTagged154_17 : bTagged17 host154 tags154_4 tags154_5 tags154_6 = -1477538345804145637415040 := by decide +kernel
theorem valueTagged154_18 : bTagged18 host154 tags154_4 tags154_5 tags154_6 = -1115718938974210822056000 := by decide +kernel
theorem valueTagged154_19 : bTagged19 host154 tags154_4 tags154_5 tags154_6 = -2084275814196849184900800 := by decide +kernel
end Erdos23Certificate103R1H8Core
