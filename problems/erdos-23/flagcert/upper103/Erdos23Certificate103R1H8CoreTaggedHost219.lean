import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags219_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (13, [0, 2, 7, 1]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (13, [0, 1, 6, 4]),
  (3, [0, 1, 4, 7]),
  (13, [0, 1, 6, 5]),
  (3, [0, 1, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (11, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (13, [0, 2, 7, 4]),
  (3, [0, 2, 5, 6]),
  (13, [0, 2, 7, 5]),
  (3, [2, 0, 7, 6]),
  (3, [0, 4, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (1, [0, 5, 3, 6]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (3, [0, 4, 5, 6]),
  (3, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (13, [1, 3, 2, 6]),
  (13, [2, 3, 1, 7]),
  (0, [1, 2, 4, 5]),
  (1, [1, 6, 2, 4]),
  (1, [2, 7, 1, 4]),
  (1, [1, 6, 2, 5]),
  (1, [2, 7, 1, 5]),
  (12, [1, 2, 7, 6]),
  (1, [1, 3, 4, 5]),
  (3, [1, 3, 6, 4]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 6, 5]),
  (1, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (1, [1, 6, 4, 5]),
  (0, [1, 4, 5, 7]),
  (1, [1, 6, 4, 7]),
  (1, [1, 6, 5, 7]),
  (1, [2, 3, 4, 5]),
  (1, [2, 3, 4, 6]),
  (3, [2, 3, 7, 4]),
  (1, [2, 3, 5, 6]),
  (3, [2, 3, 7, 5]),
  (3, [2, 3, 7, 6]),
  (0, [2, 4, 5, 6]),
  (1, [2, 7, 4, 5]),
  (1, [2, 7, 4, 6]),
  (1, [2, 7, 5, 6]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK219_4 : checkFootprintTags host219 4 tags219_4 = true := by decide +kernel
theorem tagLabelsOK219_4 : checkTagLabels models4 tags219_4 = true := by decide +kernel

def tags219_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [1, 2, 0, 3, 6]),
  (94, [2, 1, 0, 3, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 1, 6, 2, 4]),
  (77, [0, 2, 7, 1, 4]),
  (77, [0, 1, 6, 2, 5]),
  (77, [0, 2, 7, 1, 5]),
  (86, [1, 2, 0, 7, 6]),
  (77, [0, 1, 3, 4, 5]),
  (77, [1, 0, 4, 3, 6]),
  (13, [0, 1, 3, 4, 7]),
  (77, [1, 0, 5, 3, 6]),
  (13, [0, 1, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (77, [0, 1, 6, 4, 5]),
  (11, [0, 1, 4, 5, 7]),
  (13, [0, 1, 6, 4, 7]),
  (13, [0, 1, 6, 5, 7]),
  (77, [0, 2, 3, 4, 5]),
  (13, [0, 2, 3, 4, 6]),
  (77, [2, 0, 4, 3, 7]),
  (13, [0, 2, 3, 5, 6]),
  (77, [2, 0, 5, 3, 7]),
  (11, [2, 0, 3, 7, 6]),
  (11, [0, 2, 4, 5, 6]),
  (77, [0, 2, 7, 4, 5]),
  (13, [0, 2, 7, 4, 6]),
  (13, [0, 2, 7, 5, 6]),
  (3, [0, 4, 5, 3, 6]),
  (3, [0, 4, 5, 3, 7]),
  (1, [0, 4, 3, 6, 7]),
  (1, [0, 5, 3, 6, 7]),
  (3, [0, 4, 5, 6, 7]),
  (3, [3, 1, 2, 4, 5]),
  (13, [1, 3, 2, 6, 4]),
  (13, [2, 3, 1, 7, 4]),
  (13, [1, 3, 2, 6, 5]),
  (13, [2, 3, 1, 7, 5]),
  (86, [1, 2, 3, 7, 6]),
  (1, [1, 6, 2, 4, 5]),
  (1, [2, 7, 1, 4, 5]),
  (12, [1, 2, 7, 6, 4]),
  (12, [1, 2, 7, 6, 5]),
  (3, [1, 3, 6, 4, 5]),
  (1, [1, 3, 4, 5, 7]),
  (3, [1, 3, 6, 4, 7]),
  (3, [1, 3, 6, 5, 7]),
  (1, [1, 6, 4, 5, 7]),
  (1, [2, 3, 4, 5, 6]),
  (3, [2, 3, 7, 4, 5]),
  (3, [2, 3, 7, 4, 6]),
  (3, [2, 3, 7, 5, 6]),
  (1, [2, 7, 4, 5, 6]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK219_5 : checkFootprintTags host219 5 tags219_5 = true := by decide +kernel
theorem tagLabelsOK219_5 : checkTagLabels models5 tags219_5 = true := by decide +kernel

def tags219_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (1197, [0, 1, 3, 2, 6, 4]),
  (1197, [0, 2, 3, 1, 7, 4]),
  (1197, [0, 1, 3, 2, 6, 5]),
  (1197, [0, 2, 3, 1, 7, 5]),
  (1182, [1, 2, 0, 3, 7, 6]),
  (1101, [0, 1, 6, 2, 4, 5]),
  (1101, [0, 2, 7, 1, 4, 5]),
  (1187, [0, 1, 2, 7, 6, 4]),
  (1187, [0, 1, 2, 7, 6, 5]),
  (1109, [0, 1, 3, 6, 4, 5]),
  (77, [0, 1, 3, 4, 5, 7]),
  (77, [1, 0, 4, 3, 6, 7]),
  (77, [1, 0, 5, 3, 6, 7]),
  (77, [0, 1, 6, 4, 5, 7]),
  (77, [0, 2, 3, 4, 5, 6]),
  (1109, [0, 2, 3, 7, 4, 5]),
  (77, [2, 0, 4, 3, 7, 6]),
  (77, [2, 0, 5, 3, 7, 6]),
  (77, [0, 2, 7, 4, 5, 6]),
  (3, [0, 4, 5, 3, 6, 7]),
  (13, [1, 3, 2, 6, 4, 5]),
  (13, [2, 3, 1, 7, 4, 5]),
  (86, [1, 2, 3, 7, 6, 4]),
  (86, [1, 2, 3, 7, 6, 5]),
  (12, [1, 2, 7, 6, 4, 5]),
  (3, [1, 3, 6, 4, 5, 7]),
  (3, [2, 3, 7, 4, 5, 6])
]
theorem tagsOK219_6 : checkFootprintTags host219 6 tags219_6 = true := by decide +kernel
theorem tagLabelsOK219_6 : checkTagLabels models6 tags219_6 = true := by decide +kernel

theorem valueTagged219_0 : bTagged0 host219 tags219_4 tags219_5 tags219_6 = -2582536175308800000000000 := by decide +kernel
theorem valueTagged219_1 : bTagged1 host219 tags219_4 tags219_5 tags219_6 = -420245864448000000000000 := by decide +kernel
theorem valueTagged219_2 : bTagged2 host219 tags219_4 tags219_5 tags219_6 = 624761906400000000000000 := by decide +kernel
theorem valueTagged219_3 : bTagged3 host219 tags219_4 tags219_5 tags219_6 = 0 := by decide +kernel
theorem valueTagged219_4 : bTagged4 host219 tags219_4 tags219_5 tags219_6 = 0 := by decide +kernel
theorem valueTagged219_5 : bTagged5 host219 tags219_4 tags219_5 tags219_6 = 2967943436556196248576000 := by decide +kernel
theorem valueTagged219_6 : bTagged6 host219 tags219_4 tags219_5 tags219_6 = 1451735481380509338163200 := by decide +kernel
theorem valueTagged219_7 : bTagged7 host219 tags219_4 tags219_5 tags219_6 = 562703091811392384921600 := by decide +kernel
theorem valueTagged219_8 : bTagged8 host219 tags219_4 tags219_5 tags219_6 = 22537541658615046069132800 := by decide +kernel
theorem valueTagged219_9 : bTagged9 host219 tags219_4 tags219_5 tags219_6 = -1340581544337776348678400 := by decide +kernel
theorem valueTagged219_10 : bTagged10 host219 tags219_4 tags219_5 tags219_6 = 0 := by decide +kernel
theorem valueTagged219_11 : bTagged11 host219 tags219_4 tags219_5 tags219_6 = -9495205549320557829772800 := by decide +kernel
theorem valueTagged219_12 : bTagged12 host219 tags219_4 tags219_5 tags219_6 = 0 := by decide +kernel
theorem valueTagged219_13 : bTagged13 host219 tags219_4 tags219_5 tags219_6 = 0 := by decide +kernel
theorem valueTagged219_14 : bTagged14 host219 tags219_4 tags219_5 tags219_6 = 0 := by decide +kernel
theorem valueTagged219_15 : bTagged15 host219 tags219_4 tags219_5 tags219_6 = -10974306918752101477627200 := by decide +kernel
theorem valueTagged219_16 : bTagged16 host219 tags219_4 tags219_5 tags219_6 = 0 := by decide +kernel
theorem valueTagged219_17 : bTagged17 host219 tags219_4 tags219_5 tags219_6 = -1205360743267422504299520 := by decide +kernel
theorem valueTagged219_18 : bTagged18 host219 tags219_4 tags219_5 tags219_6 = -476063583887567888596800 := by decide +kernel
theorem valueTagged219_19 : bTagged19 host219 tags219_4 tags219_5 tags219_6 = -1708623059474408684540160 := by decide +kernel
end Erdos23Certificate103R1H8Core
