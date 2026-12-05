import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags337_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (30, [0, 6, 1, 2]),
  (11, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (13, [0, 1, 3, 7]),
  (11, [1, 0, 4, 5]),
  (11, [1, 0, 4, 6]),
  (13, [0, 1, 4, 7]),
  (11, [1, 0, 5, 6]),
  (13, [0, 1, 5, 7]),
  (13, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (13, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (13, [0, 2, 4, 7]),
  (11, [2, 0, 5, 6]),
  (13, [0, 2, 5, 7]),
  (13, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (1, [0, 7, 3, 4]),
  (0, [0, 3, 5, 6]),
  (1, [0, 7, 3, 5]),
  (1, [0, 7, 3, 6]),
  (0, [0, 4, 5, 6]),
  (1, [0, 7, 4, 5]),
  (1, [0, 7, 4, 6]),
  (1, [0, 7, 5, 6]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (30, [1, 2, 3, 6]),
  (3, [3, 1, 2, 7]),
  (30, [1, 2, 4, 5]),
  (30, [1, 2, 4, 6]),
  (3, [4, 1, 2, 7]),
  (30, [1, 2, 5, 6]),
  (3, [5, 1, 2, 7]),
  (3, [6, 1, 2, 7]),
  (11, [1, 3, 4, 5]),
  (11, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (11, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (11, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (3, [1, 4, 6, 7]),
  (3, [1, 5, 6, 7]),
  (11, [2, 3, 4, 5]),
  (11, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (11, [2, 3, 5, 6]),
  (3, [2, 3, 5, 7]),
  (3, [2, 3, 6, 7]),
  (11, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (3, [2, 4, 6, 7]),
  (3, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK337_4 : checkFootprintTags host337 4 tags337_4 = true := by decide +kernel
theorem tagLabelsOK337_4 : checkTagLabels models4 tags337_4 = true := by decide +kernel

def tags337_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (94, [0, 3, 1, 2, 7]),
  (222, [1, 2, 0, 4, 5]),
  (222, [1, 2, 0, 4, 6]),
  (94, [0, 4, 1, 2, 7]),
  (222, [1, 2, 0, 5, 6]),
  (94, [0, 5, 1, 2, 7]),
  (94, [0, 6, 1, 2, 7]),
  (75, [1, 0, 3, 4, 5]),
  (75, [1, 0, 3, 4, 6]),
  (77, [1, 0, 7, 3, 4]),
  (75, [1, 0, 3, 5, 6]),
  (77, [1, 0, 7, 3, 5]),
  (77, [1, 0, 7, 3, 6]),
  (75, [1, 0, 4, 5, 6]),
  (77, [1, 0, 7, 4, 5]),
  (77, [1, 0, 7, 4, 6]),
  (77, [1, 0, 7, 5, 6]),
  (75, [2, 0, 3, 4, 5]),
  (75, [2, 0, 3, 4, 6]),
  (77, [2, 0, 7, 3, 4]),
  (75, [2, 0, 3, 5, 6]),
  (77, [2, 0, 7, 3, 5]),
  (77, [2, 0, 7, 3, 6]),
  (75, [2, 0, 4, 5, 6]),
  (77, [2, 0, 7, 4, 5]),
  (77, [2, 0, 7, 4, 6]),
  (77, [2, 0, 7, 5, 6]),
  (0, [0, 3, 4, 5, 6]),
  (1, [0, 7, 3, 4, 5]),
  (1, [0, 7, 3, 4, 6]),
  (1, [0, 7, 3, 5, 6]),
  (1, [0, 7, 4, 5, 6]),
  (222, [1, 2, 3, 4, 5]),
  (222, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (222, [1, 2, 3, 5, 6]),
  (30, [1, 2, 3, 5, 7]),
  (30, [1, 2, 3, 6, 7]),
  (222, [1, 2, 4, 5, 6]),
  (30, [1, 2, 4, 5, 7]),
  (30, [1, 2, 4, 6, 7]),
  (30, [1, 2, 5, 6, 7]),
  (75, [1, 3, 4, 5, 6]),
  (11, [1, 3, 4, 5, 7]),
  (11, [1, 3, 4, 6, 7]),
  (11, [1, 3, 5, 6, 7]),
  (11, [1, 4, 5, 6, 7]),
  (75, [2, 3, 4, 5, 6]),
  (11, [2, 3, 4, 5, 7]),
  (11, [2, 3, 4, 6, 7]),
  (11, [2, 3, 5, 6, 7]),
  (11, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK337_5 : checkFootprintTags host337 5 tags337_5 = true := by decide +kernel
theorem tagLabelsOK337_5 : checkTagLabels models5 tags337_5 = true := by decide +kernel

def tags337_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3294, [1, 2, 0, 3, 4, 6]),
  (3302, [1, 2, 0, 7, 3, 4]),
  (3294, [1, 2, 0, 3, 5, 6]),
  (3302, [1, 2, 0, 7, 3, 5]),
  (3302, [1, 2, 0, 7, 3, 6]),
  (3294, [1, 2, 0, 4, 5, 6]),
  (3302, [1, 2, 0, 7, 4, 5]),
  (3302, [1, 2, 0, 7, 4, 6]),
  (3302, [1, 2, 0, 7, 5, 6]),
  (1099, [1, 0, 3, 4, 5, 6]),
  (1101, [1, 0, 7, 3, 4, 5]),
  (1101, [1, 0, 7, 3, 4, 6]),
  (1101, [1, 0, 7, 3, 5, 6]),
  (1101, [1, 0, 7, 4, 5, 6]),
  (1099, [2, 0, 3, 4, 5, 6]),
  (1101, [2, 0, 7, 3, 4, 5]),
  (1101, [2, 0, 7, 3, 4, 6]),
  (1101, [2, 0, 7, 3, 5, 6]),
  (1101, [2, 0, 7, 4, 5, 6]),
  (1, [0, 7, 3, 4, 5, 6]),
  (3294, [1, 2, 3, 4, 5, 6]),
  (222, [1, 2, 3, 4, 5, 7]),
  (222, [1, 2, 3, 4, 6, 7]),
  (222, [1, 2, 3, 5, 6, 7]),
  (222, [1, 2, 4, 5, 6, 7]),
  (75, [1, 3, 4, 5, 6, 7]),
  (75, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK337_6 : checkFootprintTags host337 6 tags337_6 = true := by decide +kernel
theorem tagLabelsOK337_6 : checkTagLabels models6 tags337_6 = true := by decide +kernel

theorem valueTagged337_0 : bTagged0 host337 tags337_4 tags337_5 tags337_6 = 6487553794406400000000000 := by decide +kernel
theorem valueTagged337_1 : bTagged1 host337 tags337_4 tags337_5 tags337_6 = -356438900736000000000000 := by decide +kernel
theorem valueTagged337_2 : bTagged2 host337 tags337_4 tags337_5 tags337_6 = -1395436662720000000000000 := by decide +kernel
theorem valueTagged337_3 : bTagged3 host337 tags337_4 tags337_5 tags337_6 = 8082223392607522912120320 := by decide +kernel
theorem valueTagged337_4 : bTagged4 host337 tags337_4 tags337_5 tags337_6 = 0 := by decide +kernel
theorem valueTagged337_5 : bTagged5 host337 tags337_4 tags337_5 tags337_6 = -1037128123781295928646400 := by decide +kernel
theorem valueTagged337_6 : bTagged6 host337 tags337_4 tags337_5 tags337_6 = 0 := by decide +kernel
theorem valueTagged337_7 : bTagged7 host337 tags337_4 tags337_5 tags337_6 = -5606352895974541876224000 := by decide +kernel
theorem valueTagged337_8 : bTagged8 host337 tags337_4 tags337_5 tags337_6 = 0 := by decide +kernel
theorem valueTagged337_9 : bTagged9 host337 tags337_4 tags337_5 tags337_6 = 0 := by decide +kernel
theorem valueTagged337_10 : bTagged10 host337 tags337_4 tags337_5 tags337_6 = -3387032872934693394009600 := by decide +kernel
theorem valueTagged337_11 : bTagged11 host337 tags337_4 tags337_5 tags337_6 = 0 := by decide +kernel
theorem valueTagged337_12 : bTagged12 host337 tags337_4 tags337_5 tags337_6 = 2369902677194875684492800 := by decide +kernel
theorem valueTagged337_13 : bTagged13 host337 tags337_4 tags337_5 tags337_6 = -2824846117056000000000000 := by decide +kernel
theorem valueTagged337_14 : bTagged14 host337 tags337_4 tags337_5 tags337_6 = 1747775280187970658662400 := by decide +kernel
theorem valueTagged337_15 : bTagged15 host337 tags337_4 tags337_5 tags337_6 = 0 := by decide +kernel
theorem valueTagged337_16 : bTagged16 host337 tags337_4 tags337_5 tags337_6 = -1349055290304000000000000 := by decide +kernel
theorem valueTagged337_17 : bTagged17 host337 tags337_4 tags337_5 tags337_6 = -1094525009734408954110720 := by decide +kernel
theorem valueTagged337_18 : bTagged18 host337 tags337_4 tags337_5 tags337_6 = 692097032561699293401600 := by decide +kernel
theorem valueTagged337_19 : bTagged19 host337 tags337_4 tags337_5 tags337_6 = -2387018338279270565959680 := by decide +kernel
end Erdos23Certificate103R1H8Core
