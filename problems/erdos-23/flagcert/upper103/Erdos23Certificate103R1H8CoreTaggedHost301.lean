import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags301_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (11, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (13, [0, 1, 3, 5]),
  (13, [0, 1, 3, 6]),
  (13, [1, 3, 7, 0]),
  (13, [0, 1, 4, 5]),
  (13, [0, 1, 4, 6]),
  (3, [1, 0, 4, 7]),
  (11, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (3, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (13, [0, 2, 3, 5]),
  (13, [0, 2, 3, 6]),
  (13, [2, 3, 7, 0]),
  (13, [0, 2, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (11, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (1, [0, 5, 3, 4]),
  (1, [0, 6, 3, 4]),
  (1, [3, 7, 0, 4]),
  (3, [0, 5, 6, 3]),
  (12, [0, 3, 7, 5]),
  (12, [0, 3, 7, 6]),
  (3, [0, 5, 6, 4]),
  (1, [0, 5, 4, 7]),
  (1, [0, 6, 4, 7]),
  (3, [0, 5, 6, 7]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (11, [3, 1, 2, 7]),
  (3, [4, 1, 2, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (13, [1, 3, 7, 4]),
  (1, [1, 3, 5, 6]),
  (3, [3, 1, 7, 5]),
  (3, [3, 1, 7, 6]),
  (1, [1, 4, 5, 6]),
  (1, [1, 4, 5, 7]),
  (1, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (13, [2, 3, 7, 4]),
  (1, [2, 3, 5, 6]),
  (3, [3, 2, 7, 5]),
  (3, [3, 2, 7, 6]),
  (1, [2, 4, 5, 6]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (1, [3, 7, 4, 5]),
  (1, [3, 7, 4, 6]),
  (1, [3, 7, 5, 6]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK301_4 : checkFootprintTags host301 4 tags301_4 = true := by decide +kernel
theorem tagLabelsOK301_4 : checkTagLabels models4 tags301_4 = true := by decide +kernel

def tags301_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [0, 3, 1, 2, 6]),
  (94, [3, 0, 1, 2, 7]),
  (94, [0, 4, 1, 2, 5]),
  (94, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (75, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (11, [0, 1, 2, 6, 7]),
  (77, [1, 0, 5, 3, 4]),
  (77, [1, 0, 6, 3, 4]),
  (77, [1, 3, 7, 0, 4]),
  (77, [0, 1, 3, 5, 6]),
  (86, [0, 3, 1, 7, 5]),
  (86, [0, 3, 1, 7, 6]),
  (77, [0, 1, 4, 5, 6]),
  (13, [0, 1, 4, 5, 7]),
  (13, [0, 1, 4, 6, 7]),
  (11, [0, 1, 5, 6, 7]),
  (77, [2, 0, 5, 3, 4]),
  (77, [2, 0, 6, 3, 4]),
  (77, [2, 3, 7, 0, 4]),
  (77, [0, 2, 3, 5, 6]),
  (86, [0, 3, 2, 7, 5]),
  (86, [0, 3, 2, 7, 6]),
  (77, [0, 2, 4, 5, 6]),
  (13, [0, 2, 4, 5, 7]),
  (13, [0, 2, 4, 6, 7]),
  (11, [0, 2, 5, 6, 7]),
  (3, [0, 5, 6, 3, 4]),
  (12, [0, 3, 7, 5, 4]),
  (12, [0, 3, 7, 6, 4]),
  (76, [0, 3, 7, 5, 6]),
  (3, [0, 5, 6, 4, 7]),
  (30, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (94, [3, 4, 1, 2, 7]),
  (3, [3, 1, 2, 5, 6]),
  (11, [3, 1, 2, 7, 5]),
  (11, [3, 1, 2, 7, 6]),
  (3, [4, 1, 2, 5, 6]),
  (3, [4, 1, 2, 5, 7]),
  (3, [4, 1, 2, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (3, [1, 3, 4, 5, 6]),
  (13, [1, 3, 7, 4, 5]),
  (13, [1, 3, 7, 4, 6]),
  (3, [3, 1, 7, 5, 6]),
  (1, [1, 4, 5, 6, 7]),
  (3, [2, 3, 4, 5, 6]),
  (13, [2, 3, 7, 4, 5]),
  (13, [2, 3, 7, 4, 6]),
  (3, [3, 2, 7, 5, 6]),
  (1, [2, 4, 5, 6, 7]),
  (1, [3, 7, 4, 5, 6])
]
theorem tagsOK301_5 : checkFootprintTags host301 5 tags301_5 = true := by decide +kernel
theorem tagLabelsOK301_5 : checkTagLabels models5 tags301_5 = true := by decide +kernel

def tags301_6 : List (RootTag 8) := [
  (3302, [1, 2, 0, 5, 3, 4]),
  (3302, [1, 2, 0, 6, 3, 4]),
  (3302, [1, 2, 3, 7, 0, 4]),
  (1118, [0, 3, 1, 2, 5, 6]),
  (1182, [0, 3, 1, 2, 7, 5]),
  (1182, [0, 3, 1, 2, 7, 6]),
  (1118, [0, 4, 1, 2, 5, 6]),
  (94, [0, 4, 1, 2, 5, 7]),
  (94, [0, 4, 1, 2, 6, 7]),
  (75, [0, 1, 2, 5, 6, 7]),
  (1109, [0, 1, 3, 4, 5, 6]),
  (1187, [1, 0, 3, 7, 5, 4]),
  (1187, [1, 0, 3, 7, 6, 4]),
  (1110, [0, 3, 1, 7, 5, 6]),
  (77, [0, 1, 4, 5, 6, 7]),
  (1109, [0, 2, 3, 4, 5, 6]),
  (1187, [2, 0, 3, 7, 5, 4]),
  (1187, [2, 0, 3, 7, 6, 4]),
  (1110, [0, 3, 2, 7, 5, 6]),
  (77, [0, 2, 4, 5, 6, 7]),
  (76, [0, 3, 7, 5, 6, 4]),
  (30, [1, 2, 3, 4, 5, 6]),
  (94, [3, 4, 1, 2, 7, 5]),
  (94, [3, 4, 1, 2, 7, 6]),
  (11, [3, 1, 2, 7, 5, 6]),
  (3, [4, 1, 2, 5, 6, 7]),
  (13, [1, 3, 7, 4, 5, 6]),
  (13, [2, 3, 7, 4, 5, 6])
]
theorem tagsOK301_6 : checkFootprintTags host301 6 tags301_6 = true := by decide +kernel
theorem tagLabelsOK301_6 : checkTagLabels models6 tags301_6 = true := by decide +kernel

theorem valueTagged301_0 : bTagged0 host301 tags301_4 tags301_5 tags301_6 = 2705529321216000000000000 := by decide +kernel
theorem valueTagged301_1 : bTagged1 host301 tags301_4 tags301_5 tags301_6 = 283830976512000000000000 := by decide +kernel
theorem valueTagged301_2 : bTagged2 host301 tags301_4 tags301_5 tags301_6 = -424378835040000000000000 := by decide +kernel
theorem valueTagged301_3 : bTagged3 host301 tags301_4 tags301_5 tags301_6 = 1698058891419974161372800 := by decide +kernel
theorem valueTagged301_4 : bTagged4 host301 tags301_4 tags301_5 tags301_6 = 0 := by decide +kernel
theorem valueTagged301_5 : bTagged5 host301 tags301_4 tags301_5 tags301_6 = -28405844552631675043200 := by decide +kernel
theorem valueTagged301_6 : bTagged6 host301 tags301_4 tags301_5 tags301_6 = 23515770805738502015059200 := by decide +kernel
theorem valueTagged301_7 : bTagged7 host301 tags301_4 tags301_5 tags301_6 = -12028799471652508684262400 := by decide +kernel
theorem valueTagged301_8 : bTagged8 host301 tags301_4 tags301_5 tags301_6 = -1798360144927280571801600 := by decide +kernel
theorem valueTagged301_9 : bTagged9 host301 tags301_4 tags301_5 tags301_6 = -6704114215866851027923200 := by decide +kernel
theorem valueTagged301_10 : bTagged10 host301 tags301_4 tags301_5 tags301_6 = 0 := by decide +kernel
theorem valueTagged301_11 : bTagged11 host301 tags301_4 tags301_5 tags301_6 = 0 := by decide +kernel
theorem valueTagged301_12 : bTagged12 host301 tags301_4 tags301_5 tags301_6 = -3408988419844507787040000 := by decide +kernel
theorem valueTagged301_13 : bTagged13 host301 tags301_4 tags301_5 tags301_6 = 0 := by decide +kernel
theorem valueTagged301_14 : bTagged14 host301 tags301_4 tags301_5 tags301_6 = 0 := by decide +kernel
theorem valueTagged301_15 : bTagged15 host301 tags301_4 tags301_5 tags301_6 = -2850678164847935038003200 := by decide +kernel
theorem valueTagged301_16 : bTagged16 host301 tags301_4 tags301_5 tags301_6 = -259547907600988768281600 := by decide +kernel
theorem valueTagged301_17 : bTagged17 host301 tags301_4 tags301_5 tags301_6 = 2204092474174885325938560 := by decide +kernel
theorem valueTagged301_18 : bTagged18 host301 tags301_4 tags301_5 tags301_6 = -2445896218628654489770560 := by decide +kernel
theorem valueTagged301_19 : bTagged19 host301 tags301_4 tags301_5 tags301_6 = -516299622339223138331520 := by decide +kernel
end Erdos23Certificate103R1H8Core
