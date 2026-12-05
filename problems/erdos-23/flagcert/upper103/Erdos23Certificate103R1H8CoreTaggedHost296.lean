import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags296_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 4, 5]),
  (3, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (12, [0, 5, 6, 1]),
  (12, [0, 5, 7, 1]),
  (1, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (12, [0, 5, 6, 2]),
  (12, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (1, [5, 6, 0, 3]),
  (1, [5, 7, 0, 3]),
  (0, [0, 3, 6, 7]),
  (1, [5, 6, 0, 4]),
  (1, [5, 7, 0, 4]),
  (0, [0, 4, 6, 7]),
  (3, [5, 6, 7, 0]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [4, 1, 2, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (1, [5, 6, 1, 2]),
  (1, [5, 7, 1, 2]),
  (0, [1, 2, 6, 7]),
  (3, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (12, [1, 5, 6, 3]),
  (12, [1, 5, 7, 3]),
  (1, [1, 3, 6, 7]),
  (12, [1, 5, 6, 4]),
  (12, [1, 5, 7, 4]),
  (1, [1, 4, 6, 7]),
  (3, [5, 6, 7, 1]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (12, [2, 5, 6, 3]),
  (12, [2, 5, 7, 3]),
  (1, [2, 3, 6, 7]),
  (12, [2, 5, 6, 4]),
  (12, [2, 5, 7, 4]),
  (1, [2, 4, 6, 7]),
  (3, [5, 6, 7, 2]),
  (1, [5, 6, 3, 4]),
  (1, [5, 7, 3, 4]),
  (0, [3, 4, 6, 7]),
  (3, [5, 6, 7, 3]),
  (3, [5, 6, 7, 4])
]
theorem tagsOK296_4 : checkFootprintTags host296 4 tags296_4 = true := by decide +kernel
theorem tagLabelsOK296_4 : checkTagLabels models4 tags296_4 = true := by decide +kernel

def tags296_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (30, [0, 4, 1, 2, 5]),
  (30, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (76, [0, 5, 6, 1, 2]),
  (76, [0, 5, 7, 1, 2]),
  (3, [0, 1, 2, 6, 7]),
  (11, [1, 0, 3, 4, 5]),
  (11, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (76, [1, 5, 6, 0, 3]),
  (76, [1, 5, 7, 0, 3]),
  (3, [1, 0, 3, 6, 7]),
  (76, [1, 5, 6, 0, 4]),
  (76, [1, 5, 7, 0, 4]),
  (3, [1, 0, 4, 6, 7]),
  (76, [5, 0, 1, 6, 7]),
  (11, [2, 0, 3, 4, 5]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (76, [2, 5, 6, 0, 3]),
  (76, [2, 5, 7, 0, 3]),
  (3, [2, 0, 3, 6, 7]),
  (76, [2, 5, 6, 0, 4]),
  (76, [2, 5, 7, 0, 4]),
  (3, [2, 0, 4, 6, 7]),
  (76, [5, 0, 2, 6, 7]),
  (1, [5, 6, 0, 3, 4]),
  (1, [5, 7, 0, 3, 4]),
  (0, [0, 3, 4, 6, 7]),
  (3, [5, 6, 7, 0, 3]),
  (3, [5, 6, 7, 0, 4]),
  (30, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (76, [3, 5, 6, 1, 2]),
  (76, [3, 5, 7, 1, 2]),
  (3, [3, 1, 2, 6, 7]),
  (76, [4, 5, 6, 1, 2]),
  (76, [4, 5, 7, 1, 2]),
  (3, [4, 1, 2, 6, 7]),
  (3, [5, 6, 7, 1, 2]),
  (76, [1, 5, 6, 3, 4]),
  (76, [1, 5, 7, 3, 4]),
  (3, [1, 3, 4, 6, 7]),
  (76, [5, 1, 3, 6, 7]),
  (76, [5, 1, 4, 6, 7]),
  (76, [2, 5, 6, 3, 4]),
  (76, [2, 5, 7, 3, 4]),
  (3, [2, 3, 4, 6, 7]),
  (76, [5, 2, 3, 6, 7]),
  (76, [5, 2, 4, 6, 7]),
  (3, [5, 6, 7, 3, 4])
]
theorem tagsOK296_5 : checkFootprintTags host296 5 tags296_5 = true := by decide +kernel
theorem tagLabelsOK296_5 : checkTagLabels models5 tags296_5 = true := by decide +kernel

def tags296_6 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4, 5]),
  (222, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (3296, [0, 3, 5, 6, 1, 2]),
  (3296, [0, 3, 5, 7, 1, 2]),
  (30, [0, 3, 1, 2, 6, 7]),
  (3296, [0, 4, 5, 6, 1, 2]),
  (3296, [0, 4, 5, 7, 1, 2]),
  (30, [0, 4, 1, 2, 6, 7]),
  (1108, [0, 5, 6, 7, 1, 2]),
  (1100, [1, 5, 6, 0, 3, 4]),
  (1100, [1, 5, 7, 0, 3, 4]),
  (11, [1, 0, 3, 4, 6, 7]),
  (1108, [1, 5, 6, 7, 0, 3]),
  (1108, [1, 5, 6, 7, 0, 4]),
  (1100, [2, 5, 6, 0, 3, 4]),
  (1100, [2, 5, 7, 0, 3, 4]),
  (11, [2, 0, 3, 4, 6, 7]),
  (1108, [2, 5, 6, 7, 0, 3]),
  (1108, [2, 5, 6, 7, 0, 4]),
  (3, [5, 6, 7, 0, 3, 4]),
  (3296, [1, 2, 5, 6, 3, 4]),
  (3296, [1, 2, 5, 7, 3, 4]),
  (30, [1, 2, 3, 4, 6, 7]),
  (1108, [3, 5, 6, 7, 1, 2]),
  (1108, [4, 5, 6, 7, 1, 2]),
  (1108, [1, 5, 6, 7, 3, 4]),
  (1108, [2, 5, 6, 7, 3, 4])
]
theorem tagsOK296_6 : checkFootprintTags host296 6 tags296_6 = true := by decide +kernel
theorem tagLabelsOK296_6 : checkTagLabels models6 tags296_6 = true := by decide +kernel

theorem valueTagged296_0 : bTagged0 host296 tags296_4 tags296_5 tags296_6 = -5244148997452800000000000 := by decide +kernel
theorem valueTagged296_1 : bTagged1 host296 tags296_4 tags296_5 tags296_6 = 327835779072000000000000 := by decide +kernel
theorem valueTagged296_2 : bTagged2 host296 tags296_4 tags296_5 tags296_6 = 1169390476800000000000000 := by decide +kernel
theorem valueTagged296_3 : bTagged3 host296 tags296_4 tags296_5 tags296_6 = -448383812592339319920000 := by decide +kernel
theorem valueTagged296_4 : bTagged4 host296 tags296_4 tags296_5 tags296_6 = 0 := by decide +kernel
theorem valueTagged296_5 : bTagged5 host296 tags296_4 tags296_5 tags296_6 = -4747921700556527424806400 := by decide +kernel
theorem valueTagged296_6 : bTagged6 host296 tags296_4 tags296_5 tags296_6 = 0 := by decide +kernel
theorem valueTagged296_7 : bTagged7 host296 tags296_4 tags296_5 tags296_6 = 0 := by decide +kernel
theorem valueTagged296_8 : bTagged8 host296 tags296_4 tags296_5 tags296_6 = 26435864179258715432736000 := by decide +kernel
theorem valueTagged296_9 : bTagged9 host296 tags296_4 tags296_5 tags296_6 = 0 := by decide +kernel
theorem valueTagged296_10 : bTagged10 host296 tags296_4 tags296_5 tags296_6 = 7148155752868367009030400 := by decide +kernel
theorem valueTagged296_11 : bTagged11 host296 tags296_4 tags296_5 tags296_6 = 0 := by decide +kernel
theorem valueTagged296_12 : bTagged12 host296 tags296_4 tags296_5 tags296_6 = -39836344033073999954880000 := by decide +kernel
theorem valueTagged296_13 : bTagged13 host296 tags296_4 tags296_5 tags296_6 = 0 := by decide +kernel
theorem valueTagged296_14 : bTagged14 host296 tags296_4 tags296_5 tags296_6 = 0 := by decide +kernel
theorem valueTagged296_15 : bTagged15 host296 tags296_4 tags296_5 tags296_6 = -8547414251462486652412800 := by decide +kernel
theorem valueTagged296_16 : bTagged16 host296 tags296_4 tags296_5 tags296_6 = 0 := by decide +kernel
theorem valueTagged296_17 : bTagged17 host296 tags296_4 tags296_5 tags296_6 = 23563914069434255278080 := by decide +kernel
theorem valueTagged296_18 : bTagged18 host296 tags296_4 tags296_5 tags296_6 = 762398025119222382144000 := by decide +kernel
theorem valueTagged296_19 : bTagged19 host296 tags296_4 tags296_5 tags296_6 = 670390776909160126905600 := by decide +kernel
end Erdos23Certificate103R1H8Core
