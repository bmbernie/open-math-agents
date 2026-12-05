import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags201_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (3, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (3, [1, 0, 3, 4]),
  (3, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (3, [1, 0, 3, 7]),
  (12, [0, 4, 5, 1]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (3, [0, 1, 6, 5]),
  (1, [0, 1, 5, 7]),
  (3, [0, 1, 6, 7]),
  (3, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (13, [0, 2, 3, 6]),
  (3, [2, 0, 3, 7]),
  (12, [0, 4, 5, 2]),
  (3, [0, 2, 6, 4]),
  (1, [0, 2, 4, 7]),
  (3, [0, 2, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (1, [4, 5, 0, 3]),
  (1, [0, 6, 3, 4]),
  (0, [0, 3, 4, 7]),
  (1, [0, 6, 3, 5]),
  (0, [0, 3, 5, 7]),
  (1, [0, 6, 3, 7]),
  (12, [0, 4, 5, 6]),
  (1, [4, 5, 0, 7]),
  (1, [0, 6, 4, 7]),
  (1, [0, 6, 5, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [4, 5, 1, 2]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (12, [1, 4, 5, 3]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (1, [4, 5, 1, 6]),
  (1, [4, 5, 1, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [4, 5, 2, 6]),
  (1, [4, 5, 2, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK201_4 : checkFootprintTags host201 4 tags201_4 = true := by decide +kernel
theorem tagLabelsOK201_4 : checkTagLabels models4 tags201_4 = true := by decide +kernel

def tags201_5 : List (RootTag 8) := [
  (30, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (94, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (76, [0, 4, 5, 1, 2]),
  (11, [0, 1, 2, 6, 4]),
  (3, [0, 1, 2, 4, 7]),
  (11, [0, 1, 2, 6, 5]),
  (3, [0, 1, 2, 5, 7]),
  (11, [0, 1, 2, 6, 7]),
  (76, [1, 4, 5, 0, 3]),
  (13, [0, 1, 3, 6, 4]),
  (3, [1, 0, 3, 4, 7]),
  (13, [0, 1, 3, 6, 5]),
  (3, [1, 0, 3, 5, 7]),
  (13, [0, 1, 3, 6, 7]),
  (76, [0, 4, 5, 1, 6]),
  (12, [0, 4, 5, 1, 7]),
  (3, [0, 1, 6, 4, 7]),
  (3, [0, 1, 6, 5, 7]),
  (76, [2, 4, 5, 0, 3]),
  (13, [0, 2, 3, 6, 4]),
  (3, [2, 0, 3, 4, 7]),
  (13, [0, 2, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (13, [0, 2, 3, 6, 7]),
  (76, [0, 4, 5, 2, 6]),
  (12, [0, 4, 5, 2, 7]),
  (3, [0, 2, 6, 4, 7]),
  (3, [0, 2, 6, 5, 7]),
  (12, [0, 4, 5, 6, 3]),
  (1, [4, 5, 0, 3, 7]),
  (1, [0, 6, 3, 4, 7]),
  (1, [0, 6, 3, 5, 7]),
  (12, [0, 4, 5, 6, 7]),
  (76, [3, 4, 5, 1, 2]),
  (3, [3, 1, 2, 4, 6]),
  (3, [3, 1, 2, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (1, [4, 5, 1, 2, 6]),
  (1, [4, 5, 1, 2, 7]),
  (0, [1, 2, 4, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (12, [1, 4, 5, 3, 6]),
  (12, [1, 4, 5, 3, 7]),
  (1, [1, 3, 4, 6, 7]),
  (1, [1, 3, 5, 6, 7]),
  (1, [4, 5, 1, 6, 7]),
  (12, [2, 4, 5, 3, 6]),
  (12, [2, 4, 5, 3, 7]),
  (1, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [4, 5, 2, 6, 7]),
  (1, [4, 5, 3, 6, 7])
]
theorem tagsOK201_5 : checkFootprintTags host201 5 tags201_5 = true := by decide +kernel
theorem tagLabelsOK201_5 : checkTagLabels models5 tags201_5 = true := by decide +kernel

def tags201_6 : List (RootTag 8) := [
  (3296, [0, 3, 4, 5, 1, 2]),
  (94, [0, 3, 1, 2, 6, 4]),
  (30, [0, 3, 1, 2, 4, 7]),
  (94, [0, 3, 1, 2, 6, 5]),
  (30, [0, 3, 1, 2, 5, 7]),
  (94, [0, 3, 1, 2, 6, 7]),
  (1100, [0, 4, 5, 1, 2, 6]),
  (76, [0, 4, 5, 1, 2, 7]),
  (11, [0, 1, 2, 6, 4, 7]),
  (11, [0, 1, 2, 6, 5, 7]),
  (1185, [0, 1, 4, 5, 3, 6]),
  (76, [1, 4, 5, 0, 3, 7]),
  (13, [0, 1, 3, 6, 4, 7]),
  (13, [0, 1, 3, 6, 5, 7]),
  (76, [0, 4, 5, 1, 6, 7]),
  (1185, [0, 2, 4, 5, 3, 6]),
  (76, [2, 4, 5, 0, 3, 7]),
  (13, [0, 2, 3, 6, 4, 7]),
  (13, [0, 2, 3, 6, 5, 7]),
  (76, [0, 4, 5, 2, 6, 7]),
  (12, [0, 4, 5, 6, 3, 7]),
  (76, [3, 4, 5, 1, 2, 6]),
  (76, [3, 4, 5, 1, 2, 7]),
  (3, [3, 1, 2, 4, 6, 7]),
  (3, [3, 1, 2, 5, 6, 7]),
  (1, [4, 5, 1, 2, 6, 7]),
  (12, [1, 4, 5, 3, 6, 7]),
  (12, [2, 4, 5, 3, 6, 7])
]
theorem tagsOK201_6 : checkFootprintTags host201 6 tags201_6 = true := by decide +kernel
theorem tagLabelsOK201_6 : checkTagLabels models6 tags201_6 = true := by decide +kernel

theorem valueTagged201_0 : bTagged0 host201 tags201_4 tags201_5 tags201_6 = -16625289908505600000000000 := by decide +kernel
theorem valueTagged201_1 : bTagged1 host201 tags201_4 tags201_5 tags201_6 = 831690768384000000000000 := by decide +kernel
theorem valueTagged201_2 : bTagged2 host201 tags201_4 tags201_5 tags201_6 = 1447416919872000000000000 := by decide +kernel
theorem valueTagged201_3 : bTagged3 host201 tags201_4 tags201_5 tags201_6 = 0 := by decide +kernel
theorem valueTagged201_4 : bTagged4 host201 tags201_4 tags201_5 tags201_6 = 0 := by decide +kernel
theorem valueTagged201_5 : bTagged5 host201 tags201_4 tags201_5 tags201_6 = -3384208190943073639891200 := by decide +kernel
theorem valueTagged201_6 : bTagged6 host201 tags201_4 tags201_5 tags201_6 = -3920490712994235897254400 := by decide +kernel
theorem valueTagged201_7 : bTagged7 host201 tags201_4 tags201_5 tags201_6 = 12016369691260206526137600 := by decide +kernel
theorem valueTagged201_8 : bTagged8 host201 tags201_4 tags201_5 tags201_6 = 0 := by decide +kernel
theorem valueTagged201_9 : bTagged9 host201 tags201_4 tags201_5 tags201_6 = -5631449122825409913696000 := by decide +kernel
theorem valueTagged201_10 : bTagged10 host201 tags201_4 tags201_5 tags201_6 = 0 := by decide +kernel
theorem valueTagged201_11 : bTagged11 host201 tags201_4 tags201_5 tags201_6 = 0 := by decide +kernel
theorem valueTagged201_12 : bTagged12 host201 tags201_4 tags201_5 tags201_6 = 9216286332992193260620800 := by decide +kernel
theorem valueTagged201_13 : bTagged13 host201 tags201_4 tags201_5 tags201_6 = 0 := by decide +kernel
theorem valueTagged201_14 : bTagged14 host201 tags201_4 tags201_5 tags201_6 = 354275410025585301096000 := by decide +kernel
theorem valueTagged201_15 : bTagged15 host201 tags201_4 tags201_5 tags201_6 = 2162868519866140319356800 := by decide +kernel
theorem valueTagged201_16 : bTagged16 host201 tags201_4 tags201_5 tags201_6 = 0 := by decide +kernel
theorem valueTagged201_17 : bTagged17 host201 tags201_4 tags201_5 tags201_6 = 372524138786411669544960 := by decide +kernel
theorem valueTagged201_18 : bTagged18 host201 tags201_4 tags201_5 tags201_6 = 1849529552965525971835200 := by decide +kernel
theorem valueTagged201_19 : bTagged19 host201 tags201_4 tags201_5 tags201_6 = 1252228775607163742680320 := by decide +kernel
end Erdos23Certificate103R1H8Core
