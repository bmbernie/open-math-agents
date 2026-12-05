import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags202_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (3, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (11, [0, 1, 2, 7]),
  (3, [1, 0, 3, 4]),
  (3, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (13, [0, 1, 3, 7]),
  (12, [0, 4, 5, 1]),
  (3, [0, 1, 6, 4]),
  (3, [0, 1, 7, 4]),
  (3, [0, 1, 6, 5]),
  (3, [0, 1, 7, 5]),
  (11, [0, 1, 6, 7]),
  (3, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (13, [0, 2, 3, 6]),
  (13, [0, 2, 3, 7]),
  (12, [0, 4, 5, 2]),
  (3, [0, 2, 6, 4]),
  (3, [0, 2, 7, 4]),
  (3, [0, 2, 6, 5]),
  (3, [0, 2, 7, 5]),
  (11, [0, 2, 6, 7]),
  (1, [4, 5, 0, 3]),
  (1, [0, 6, 3, 4]),
  (1, [0, 7, 3, 4]),
  (1, [0, 6, 3, 5]),
  (1, [0, 7, 3, 5]),
  (3, [0, 6, 7, 3]),
  (12, [0, 4, 5, 6]),
  (12, [0, 4, 5, 7]),
  (3, [0, 6, 7, 4]),
  (3, [0, 6, 7, 5]),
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
theorem tagsOK202_4 : checkFootprintTags host202 4 tags202_4 = true := by decide +kernel
theorem tagLabelsOK202_4 : checkTagLabels models4 tags202_4 = true := by decide +kernel

def tags202_5 : List (RootTag 8) := [
  (30, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (94, [0, 3, 1, 2, 6]),
  (94, [0, 3, 1, 2, 7]),
  (76, [0, 4, 5, 1, 2]),
  (11, [0, 1, 2, 6, 4]),
  (11, [0, 1, 2, 7, 4]),
  (11, [0, 1, 2, 6, 5]),
  (11, [0, 1, 2, 7, 5]),
  (75, [0, 1, 2, 6, 7]),
  (76, [1, 4, 5, 0, 3]),
  (13, [0, 1, 3, 6, 4]),
  (13, [0, 1, 3, 7, 4]),
  (13, [0, 1, 3, 6, 5]),
  (13, [0, 1, 3, 7, 5]),
  (77, [0, 1, 3, 6, 7]),
  (76, [0, 4, 5, 1, 6]),
  (76, [0, 4, 5, 1, 7]),
  (11, [0, 1, 6, 7, 4]),
  (11, [0, 1, 6, 7, 5]),
  (76, [2, 4, 5, 0, 3]),
  (13, [0, 2, 3, 6, 4]),
  (13, [0, 2, 3, 7, 4]),
  (13, [0, 2, 3, 6, 5]),
  (13, [0, 2, 3, 7, 5]),
  (77, [0, 2, 3, 6, 7]),
  (76, [0, 4, 5, 2, 6]),
  (76, [0, 4, 5, 2, 7]),
  (11, [0, 2, 6, 7, 4]),
  (11, [0, 2, 6, 7, 5]),
  (12, [0, 4, 5, 6, 3]),
  (12, [0, 4, 5, 7, 3]),
  (3, [0, 6, 7, 3, 4]),
  (3, [0, 6, 7, 3, 5]),
  (76, [0, 4, 5, 6, 7]),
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
theorem tagsOK202_5 : checkFootprintTags host202 5 tags202_5 = true := by decide +kernel
theorem tagLabelsOK202_5 : checkTagLabels models5 tags202_5 = true := by decide +kernel

def tags202_6 : List (RootTag 8) := [
  (3296, [0, 3, 4, 5, 1, 2]),
  (94, [0, 3, 1, 2, 6, 4]),
  (94, [0, 3, 1, 2, 7, 4]),
  (94, [0, 3, 1, 2, 6, 5]),
  (94, [0, 3, 1, 2, 7, 5]),
  (1118, [0, 3, 1, 2, 6, 7]),
  (1100, [0, 4, 5, 1, 2, 6]),
  (1100, [0, 4, 5, 1, 2, 7]),
  (75, [0, 1, 2, 6, 7, 4]),
  (75, [0, 1, 2, 6, 7, 5]),
  (1185, [0, 1, 4, 5, 3, 6]),
  (1185, [0, 1, 4, 5, 3, 7]),
  (77, [0, 1, 3, 6, 7, 4]),
  (77, [0, 1, 3, 6, 7, 5]),
  (1100, [0, 4, 5, 1, 6, 7]),
  (1185, [0, 2, 4, 5, 3, 6]),
  (1185, [0, 2, 4, 5, 3, 7]),
  (77, [0, 2, 3, 6, 7, 4]),
  (77, [0, 2, 3, 6, 7, 5]),
  (1100, [0, 4, 5, 2, 6, 7]),
  (76, [0, 4, 5, 6, 7, 3]),
  (76, [3, 4, 5, 1, 2, 6]),
  (76, [3, 4, 5, 1, 2, 7]),
  (3, [3, 1, 2, 4, 6, 7]),
  (3, [3, 1, 2, 5, 6, 7]),
  (1, [4, 5, 1, 2, 6, 7]),
  (12, [1, 4, 5, 3, 6, 7]),
  (12, [2, 4, 5, 3, 6, 7])
]
theorem tagsOK202_6 : checkFootprintTags host202 6 tags202_6 = true := by decide +kernel
theorem tagLabelsOK202_6 : checkTagLabels models6 tags202_6 = true := by decide +kernel

theorem valueTagged202_0 : bTagged0 host202 tags202_4 tags202_5 tags202_6 = -7583753211264000000000000 := by decide +kernel
theorem valueTagged202_1 : bTagged1 host202 tags202_4 tags202_5 tags202_6 = 743681163264000000000000 := by decide +kernel
theorem valueTagged202_2 : bTagged2 host202 tags202_4 tags202_5 tags202_6 = 1312476471456000000000000 := by decide +kernel
theorem valueTagged202_3 : bTagged3 host202 tags202_4 tags202_5 tags202_6 = 0 := by decide +kernel
theorem valueTagged202_4 : bTagged4 host202 tags202_4 tags202_5 tags202_6 = 0 := by decide +kernel
theorem valueTagged202_5 : bTagged5 host202 tags202_4 tags202_5 tags202_6 = 304029353096404524633600 := by decide +kernel
theorem valueTagged202_6 : bTagged6 host202 tags202_4 tags202_5 tags202_6 = 4105177892674521183187200 := by decide +kernel
theorem valueTagged202_7 : bTagged7 host202 tags202_4 tags202_5 tags202_6 = -4191260151762214961356800 := by decide +kernel
theorem valueTagged202_8 : bTagged8 host202 tags202_4 tags202_5 tags202_6 = 95539026791122899609600 := by decide +kernel
theorem valueTagged202_9 : bTagged9 host202 tags202_4 tags202_5 tags202_6 = -22572517216457344972492800 := by decide +kernel
theorem valueTagged202_10 : bTagged10 host202 tags202_4 tags202_5 tags202_6 = 0 := by decide +kernel
theorem valueTagged202_11 : bTagged11 host202 tags202_4 tags202_5 tags202_6 = 0 := by decide +kernel
theorem valueTagged202_12 : bTagged12 host202 tags202_4 tags202_5 tags202_6 = 10059669726409385925350400 := by decide +kernel
theorem valueTagged202_13 : bTagged13 host202 tags202_4 tags202_5 tags202_6 = 0 := by decide +kernel
theorem valueTagged202_14 : bTagged14 host202 tags202_4 tags202_5 tags202_6 = 104370386095233916435200 := by decide +kernel
theorem valueTagged202_15 : bTagged15 host202 tags202_4 tags202_5 tags202_6 = 18280916427115443601872000 := by decide +kernel
theorem valueTagged202_16 : bTagged16 host202 tags202_4 tags202_5 tags202_6 = 0 := by decide +kernel
theorem valueTagged202_17 : bTagged17 host202 tags202_4 tags202_5 tags202_6 = -21605331702835035841920 := by decide +kernel
theorem valueTagged202_18 : bTagged18 host202 tags202_4 tags202_5 tags202_6 = -628251187254176538552000 := by decide +kernel
theorem valueTagged202_19 : bTagged19 host202 tags202_4 tags202_5 tags202_6 = -66661065646205350364160 := by decide +kernel
end Erdos23Certificate103R1H8Core
