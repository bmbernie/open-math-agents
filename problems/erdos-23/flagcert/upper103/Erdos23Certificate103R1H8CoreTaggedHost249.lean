import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags249_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [1, 3, 5, 0]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 4, 5]),
  (13, [0, 4, 6, 1]),
  (13, [0, 4, 7, 1]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [2, 3, 5, 0]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (13, [0, 4, 7, 2]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (12, [0, 3, 5, 4]),
  (3, [4, 0, 6, 3]),
  (3, [4, 0, 7, 3]),
  (1, [3, 5, 0, 6]),
  (1, [3, 5, 0, 7]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 6, 5]),
  (3, [4, 0, 7, 5]),
  (11, [4, 0, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (11, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (1, [4, 6, 1, 2]),
  (1, [4, 7, 1, 2]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [3, 1, 5, 4]),
  (12, [1, 4, 6, 3]),
  (12, [1, 4, 7, 3]),
  (3, [3, 1, 5, 6]),
  (3, [3, 1, 5, 7]),
  (1, [1, 3, 6, 7]),
  (1, [4, 6, 1, 5]),
  (1, [4, 7, 1, 5]),
  (3, [4, 6, 7, 1]),
  (0, [1, 5, 6, 7]),
  (3, [3, 2, 5, 4]),
  (12, [2, 4, 6, 3]),
  (12, [2, 4, 7, 3]),
  (3, [3, 2, 5, 6]),
  (3, [3, 2, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [4, 6, 2, 5]),
  (1, [4, 7, 2, 5]),
  (3, [4, 6, 7, 2]),
  (0, [2, 5, 6, 7]),
  (12, [3, 4, 6, 5]),
  (12, [3, 4, 7, 5]),
  (3, [4, 6, 7, 3]),
  (1, [3, 5, 6, 7]),
  (3, [4, 6, 7, 5])
]
theorem tagsOK249_4 : checkFootprintTags host249 4 tags249_4 = true := by decide +kernel
theorem tagLabelsOK249_4 : checkTagLabels models4 tags249_4 = true := by decide +kernel

def tags249_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [3, 0, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (11, [0, 1, 2, 4, 5]),
  (77, [0, 4, 6, 1, 2]),
  (77, [0, 4, 7, 1, 2]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (86, [0, 3, 1, 5, 4]),
  (86, [1, 4, 0, 6, 3]),
  (86, [1, 4, 0, 7, 3]),
  (13, [1, 3, 5, 0, 6]),
  (13, [1, 3, 5, 0, 7]),
  (3, [1, 0, 3, 6, 7]),
  (13, [0, 4, 6, 1, 5]),
  (13, [0, 4, 7, 1, 5]),
  (77, [4, 0, 1, 6, 7]),
  (1, [0, 1, 5, 6, 7]),
  (86, [0, 3, 2, 5, 4]),
  (86, [2, 4, 0, 6, 3]),
  (86, [2, 4, 0, 7, 3]),
  (13, [2, 3, 5, 0, 6]),
  (13, [2, 3, 5, 0, 7]),
  (3, [2, 0, 3, 6, 7]),
  (13, [0, 4, 6, 2, 5]),
  (13, [0, 4, 7, 2, 5]),
  (77, [4, 0, 2, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (76, [4, 3, 5, 0, 6]),
  (76, [4, 3, 5, 0, 7]),
  (11, [4, 0, 6, 7, 3]),
  (1, [3, 5, 0, 6, 7]),
  (11, [4, 0, 6, 7, 5]),
  (11, [3, 1, 2, 5, 4]),
  (76, [3, 4, 6, 1, 2]),
  (76, [3, 4, 7, 1, 2]),
  (11, [3, 1, 2, 5, 6]),
  (11, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (1, [4, 6, 1, 2, 5]),
  (1, [4, 7, 1, 2, 5]),
  (3, [4, 6, 7, 1, 2]),
  (0, [1, 2, 5, 6, 7]),
  (76, [3, 4, 6, 1, 5]),
  (76, [3, 4, 7, 1, 5]),
  (76, [4, 1, 3, 6, 7]),
  (3, [3, 1, 5, 6, 7]),
  (3, [4, 6, 7, 1, 5]),
  (76, [3, 4, 6, 2, 5]),
  (76, [3, 4, 7, 2, 5]),
  (76, [4, 2, 3, 6, 7]),
  (3, [3, 2, 5, 6, 7]),
  (3, [4, 6, 7, 2, 5]),
  (76, [4, 3, 5, 6, 7])
]
theorem tagsOK249_5 : checkFootprintTags host249 5 tags249_5 = true := by decide +kernel
theorem tagLabelsOK249_5 : checkTagLabels models5 tags249_5 = true := by decide +kernel

def tags249_6 : List (RootTag 8) := [
  (1182, [0, 3, 1, 2, 5, 4]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (3298, [0, 3, 4, 7, 1, 2]),
  (94, [3, 0, 1, 2, 5, 6]),
  (94, [3, 0, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (77, [0, 4, 6, 1, 2, 5]),
  (77, [0, 4, 7, 1, 2, 5]),
  (1109, [0, 4, 6, 7, 1, 2]),
  (3, [0, 1, 2, 5, 6, 7]),
  (1196, [3, 4, 0, 1, 6, 5]),
  (1196, [3, 4, 0, 1, 7, 5]),
  (1110, [4, 1, 0, 3, 6, 7]),
  (13, [1, 3, 5, 0, 6, 7]),
  (77, [4, 0, 1, 6, 7, 5]),
  (1196, [3, 4, 0, 2, 6, 5]),
  (1196, [3, 4, 0, 2, 7, 5]),
  (1110, [4, 2, 0, 3, 6, 7]),
  (13, [2, 3, 5, 0, 6, 7]),
  (77, [4, 0, 2, 6, 7, 5]),
  (1100, [4, 3, 5, 0, 6, 7]),
  (1100, [3, 4, 6, 1, 2, 5]),
  (1100, [3, 4, 7, 1, 2, 5]),
  (1108, [3, 4, 6, 7, 1, 2]),
  (11, [3, 1, 2, 5, 6, 7]),
  (3, [4, 6, 7, 1, 2, 5]),
  (1108, [3, 4, 6, 7, 1, 5]),
  (1108, [3, 4, 6, 7, 2, 5])
]
theorem tagsOK249_6 : checkFootprintTags host249 6 tags249_6 = true := by decide +kernel
theorem tagLabelsOK249_6 : checkTagLabels models6 tags249_6 = true := by decide +kernel

theorem valueTagged249_0 : bTagged0 host249 tags249_4 tags249_5 tags249_6 = -4533753203251200000000000 := by decide +kernel
theorem valueTagged249_1 : bTagged1 host249 tags249_4 tags249_5 tags249_6 = -46205042688000000000000 := by decide +kernel
theorem valueTagged249_2 : bTagged2 host249 tags249_4 tags249_5 tags249_6 = 1364288889600000000000000 := by decide +kernel
theorem valueTagged249_3 : bTagged3 host249 tags249_4 tags249_5 tags249_6 = 0 := by decide +kernel
theorem valueTagged249_4 : bTagged4 host249 tags249_4 tags249_5 tags249_6 = 0 := by decide +kernel
theorem valueTagged249_5 : bTagged5 host249 tags249_4 tags249_5 tags249_6 = 2687173108458724958016000 := by decide +kernel
theorem valueTagged249_6 : bTagged6 host249 tags249_4 tags249_5 tags249_6 = -12448006765953712734988800 := by decide +kernel
theorem valueTagged249_7 : bTagged7 host249 tags249_4 tags249_5 tags249_6 = 16310927478749622103008000 := by decide +kernel
theorem valueTagged249_8 : bTagged8 host249 tags249_4 tags249_5 tags249_6 = -2011933038560161959446400 := by decide +kernel
theorem valueTagged249_9 : bTagged9 host249 tags249_4 tags249_5 tags249_6 = 194542576710757722316800 := by decide +kernel
theorem valueTagged249_10 : bTagged10 host249 tags249_4 tags249_5 tags249_6 = 5045091360329182086835200 := by decide +kernel
theorem valueTagged249_11 : bTagged11 host249 tags249_4 tags249_5 tags249_6 = 0 := by decide +kernel
theorem valueTagged249_12 : bTagged12 host249 tags249_4 tags249_5 tags249_6 = -6083640470469574752422400 := by decide +kernel
theorem valueTagged249_13 : bTagged13 host249 tags249_4 tags249_5 tags249_6 = 0 := by decide +kernel
theorem valueTagged249_14 : bTagged14 host249 tags249_4 tags249_5 tags249_6 = 0 := by decide +kernel
theorem valueTagged249_15 : bTagged15 host249 tags249_4 tags249_5 tags249_6 = -4621040005725349283347200 := by decide +kernel
theorem valueTagged249_16 : bTagged16 host249 tags249_4 tags249_5 tags249_6 = -3266812615351551302246400 := by decide +kernel
theorem valueTagged249_17 : bTagged17 host249 tags249_4 tags249_5 tags249_6 = 439408303636241168296320 := by decide +kernel
theorem valueTagged249_18 : bTagged18 host249 tags249_4 tags249_5 tags249_6 = 1264704223186904858214720 := by decide +kernel
theorem valueTagged249_19 : bTagged19 host249 tags249_4 tags249_5 tags249_6 = -465849525060059439088320 := by decide +kernel
end Erdos23Certificate103R1H8Core
