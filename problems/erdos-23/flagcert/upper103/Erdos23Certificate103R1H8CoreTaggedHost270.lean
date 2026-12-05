import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags270_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (13, [1, 3, 7, 0]),
  (30, [0, 5, 1, 4]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (13, [2, 3, 7, 0]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [2, 0, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (12, [0, 3, 7, 4]),
  (0, [0, 3, 5, 6]),
  (1, [3, 7, 0, 5]),
  (1, [3, 7, 0, 6]),
  (3, [4, 0, 5, 6]),
  (3, [4, 0, 5, 7]),
  (1, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (11, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (1, [2, 6, 1, 4]),
  (0, [1, 2, 4, 7]),
  (12, [1, 2, 6, 5]),
  (1, [1, 5, 2, 7]),
  (1, [2, 6, 1, 7]),
  (13, [1, 5, 4, 3]),
  (1, [1, 3, 4, 6]),
  (3, [3, 1, 7, 4]),
  (3, [1, 3, 5, 6]),
  (13, [1, 3, 7, 5]),
  (3, [3, 1, 7, 6]),
  (3, [5, 1, 4, 6]),
  (3, [5, 1, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (3, [3, 2, 7, 4]),
  (3, [2, 3, 6, 5]),
  (3, [3, 2, 7, 5]),
  (13, [2, 3, 7, 6]),
  (12, [2, 4, 5, 6]),
  (1, [4, 5, 2, 7]),
  (1, [2, 6, 4, 7]),
  (1, [2, 6, 5, 7]),
  (1, [4, 5, 3, 6]),
  (12, [3, 4, 5, 7]),
  (1, [3, 7, 4, 6]),
  (1, [3, 7, 5, 6]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK270_4 : checkFootprintTags host270 4 tags270_4 = true := by decide +kernel
theorem tagLabelsOK270_4 : checkTagLabels models4 tags270_4 = true := by decide +kernel

def tags270_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (94, [3, 0, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (77, [0, 2, 6, 1, 4]),
  (11, [0, 1, 2, 4, 7]),
  (86, [1, 2, 0, 6, 5]),
  (13, [0, 1, 5, 2, 7]),
  (13, [0, 2, 6, 1, 7]),
  (94, [1, 4, 0, 5, 3]),
  (13, [0, 1, 3, 4, 6]),
  (86, [0, 3, 1, 7, 4]),
  (11, [1, 0, 3, 5, 6]),
  (77, [1, 3, 7, 0, 5]),
  (13, [1, 3, 7, 0, 6]),
  (30, [0, 5, 1, 4, 6]),
  (30, [0, 5, 1, 4, 7]),
  (3, [0, 1, 4, 6, 7]),
  (3, [1, 0, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (86, [0, 3, 2, 7, 4]),
  (11, [2, 0, 3, 6, 5]),
  (13, [2, 3, 7, 0, 5]),
  (77, [2, 3, 7, 0, 6]),
  (86, [2, 4, 0, 5, 6]),
  (13, [0, 4, 5, 2, 7]),
  (13, [0, 2, 6, 4, 7]),
  (3, [2, 0, 6, 5, 7]),
  (3, [4, 0, 5, 3, 6]),
  (76, [4, 3, 7, 0, 5]),
  (12, [0, 3, 7, 4, 6]),
  (1, [3, 7, 0, 5, 6]),
  (3, [4, 0, 5, 6, 7]),
  (86, [3, 5, 1, 4, 2]),
  (13, [2, 3, 1, 6, 4]),
  (11, [3, 1, 2, 7, 4]),
  (86, [1, 2, 3, 6, 5]),
  (77, [3, 1, 5, 2, 7]),
  (77, [3, 2, 6, 1, 7]),
  (76, [5, 2, 6, 1, 4]),
  (3, [5, 1, 4, 2, 7]),
  (1, [2, 6, 1, 4, 7]),
  (12, [1, 2, 6, 5, 7]),
  (13, [1, 5, 4, 3, 6]),
  (86, [3, 5, 1, 4, 7]),
  (3, [3, 1, 7, 4, 6]),
  (13, [1, 3, 7, 5, 6]),
  (3, [5, 1, 4, 6, 7]),
  (76, [2, 4, 5, 3, 6]),
  (76, [3, 4, 5, 2, 7]),
  (13, [2, 3, 7, 6, 4]),
  (13, [2, 3, 7, 6, 5]),
  (12, [2, 4, 5, 6, 7]),
  (12, [3, 4, 5, 7, 6])
]
theorem tagsOK270_5 : checkFootprintTags host270 5 tags270_5 = true := by decide +kernel
theorem tagLabelsOK270_5 : checkTagLabels models5 tags270_5 = true := by decide +kernel

def tags270_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (1197, [0, 2, 3, 1, 6, 4]),
  (1182, [0, 3, 1, 2, 7, 4]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (1197, [1, 3, 2, 0, 7, 5]),
  (1197, [2, 3, 1, 0, 7, 6]),
  (3298, [0, 5, 2, 6, 1, 4]),
  (94, [0, 5, 1, 4, 2, 7]),
  (77, [0, 2, 6, 1, 4, 7]),
  (86, [1, 2, 0, 6, 5, 7]),
  (94, [1, 4, 0, 5, 3, 6]),
  (3298, [1, 4, 3, 7, 0, 5]),
  (86, [0, 3, 1, 7, 4, 6]),
  (77, [1, 3, 7, 0, 5, 6]),
  (30, [0, 5, 1, 4, 6, 7]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (1196, [3, 4, 0, 2, 5, 7]),
  (1187, [2, 0, 3, 7, 4, 6]),
  (77, [2, 3, 7, 0, 6, 5]),
  (86, [2, 4, 0, 5, 6, 7]),
  (76, [4, 3, 7, 0, 5, 6]),
  (1196, [2, 5, 1, 3, 4, 6]),
  (1110, [3, 5, 1, 4, 2, 7]),
  (77, [3, 2, 6, 1, 7, 4]),
  (1187, [3, 1, 2, 6, 5, 7]),
  (76, [5, 2, 6, 1, 4, 7]),
  (86, [3, 5, 1, 4, 7, 6]),
  (1185, [2, 3, 4, 5, 7, 6])
]
theorem tagsOK270_6 : checkFootprintTags host270 6 tags270_6 = true := by decide +kernel
theorem tagLabelsOK270_6 : checkTagLabels models6 tags270_6 = true := by decide +kernel

theorem valueTagged270_0 : bTagged0 host270 tags270_4 tags270_5 tags270_6 = 852834283084800000000000 := by decide +kernel
theorem valueTagged270_1 : bTagged1 host270 tags270_4 tags270_5 tags270_6 = 0 := by decide +kernel
theorem valueTagged270_2 : bTagged2 host270 tags270_4 tags270_5 tags270_6 = 341166694656000000000000 := by decide +kernel
theorem valueTagged270_3 : bTagged3 host270 tags270_4 tags270_5 tags270_6 = 0 := by decide +kernel
theorem valueTagged270_4 : bTagged4 host270 tags270_4 tags270_5 tags270_6 = 0 := by decide +kernel
theorem valueTagged270_5 : bTagged5 host270 tags270_4 tags270_5 tags270_6 = 0 := by decide +kernel
theorem valueTagged270_6 : bTagged6 host270 tags270_4 tags270_5 tags270_6 = -10328464882067998914144000 := by decide +kernel
theorem valueTagged270_7 : bTagged7 host270 tags270_4 tags270_5 tags270_6 = -9335890401957911322892800 := by decide +kernel
theorem valueTagged270_8 : bTagged8 host270 tags270_4 tags270_5 tags270_6 = 0 := by decide +kernel
theorem valueTagged270_9 : bTagged9 host270 tags270_4 tags270_5 tags270_6 = 24542539851012742290067200 := by decide +kernel
theorem valueTagged270_10 : bTagged10 host270 tags270_4 tags270_5 tags270_6 = -908786313980154354528000 := by decide +kernel
theorem valueTagged270_11 : bTagged11 host270 tags270_4 tags270_5 tags270_6 = -9388125071279241075993600 := by decide +kernel
theorem valueTagged270_12 : bTagged12 host270 tags270_4 tags270_5 tags270_6 = 4816248679968124808102400 := by decide +kernel
theorem valueTagged270_13 : bTagged13 host270 tags270_4 tags270_5 tags270_6 = 0 := by decide +kernel
theorem valueTagged270_14 : bTagged14 host270 tags270_4 tags270_5 tags270_6 = -4169095803215167460198400 := by decide +kernel
theorem valueTagged270_15 : bTagged15 host270 tags270_4 tags270_5 tags270_6 = 2136747900152796449126400 := by decide +kernel
theorem valueTagged270_16 : bTagged16 host270 tags270_4 tags270_5 tags270_6 = 1718152482887308808582400 := by decide +kernel
theorem valueTagged270_17 : bTagged17 host270 tags270_4 tags270_5 tags270_6 = -414542245608814798268160 := by decide +kernel
theorem valueTagged270_18 : bTagged18 host270 tags270_4 tags270_5 tags270_6 = 1083392832383947758782400 := by decide +kernel
theorem valueTagged270_19 : bTagged19 host270 tags270_4 tags270_5 tags270_6 = -1004479784786687935401600 := by decide +kernel
end Erdos23Certificate103R1H8Core
