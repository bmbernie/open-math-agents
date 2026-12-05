import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags237_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (13, [0, 1, 7, 2]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (11, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (13, [0, 4, 6, 1]),
  (30, [0, 7, 1, 4]),
  (13, [0, 5, 6, 1]),
  (13, [0, 1, 7, 5]),
  (3, [1, 0, 7, 6]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (13, [0, 4, 7, 2]),
  (13, [0, 5, 6, 2]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (3, [4, 0, 6, 3]),
  (3, [4, 0, 7, 3]),
  (3, [5, 0, 6, 3]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (30, [0, 6, 4, 5]),
  (13, [0, 4, 7, 5]),
  (11, [4, 0, 6, 7]),
  (3, [5, 0, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (13, [1, 3, 2, 7]),
  (0, [1, 2, 4, 5]),
  (1, [4, 6, 1, 2]),
  (3, [7, 1, 4, 2]),
  (1, [5, 6, 1, 2]),
  (1, [1, 7, 2, 5]),
  (1, [1, 7, 2, 6]),
  (1, [1, 3, 4, 5]),
  (12, [1, 4, 6, 3]),
  (13, [1, 7, 4, 3]),
  (12, [1, 5, 6, 3]),
  (3, [1, 3, 7, 5]),
  (3, [1, 3, 7, 6]),
  (3, [6, 4, 5, 1]),
  (3, [7, 1, 4, 5]),
  (13, [4, 7, 1, 6]),
  (12, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (12, [2, 4, 6, 3]),
  (12, [2, 4, 7, 3]),
  (12, [2, 5, 6, 3]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (3, [6, 4, 5, 2]),
  (1, [4, 7, 2, 5]),
  (3, [4, 6, 7, 2]),
  (1, [5, 6, 2, 7]),
  (3, [6, 4, 5, 3]),
  (1, [4, 7, 3, 5]),
  (3, [4, 6, 7, 3]),
  (1, [5, 6, 3, 7]),
  (13, [4, 6, 5, 7])
]
theorem tagsOK237_4 : checkFootprintTags host237 4 tags237_4 = true := by decide +kernel
theorem tagLabelsOK237_4 : checkTagLabels models4 tags237_4 = true := by decide +kernel

def tags237_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (94, [1, 2, 0, 3, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 4, 6, 1, 2]),
  (94, [0, 7, 1, 4, 2]),
  (77, [0, 5, 6, 1, 2]),
  (77, [0, 1, 7, 2, 5]),
  (13, [0, 1, 7, 2, 6]),
  (77, [0, 1, 3, 4, 5]),
  (86, [1, 4, 0, 6, 3]),
  (94, [1, 4, 0, 7, 3]),
  (86, [1, 5, 0, 6, 3]),
  (77, [1, 0, 5, 3, 7]),
  (11, [1, 0, 3, 7, 6]),
  (94, [0, 6, 4, 5, 1]),
  (94, [0, 7, 1, 4, 5]),
  (94, [4, 1, 0, 7, 6]),
  (86, [1, 5, 0, 6, 7]),
  (77, [0, 2, 3, 4, 5]),
  (86, [2, 4, 0, 6, 3]),
  (86, [2, 4, 0, 7, 3]),
  (86, [2, 5, 0, 6, 3]),
  (13, [0, 2, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (94, [0, 6, 4, 5, 2]),
  (77, [0, 4, 7, 2, 5]),
  (77, [4, 0, 2, 6, 7]),
  (13, [0, 5, 6, 2, 7]),
  (30, [0, 6, 4, 5, 3]),
  (13, [0, 4, 7, 5, 3]),
  (11, [4, 0, 6, 7, 3]),
  (3, [5, 0, 6, 3, 7]),
  (94, [4, 5, 0, 6, 7]),
  (3, [3, 1, 2, 4, 5]),
  (76, [3, 4, 6, 1, 2]),
  (86, [3, 7, 1, 4, 2]),
  (76, [3, 5, 6, 1, 2]),
  (13, [1, 3, 2, 7, 5]),
  (13, [1, 3, 2, 7, 6]),
  (3, [6, 4, 5, 1, 2]),
  (3, [7, 1, 4, 2, 5]),
  (13, [4, 7, 1, 6, 2]),
  (12, [1, 5, 6, 7, 2]),
  (76, [6, 1, 3, 4, 5]),
  (13, [1, 7, 4, 3, 5]),
  (86, [1, 4, 7, 6, 3]),
  (76, [1, 5, 6, 3, 7]),
  (86, [6, 7, 4, 1, 5]),
  (76, [6, 2, 3, 4, 5]),
  (12, [2, 4, 7, 3, 5]),
  (76, [4, 2, 3, 6, 7]),
  (12, [2, 5, 6, 3, 7]),
  (13, [4, 6, 5, 7, 2]),
  (13, [4, 6, 5, 7, 3])
]
theorem tagsOK237_5 : checkFootprintTags host237 5 tags237_5 = true := by decide +kernel
theorem tagLabelsOK237_5 : checkTagLabels models5 tags237_5 = true := by decide +kernel

def tags237_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (3448, [0, 3, 7, 1, 4, 2]),
  (3298, [0, 3, 5, 6, 1, 2]),
  (1197, [0, 1, 3, 2, 7, 5]),
  (94, [1, 2, 0, 3, 7, 6]),
  (1118, [0, 6, 4, 5, 1, 2]),
  (1118, [0, 7, 1, 4, 2, 5]),
  (1197, [0, 4, 7, 1, 6, 2]),
  (1187, [0, 1, 5, 6, 7, 2]),
  (3298, [0, 6, 1, 3, 4, 5]),
  (1197, [0, 1, 7, 4, 3, 5]),
  (1182, [1, 4, 0, 7, 6, 3]),
  (1110, [1, 5, 0, 6, 3, 7]),
  (3448, [0, 6, 7, 4, 1, 5]),
  (3298, [0, 6, 2, 3, 4, 5]),
  (1187, [0, 2, 4, 7, 3, 5]),
  (1110, [4, 2, 0, 3, 6, 7]),
  (86, [2, 5, 0, 6, 3, 7]),
  (1197, [0, 4, 6, 5, 7, 2]),
  (94, [4, 5, 0, 6, 7, 3]),
  (1108, [3, 6, 4, 5, 1, 2]),
  (86, [3, 7, 1, 4, 2, 5]),
  (1196, [3, 4, 7, 1, 6, 2]),
  (1185, [1, 3, 5, 6, 2, 7]),
  (86, [6, 7, 4, 1, 5, 2]),
  (1196, [1, 6, 4, 7, 5, 3]),
  (1185, [4, 6, 2, 3, 5, 7])
]
theorem tagsOK237_6 : checkFootprintTags host237 6 tags237_6 = true := by decide +kernel
theorem tagLabelsOK237_6 : checkTagLabels models6 tags237_6 = true := by decide +kernel

theorem valueTagged237_0 : bTagged0 host237 tags237_4 tags237_5 tags237_6 = 1851052177382400000000000 := by decide +kernel
theorem valueTagged237_1 : bTagged1 host237 tags237_4 tags237_5 tags237_6 = 0 := by decide +kernel
theorem valueTagged237_2 : bTagged2 host237 tags237_4 tags237_5 tags237_6 = -487971243456000000000000 := by decide +kernel
theorem valueTagged237_3 : bTagged3 host237 tags237_4 tags237_5 tags237_6 = 0 := by decide +kernel
theorem valueTagged237_4 : bTagged4 host237 tags237_4 tags237_5 tags237_6 = 0 := by decide +kernel
theorem valueTagged237_5 : bTagged5 host237 tags237_4 tags237_5 tags237_6 = 0 := by decide +kernel
theorem valueTagged237_6 : bTagged6 host237 tags237_4 tags237_5 tags237_6 = 0 := by decide +kernel
theorem valueTagged237_7 : bTagged7 host237 tags237_4 tags237_5 tags237_6 = 11999807785865015023680000 := by decide +kernel
theorem valueTagged237_8 : bTagged8 host237 tags237_4 tags237_5 tags237_6 = -1976293076121633540499200 := by decide +kernel
theorem valueTagged237_9 : bTagged9 host237 tags237_4 tags237_5 tags237_6 = -19367290112632065088732800 := by decide +kernel
theorem valueTagged237_10 : bTagged10 host237 tags237_4 tags237_5 tags237_6 = 7894075197907829505657600 := by decide +kernel
theorem valueTagged237_11 : bTagged11 host237 tags237_4 tags237_5 tags237_6 = -6649602077657200019212800 := by decide +kernel
theorem valueTagged237_12 : bTagged12 host237 tags237_4 tags237_5 tags237_6 = 1790510265264967348032000 := by decide +kernel
theorem valueTagged237_13 : bTagged13 host237 tags237_4 tags237_5 tags237_6 = 0 := by decide +kernel
theorem valueTagged237_14 : bTagged14 host237 tags237_4 tags237_5 tags237_6 = 2985438395393451350438400 := by decide +kernel
theorem valueTagged237_15 : bTagged15 host237 tags237_4 tags237_5 tags237_6 = 0 := by decide +kernel
theorem valueTagged237_16 : bTagged16 host237 tags237_4 tags237_5 tags237_6 = 1680889934753958278995200 := by decide +kernel
theorem valueTagged237_17 : bTagged17 host237 tags237_4 tags237_5 tags237_6 = 273760516033781611463040 := by decide +kernel
theorem valueTagged237_18 : bTagged18 host237 tags237_4 tags237_5 tags237_6 = -153235742750466662259360 := by decide +kernel
theorem valueTagged237_19 : bTagged19 host237 tags237_4 tags237_5 tags237_6 = 100630881435780386087040 := by decide +kernel
end Erdos23Certificate103R1H8Core
