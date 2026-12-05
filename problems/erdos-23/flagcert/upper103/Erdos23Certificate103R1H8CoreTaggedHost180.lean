import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags180_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (12, [0, 4, 7, 1]),
  (13, [0, 1, 5, 6]),
  (13, [1, 5, 7, 0]),
  (3, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (13, [0, 6, 3, 2]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (13, [2, 4, 7, 0]),
  (13, [0, 2, 5, 6]),
  (13, [2, 5, 7, 0]),
  (3, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (13, [3, 6, 0, 4]),
  (3, [4, 3, 7, 0]),
  (3, [6, 0, 3, 5]),
  (1, [5, 7, 0, 3]),
  (3, [6, 0, 3, 7]),
  (1, [0, 6, 4, 5]),
  (3, [7, 4, 5, 0]),
  (12, [0, 4, 7, 6]),
  (12, [0, 5, 7, 6]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [3, 1, 6, 2]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (3, [4, 2, 7, 1]),
  (3, [5, 1, 2, 6]),
  (11, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (13, [3, 4, 7, 1]),
  (13, [1, 3, 6, 5]),
  (13, [1, 5, 7, 3]),
  (3, [3, 1, 6, 7]),
  (1, [1, 5, 4, 6]),
  (13, [5, 7, 4, 1]),
  (1, [4, 7, 1, 6]),
  (3, [5, 1, 7, 6]),
  (13, [2, 4, 3, 5]),
  (13, [3, 4, 2, 6]),
  (11, [4, 2, 3, 7]),
  (12, [2, 3, 6, 5]),
  (3, [5, 2, 7, 3]),
  (1, [3, 6, 2, 7]),
  (3, [2, 4, 5, 6]),
  (30, [2, 7, 4, 5]),
  (3, [4, 2, 7, 6]),
  (3, [5, 2, 7, 6]),
  (3, [3, 4, 6, 5]),
  (13, [4, 7, 5, 3]),
  (13, [3, 4, 7, 6]),
  (12, [3, 5, 7, 6]),
  (3, [7, 4, 5, 6])
]
theorem tagsOK180_4 : checkFootprintTags host180 4 tags180_4 = true := by decide +kernel
theorem tagLabelsOK180_4 : checkTagLabels models4 tags180_4 = true := by decide +kernel

def tags180_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [0, 3, 1, 6, 2]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (86, [0, 4, 2, 7, 1]),
  (94, [0, 5, 1, 2, 6]),
  (94, [5, 0, 1, 2, 7]),
  (11, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (94, [3, 0, 1, 6, 4]),
  (86, [1, 4, 3, 7, 0]),
  (94, [1, 6, 0, 3, 5]),
  (77, [1, 5, 7, 0, 3]),
  (30, [0, 3, 1, 6, 7]),
  (13, [0, 1, 5, 6, 4]),
  (86, [1, 7, 5, 4, 0]),
  (76, [0, 4, 7, 1, 6]),
  (86, [0, 5, 1, 7, 6]),
  (77, [2, 4, 3, 0, 5]),
  (236, [0, 3, 4, 2, 6]),
  (77, [4, 2, 0, 3, 7]),
  (86, [2, 6, 0, 3, 5]),
  (13, [2, 5, 7, 0, 3]),
  (13, [0, 6, 3, 2, 7]),
  (77, [2, 0, 6, 4, 5]),
  (94, [2, 7, 4, 5, 0]),
  (86, [0, 4, 2, 7, 6]),
  (86, [0, 5, 2, 7, 6]),
  (13, [3, 6, 0, 4, 5]),
  (13, [4, 7, 5, 3, 0]),
  (86, [4, 6, 3, 0, 7]),
  (76, [6, 5, 7, 0, 3]),
  (76, [7, 0, 6, 4, 5]),
  (236, [1, 2, 4, 3, 5]),
  (77, [3, 4, 2, 1, 6]),
  (77, [4, 3, 1, 2, 7]),
  (86, [3, 5, 1, 2, 6]),
  (77, [5, 1, 3, 2, 7]),
  (3, [3, 1, 6, 2, 7]),
  (13, [2, 5, 1, 4, 6]),
  (94, [5, 4, 2, 7, 1]),
  (3, [4, 2, 7, 1, 6]),
  (11, [5, 1, 2, 7, 6]),
  (77, [3, 1, 5, 4, 6]),
  (236, [1, 4, 7, 5, 3]),
  (77, [3, 4, 7, 1, 6]),
  (86, [3, 5, 1, 7, 6]),
  (13, [5, 7, 4, 1, 6]),
  (86, [2, 3, 4, 6, 5]),
  (94, [4, 5, 2, 7, 3]),
  (77, [4, 3, 6, 2, 7]),
  (76, [5, 3, 6, 2, 7]),
  (30, [2, 7, 4, 5, 6]),
  (86, [3, 7, 4, 5, 6])
]
theorem tagsOK180_5 : checkFootprintTags host180 5 tags180_5 = true := by decide +kernel
theorem tagLabelsOK180_5 : checkTagLabels models5 tags180_5 = true := by decide +kernel

def tags180_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [0, 3, 4, 2, 1, 6]),
  (1260, [4, 0, 1, 3, 2, 7]),
  (3448, [0, 3, 5, 1, 2, 6]),
  (1197, [1, 5, 2, 0, 7, 3]),
  (94, [0, 3, 1, 6, 2, 7]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (3448, [2, 1, 7, 5, 4, 0]),
  (1110, [0, 4, 2, 7, 1, 6]),
  (1182, [0, 5, 1, 2, 7, 6]),
  (1197, [1, 3, 6, 0, 4, 5]),
  (1260, [1, 4, 7, 5, 3, 0]),
  (3298, [3, 0, 4, 7, 1, 6]),
  (3298, [1, 6, 5, 7, 0, 3]),
  (1196, [0, 7, 5, 1, 4, 6]),
  (1260, [2, 3, 6, 0, 4, 5]),
  (1197, [2, 4, 7, 5, 3, 0]),
  (1260, [4, 0, 6, 3, 2, 7]),
  (1196, [5, 6, 0, 2, 3, 7]),
  (3298, [2, 7, 0, 6, 4, 5]),
  (1196, [6, 7, 4, 3, 5, 0]),
  (1260, [3, 2, 5, 1, 4, 6]),
  (3308, [4, 5, 1, 3, 2, 7]),
  (1109, [3, 4, 2, 7, 1, 6]),
  (1110, [5, 3, 1, 6, 2, 7]),
  (94, [5, 4, 2, 7, 1, 6]),
  (1260, [3, 5, 7, 4, 1, 6]),
  (3298, [4, 5, 3, 6, 2, 7])
]
theorem tagsOK180_6 : checkFootprintTags host180 6 tags180_6 = true := by decide +kernel
theorem tagLabelsOK180_6 : checkTagLabels models6 tags180_6 = true := by decide +kernel

theorem valueTagged180_0 : bTagged0 host180 tags180_4 tags180_5 tags180_6 = -2261159276544000000000000 := by decide +kernel
theorem valueTagged180_1 : bTagged1 host180 tags180_4 tags180_5 tags180_6 = 0 := by decide +kernel
theorem valueTagged180_2 : bTagged2 host180 tags180_4 tags180_5 tags180_6 = -194898412800000000000000 := by decide +kernel
theorem valueTagged180_3 : bTagged3 host180 tags180_4 tags180_5 tags180_6 = 0 := by decide +kernel
theorem valueTagged180_4 : bTagged4 host180 tags180_4 tags180_5 tags180_6 = 0 := by decide +kernel
theorem valueTagged180_5 : bTagged5 host180 tags180_4 tags180_5 tags180_6 = 0 := by decide +kernel
theorem valueTagged180_6 : bTagged6 host180 tags180_4 tags180_5 tags180_6 = 0 := by decide +kernel
theorem valueTagged180_7 : bTagged7 host180 tags180_4 tags180_5 tags180_6 = -1486031662309948432646400 := by decide +kernel
theorem valueTagged180_8 : bTagged8 host180 tags180_4 tags180_5 tags180_6 = -1842291885111426519811200 := by decide +kernel
theorem valueTagged180_9 : bTagged9 host180 tags180_4 tags180_5 tags180_6 = -663120403513931315865600 := by decide +kernel
theorem valueTagged180_10 : bTagged10 host180 tags180_4 tags180_5 tags180_6 = 6526200318384824893728000 := by decide +kernel
theorem valueTagged180_11 : bTagged11 host180 tags180_4 tags180_5 tags180_6 = -9728518618396796766220800 := by decide +kernel
theorem valueTagged180_12 : bTagged12 host180 tags180_4 tags180_5 tags180_6 = 6664091741467076075500800 := by decide +kernel
theorem valueTagged180_13 : bTagged13 host180 tags180_4 tags180_5 tags180_6 = -8415030987282207086899200 := by decide +kernel
theorem valueTagged180_14 : bTagged14 host180 tags180_4 tags180_5 tags180_6 = 8081611618772286717177600 := by decide +kernel
theorem valueTagged180_15 : bTagged15 host180 tags180_4 tags180_5 tags180_6 = 0 := by decide +kernel
theorem valueTagged180_16 : bTagged16 host180 tags180_4 tags180_5 tags180_6 = 1092601572337049004691200 := by decide +kernel
theorem valueTagged180_17 : bTagged17 host180 tags180_4 tags180_5 tags180_6 = -566022083104322974613760 := by decide +kernel
theorem valueTagged180_18 : bTagged18 host180 tags180_4 tags180_5 tags180_6 = -409902463413641703176640 := by decide +kernel
theorem valueTagged180_19 : bTagged19 host180 tags180_4 tags180_5 tags180_6 = 3144204900150935428855680 := by decide +kernel
end Erdos23Certificate103R1H8Core
