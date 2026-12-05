import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags328_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (11, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (13, [0, 1, 3, 7]),
  (11, [1, 0, 4, 5]),
  (13, [0, 1, 4, 6]),
  (13, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (13, [0, 1, 5, 7]),
  (11, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (13, [0, 2, 3, 6]),
  (13, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (13, [0, 2, 4, 7]),
  (13, [0, 2, 5, 6]),
  (13, [0, 2, 5, 7]),
  (11, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (1, [0, 6, 3, 4]),
  (1, [0, 7, 3, 4]),
  (1, [0, 6, 3, 5]),
  (1, [0, 7, 3, 5]),
  (3, [0, 6, 7, 3]),
  (1, [0, 6, 4, 5]),
  (1, [0, 7, 4, 5]),
  (3, [0, 6, 7, 4]),
  (3, [0, 6, 7, 5]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (30, [1, 2, 4, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (11, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (3, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (1, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (11, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (3, [2, 3, 5, 6]),
  (3, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK328_4 : checkFootprintTags host328 4 tags328_4 = true := by decide +kernel
theorem tagLabelsOK328_4 : checkTagLabels models4 tags328_4 = true := by decide +kernel

def tags328_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (94, [0, 3, 1, 2, 6]),
  (94, [0, 3, 1, 2, 7]),
  (222, [1, 2, 0, 4, 5]),
  (94, [0, 4, 1, 2, 6]),
  (94, [0, 4, 1, 2, 7]),
  (94, [0, 5, 1, 2, 6]),
  (94, [0, 5, 1, 2, 7]),
  (75, [0, 1, 2, 6, 7]),
  (75, [1, 0, 3, 4, 5]),
  (77, [1, 0, 6, 3, 4]),
  (77, [1, 0, 7, 3, 4]),
  (77, [1, 0, 6, 3, 5]),
  (77, [1, 0, 7, 3, 5]),
  (77, [0, 1, 3, 6, 7]),
  (77, [1, 0, 6, 4, 5]),
  (77, [1, 0, 7, 4, 5]),
  (77, [0, 1, 4, 6, 7]),
  (77, [0, 1, 5, 6, 7]),
  (75, [2, 0, 3, 4, 5]),
  (77, [2, 0, 6, 3, 4]),
  (77, [2, 0, 7, 3, 4]),
  (77, [2, 0, 6, 3, 5]),
  (77, [2, 0, 7, 3, 5]),
  (77, [0, 2, 3, 6, 7]),
  (77, [2, 0, 6, 4, 5]),
  (77, [2, 0, 7, 4, 5]),
  (77, [0, 2, 4, 6, 7]),
  (77, [0, 2, 5, 6, 7]),
  (1, [0, 6, 3, 4, 5]),
  (1, [0, 7, 3, 4, 5]),
  (3, [0, 6, 7, 3, 4]),
  (3, [0, 6, 7, 3, 5]),
  (3, [0, 6, 7, 4, 5]),
  (222, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (30, [1, 2, 3, 5, 6]),
  (30, [1, 2, 3, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (30, [1, 2, 4, 5, 6]),
  (30, [1, 2, 4, 5, 7]),
  (3, [4, 1, 2, 6, 7]),
  (3, [5, 1, 2, 6, 7]),
  (11, [1, 3, 4, 5, 6]),
  (11, [1, 3, 4, 5, 7]),
  (3, [1, 3, 4, 6, 7]),
  (3, [1, 3, 5, 6, 7]),
  (3, [1, 4, 5, 6, 7]),
  (11, [2, 3, 4, 5, 6]),
  (11, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (3, [2, 3, 5, 6, 7]),
  (3, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK328_5 : checkFootprintTags host328 5 tags328_5 = true := by decide +kernel
theorem tagLabelsOK328_5 : checkTagLabels models5 tags328_5 = true := by decide +kernel

def tags328_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3302, [1, 2, 0, 6, 3, 4]),
  (3302, [1, 2, 0, 7, 3, 4]),
  (3302, [1, 2, 0, 6, 3, 5]),
  (3302, [1, 2, 0, 7, 3, 5]),
  (1118, [0, 3, 1, 2, 6, 7]),
  (3302, [1, 2, 0, 6, 4, 5]),
  (3302, [1, 2, 0, 7, 4, 5]),
  (1118, [0, 4, 1, 2, 6, 7]),
  (1118, [0, 5, 1, 2, 6, 7]),
  (1101, [1, 0, 6, 3, 4, 5]),
  (1101, [1, 0, 7, 3, 4, 5]),
  (1109, [0, 1, 3, 4, 6, 7]),
  (1109, [0, 1, 3, 5, 6, 7]),
  (1109, [0, 1, 4, 5, 6, 7]),
  (1101, [2, 0, 6, 3, 4, 5]),
  (1101, [2, 0, 7, 3, 4, 5]),
  (1109, [0, 2, 3, 4, 6, 7]),
  (1109, [0, 2, 3, 5, 6, 7]),
  (1109, [0, 2, 4, 5, 6, 7]),
  (3, [0, 6, 7, 3, 4, 5]),
  (222, [1, 2, 3, 4, 5, 6]),
  (222, [1, 2, 3, 4, 5, 7]),
  (30, [1, 2, 3, 4, 6, 7]),
  (30, [1, 2, 3, 5, 6, 7]),
  (30, [1, 2, 4, 5, 6, 7]),
  (11, [1, 3, 4, 5, 6, 7]),
  (11, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK328_6 : checkFootprintTags host328 6 tags328_6 = true := by decide +kernel
theorem tagLabelsOK328_6 : checkTagLabels models6 tags328_6 = true := by decide +kernel

theorem valueTagged328_0 : bTagged0 host328 tags328_4 tags328_5 tags328_6 = 6537795041203200000000000 := by decide +kernel
theorem valueTagged328_1 : bTagged1 host328 tags328_4 tags328_5 tags328_6 = -508255469568000000000000 := by decide +kernel
theorem valueTagged328_2 : bTagged2 host328 tags328_4 tags328_5 tags328_6 = 1576546527456000000000000 := by decide +kernel
theorem valueTagged328_3 : bTagged3 host328 tags328_4 tags328_5 tags328_6 = 3407474622221944049623680 := by decide +kernel
theorem valueTagged328_4 : bTagged4 host328 tags328_4 tags328_5 tags328_6 = 0 := by decide +kernel
theorem valueTagged328_5 : bTagged5 host328 tags328_4 tags328_5 tags328_6 = 11814452754407101763136000 := by decide +kernel
theorem valueTagged328_6 : bTagged6 host328 tags328_4 tags328_5 tags328_6 = 0 := by decide +kernel
theorem valueTagged328_7 : bTagged7 host328 tags328_4 tags328_5 tags328_6 = -8361844870497310806336000 := by decide +kernel
theorem valueTagged328_8 : bTagged8 host328 tags328_4 tags328_5 tags328_6 = -2252896113183344372678400 := by decide +kernel
theorem valueTagged328_9 : bTagged9 host328 tags328_4 tags328_5 tags328_6 = 0 := by decide +kernel
theorem valueTagged328_10 : bTagged10 host328 tags328_4 tags328_5 tags328_6 = 4746874382047323489830400 := by decide +kernel
theorem valueTagged328_11 : bTagged11 host328 tags328_4 tags328_5 tags328_6 = 0 := by decide +kernel
theorem valueTagged328_12 : bTagged12 host328 tags328_4 tags328_5 tags328_6 = -26770906776635943466867200 := by decide +kernel
theorem valueTagged328_13 : bTagged13 host328 tags328_4 tags328_5 tags328_6 = 1665818442720000000000000 := by decide +kernel
theorem valueTagged328_14 : bTagged14 host328 tags328_4 tags328_5 tags328_6 = 0 := by decide +kernel
theorem valueTagged328_15 : bTagged15 host328 tags328_4 tags328_5 tags328_6 = 11687278510004428461110400 := by decide +kernel
theorem valueTagged328_16 : bTagged16 host328 tags328_4 tags328_5 tags328_6 = 0 := by decide +kernel
theorem valueTagged328_17 : bTagged17 host328 tags328_4 tags328_5 tags328_6 = 193316041709315023927680 := by decide +kernel
theorem valueTagged328_18 : bTagged18 host328 tags328_4 tags328_5 tags328_6 = -2658724151810767819056000 := by decide +kernel
theorem valueTagged328_19 : bTagged19 host328 tags328_4 tags328_5 tags328_6 = -1135187252903868229320960 := by decide +kernel
end Erdos23Certificate103R1H8Core
