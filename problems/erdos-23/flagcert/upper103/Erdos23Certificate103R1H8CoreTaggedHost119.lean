import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags119_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (13, [0, 1, 3, 6]),
  (13, [1, 3, 7, 0]),
  (3, [0, 1, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (11, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (3, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (3, [0, 2, 6, 3]),
  (12, [0, 3, 7, 2]),
  (13, [0, 2, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (11, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (12, [0, 3, 4, 5]),
  (12, [0, 3, 4, 6]),
  (3, [3, 4, 7, 0]),
  (3, [0, 5, 6, 3]),
  (12, [0, 3, 7, 5]),
  (12, [0, 3, 7, 6]),
  (3, [0, 5, 6, 4]),
  (1, [0, 5, 4, 7]),
  (1, [0, 6, 4, 7]),
  (3, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (1, [1, 3, 2, 6]),
  (3, [3, 1, 7, 2]),
  (1, [2, 4, 1, 5]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [3, 1, 4, 5]),
  (3, [3, 1, 4, 6]),
  (11, [3, 1, 4, 7]),
  (1, [1, 3, 5, 6]),
  (3, [3, 1, 7, 5]),
  (3, [3, 1, 7, 6]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (13, [3, 4, 2, 7]),
  (0, [2, 3, 5, 6]),
  (1, [3, 7, 2, 5]),
  (1, [3, 7, 2, 6]),
  (1, [2, 4, 5, 6]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (3, [3, 4, 7, 5]),
  (3, [3, 4, 7, 6]),
  (1, [3, 7, 5, 6]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK119_4 : checkFootprintTags host119 4 tags119_4 = true := by decide +kernel
theorem tagLabelsOK119_4 : checkTagLabels models4 tags119_4 = true := by decide +kernel

def tags119_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [0, 1, 3, 2, 6]),
  (86, [0, 3, 1, 7, 2]),
  (77, [0, 2, 4, 1, 5]),
  (77, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (75, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (11, [0, 1, 2, 6, 7]),
  (86, [0, 3, 1, 4, 5]),
  (86, [0, 3, 1, 4, 6]),
  (77, [3, 1, 0, 4, 7]),
  (77, [0, 1, 3, 5, 6]),
  (86, [0, 3, 1, 7, 5]),
  (86, [0, 3, 1, 7, 6]),
  (11, [0, 1, 5, 6, 4]),
  (3, [0, 1, 5, 4, 7]),
  (3, [0, 1, 6, 4, 7]),
  (11, [0, 1, 5, 6, 7]),
  (86, [0, 4, 2, 3, 5]),
  (86, [0, 4, 2, 3, 6]),
  (86, [2, 3, 4, 7, 0]),
  (11, [0, 2, 5, 6, 3]),
  (76, [0, 3, 7, 2, 5]),
  (76, [0, 3, 7, 2, 6]),
  (77, [0, 2, 4, 5, 6]),
  (13, [0, 2, 4, 5, 7]),
  (13, [0, 2, 4, 6, 7]),
  (11, [0, 2, 5, 6, 7]),
  (76, [0, 3, 4, 5, 6]),
  (76, [3, 0, 5, 4, 7]),
  (76, [3, 0, 6, 4, 7]),
  (76, [0, 3, 7, 5, 6]),
  (3, [0, 5, 6, 4, 7]),
  (13, [3, 4, 2, 1, 5]),
  (13, [3, 4, 2, 1, 6]),
  (77, [3, 4, 2, 1, 7]),
  (1, [1, 3, 2, 5, 6]),
  (3, [3, 1, 7, 2, 5]),
  (3, [3, 1, 7, 2, 6]),
  (1, [2, 4, 1, 5, 6]),
  (1, [2, 4, 1, 5, 7]),
  (1, [2, 4, 1, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (3, [3, 1, 4, 5, 6]),
  (11, [3, 1, 4, 7, 5]),
  (11, [3, 1, 4, 7, 6]),
  (3, [3, 1, 7, 5, 6]),
  (0, [1, 4, 5, 6, 7]),
  (3, [4, 2, 3, 5, 6]),
  (13, [3, 4, 2, 7, 5]),
  (13, [3, 4, 2, 7, 6]),
  (1, [3, 7, 2, 5, 6]),
  (1, [2, 4, 5, 6, 7]),
  (3, [3, 4, 7, 5, 6])
]
theorem tagsOK119_5 : checkFootprintTags host119 5 tags119_5 = true := by decide +kernel
theorem tagLabelsOK119_5 : checkTagLabels models5 tags119_5 = true := by decide +kernel

def tags119_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (1260, [3, 0, 2, 4, 1, 7]),
  (1101, [0, 1, 3, 2, 5, 6]),
  (1110, [0, 3, 1, 7, 2, 5]),
  (1110, [0, 3, 1, 7, 2, 6]),
  (1101, [0, 2, 4, 1, 5, 6]),
  (77, [0, 2, 4, 1, 5, 7]),
  (77, [0, 2, 4, 1, 6, 7]),
  (75, [0, 1, 2, 5, 6, 7]),
  (1110, [0, 3, 1, 4, 5, 6]),
  (1110, [3, 0, 1, 5, 4, 7]),
  (1110, [3, 0, 1, 6, 4, 7]),
  (1110, [0, 3, 1, 7, 5, 6]),
  (11, [0, 1, 5, 6, 4, 7]),
  (1110, [0, 4, 2, 3, 5, 6]),
  (1196, [0, 3, 4, 2, 7, 5]),
  (1196, [0, 3, 4, 2, 7, 6]),
  (1100, [0, 3, 7, 2, 5, 6]),
  (77, [0, 2, 4, 5, 6, 7]),
  (1108, [0, 3, 4, 7, 5, 6]),
  (13, [3, 4, 2, 1, 5, 6]),
  (77, [3, 4, 2, 1, 7, 5]),
  (77, [3, 4, 2, 1, 7, 6]),
  (3, [3, 1, 7, 2, 5, 6]),
  (1, [2, 4, 1, 5, 6, 7]),
  (11, [3, 1, 4, 7, 5, 6]),
  (13, [3, 4, 2, 7, 5, 6])
]
theorem tagsOK119_6 : checkFootprintTags host119 6 tags119_6 = true := by decide +kernel
theorem tagLabelsOK119_6 : checkTagLabels models6 tags119_6 = true := by decide +kernel

theorem valueTagged119_0 : bTagged0 host119 tags119_4 tags119_5 tags119_6 = -4020372443980800000000000 := by decide +kernel
theorem valueTagged119_1 : bTagged1 host119 tags119_4 tags119_5 tags119_6 = -92410085376000000000000 := by decide +kernel
theorem valueTagged119_2 : bTagged2 host119 tags119_4 tags119_5 tags119_6 = 1307689299552000000000000 := by decide +kernel
theorem valueTagged119_3 : bTagged3 host119 tags119_4 tags119_5 tags119_6 = 0 := by decide +kernel
theorem valueTagged119_4 : bTagged4 host119 tags119_4 tags119_5 tags119_6 = 0 := by decide +kernel
theorem valueTagged119_5 : bTagged5 host119 tags119_4 tags119_5 tags119_6 = -679104682379799084230400 := by decide +kernel
theorem valueTagged119_6 : bTagged6 host119 tags119_4 tags119_5 tags119_6 = 3102405914335377901680000 := by decide +kernel
theorem valueTagged119_7 : bTagged7 host119 tags119_4 tags119_5 tags119_6 = 5816171511066804790032000 := by decide +kernel
theorem valueTagged119_8 : bTagged8 host119 tags119_4 tags119_5 tags119_6 = -5355273362561998124054400 := by decide +kernel
theorem valueTagged119_9 : bTagged9 host119 tags119_4 tags119_5 tags119_6 = 0 := by decide +kernel
theorem valueTagged119_10 : bTagged10 host119 tags119_4 tags119_5 tags119_6 = 3711603881745831973132800 := by decide +kernel
theorem valueTagged119_11 : bTagged11 host119 tags119_4 tags119_5 tags119_6 = 4842241006602208850841600 := by decide +kernel
theorem valueTagged119_12 : bTagged12 host119 tags119_4 tags119_5 tags119_6 = 0 := by decide +kernel
theorem valueTagged119_13 : bTagged13 host119 tags119_4 tags119_5 tags119_6 = 0 := by decide +kernel
theorem valueTagged119_14 : bTagged14 host119 tags119_4 tags119_5 tags119_6 = -900402819232047784332000 := by decide +kernel
theorem valueTagged119_15 : bTagged15 host119 tags119_4 tags119_5 tags119_6 = -2563981320464987533200000 := by decide +kernel
theorem valueTagged119_16 : bTagged16 host119 tags119_4 tags119_5 tags119_6 = -4710425429499956702899200 := by decide +kernel
theorem valueTagged119_17 : bTagged17 host119 tags119_4 tags119_5 tags119_6 = -539341849379342236841280 := by decide +kernel
theorem valueTagged119_18 : bTagged18 host119 tags119_4 tags119_5 tags119_6 = 158725593026466387301440 := by decide +kernel
theorem valueTagged119_19 : bTagged19 host119 tags119_4 tags119_5 tags119_6 = -135728318066803309154880 := by decide +kernel
end Erdos23Certificate103R1H8Core
