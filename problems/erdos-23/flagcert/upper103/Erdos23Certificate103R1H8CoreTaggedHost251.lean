import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags251_4 : List (RootTag 8) := [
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
  (3, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (12, [0, 6, 7, 1]),
  (13, [0, 2, 3, 4]),
  (13, [2, 3, 5, 0]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (3, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (12, [0, 6, 7, 2]),
  (12, [0, 3, 5, 4]),
  (3, [4, 0, 6, 3]),
  (1, [0, 4, 3, 7]),
  (1, [3, 5, 0, 6]),
  (1, [3, 5, 0, 7]),
  (1, [6, 7, 0, 3]),
  (3, [4, 0, 6, 5]),
  (1, [0, 4, 5, 7]),
  (13, [4, 6, 7, 0]),
  (1, [6, 7, 0, 5]),
  (3, [3, 1, 2, 4]),
  (11, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (1, [4, 6, 1, 2]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (1, [6, 7, 1, 2]),
  (3, [3, 1, 5, 4]),
  (12, [1, 4, 6, 3]),
  (1, [1, 3, 4, 7]),
  (3, [3, 1, 5, 6]),
  (3, [3, 1, 5, 7]),
  (12, [1, 6, 7, 3]),
  (1, [4, 6, 1, 5]),
  (0, [1, 4, 5, 7]),
  (3, [6, 4, 7, 1]),
  (1, [6, 7, 1, 5]),
  (3, [3, 2, 5, 4]),
  (12, [2, 4, 6, 3]),
  (1, [2, 3, 4, 7]),
  (3, [3, 2, 5, 6]),
  (3, [3, 2, 5, 7]),
  (12, [2, 6, 7, 3]),
  (1, [4, 6, 2, 5]),
  (0, [2, 4, 5, 7]),
  (3, [6, 4, 7, 2]),
  (1, [6, 7, 2, 5]),
  (12, [3, 4, 6, 5]),
  (1, [3, 5, 4, 7]),
  (3, [6, 4, 7, 3]),
  (12, [3, 6, 7, 5]),
  (3, [6, 4, 7, 5])
]
theorem tagsOK251_4 : checkFootprintTags host251 4 tags251_4 = true := by decide +kernel
theorem tagLabelsOK251_4 : checkTagLabels models4 tags251_4 = true := by decide +kernel

def tags251_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [3, 0, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (11, [0, 1, 2, 4, 5]),
  (77, [0, 4, 6, 1, 2]),
  (11, [0, 1, 2, 4, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (76, [0, 6, 7, 1, 2]),
  (86, [0, 3, 1, 5, 4]),
  (86, [1, 4, 0, 6, 3]),
  (13, [0, 1, 3, 4, 7]),
  (13, [1, 3, 5, 0, 6]),
  (13, [1, 3, 5, 0, 7]),
  (76, [1, 6, 7, 0, 3]),
  (13, [0, 4, 6, 1, 5]),
  (3, [0, 1, 4, 5, 7]),
  (86, [0, 6, 4, 7, 1]),
  (12, [0, 6, 7, 1, 5]),
  (86, [0, 3, 2, 5, 4]),
  (86, [2, 4, 0, 6, 3]),
  (13, [0, 2, 3, 4, 7]),
  (13, [2, 3, 5, 0, 6]),
  (13, [2, 3, 5, 0, 7]),
  (76, [2, 6, 7, 0, 3]),
  (13, [0, 4, 6, 2, 5]),
  (3, [0, 2, 4, 5, 7]),
  (86, [0, 6, 4, 7, 2]),
  (12, [0, 6, 7, 2, 5]),
  (76, [4, 3, 5, 0, 6]),
  (12, [0, 3, 5, 4, 7]),
  (13, [4, 6, 7, 0, 3]),
  (12, [3, 6, 7, 5, 0]),
  (13, [4, 6, 7, 0, 5]),
  (11, [3, 1, 2, 5, 4]),
  (76, [3, 4, 6, 1, 2]),
  (3, [3, 1, 2, 4, 7]),
  (11, [3, 1, 2, 5, 6]),
  (11, [3, 1, 2, 5, 7]),
  (76, [3, 6, 7, 1, 2]),
  (1, [4, 6, 1, 2, 5]),
  (0, [1, 2, 4, 5, 7]),
  (3, [6, 4, 7, 1, 2]),
  (1, [6, 7, 1, 2, 5]),
  (76, [3, 4, 6, 1, 5]),
  (3, [3, 1, 5, 4, 7]),
  (76, [6, 1, 3, 4, 7]),
  (76, [3, 6, 7, 1, 5]),
  (3, [6, 4, 7, 1, 5]),
  (76, [3, 4, 6, 2, 5]),
  (3, [3, 2, 5, 4, 7]),
  (76, [6, 2, 3, 4, 7]),
  (76, [3, 6, 7, 2, 5]),
  (3, [6, 4, 7, 2, 5]),
  (76, [6, 3, 5, 4, 7])
]
theorem tagsOK251_5 : checkFootprintTags host251 5 tags251_5 = true := by decide +kernel
theorem tagLabelsOK251_5 : checkTagLabels models5 tags251_5 = true := by decide +kernel

def tags251_6 : List (RootTag 8) := [
  (1182, [0, 3, 1, 2, 5, 4]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (94, [0, 3, 1, 2, 4, 7]),
  (94, [3, 0, 1, 2, 5, 6]),
  (94, [3, 0, 1, 2, 5, 7]),
  (3296, [0, 3, 6, 7, 1, 2]),
  (77, [0, 4, 6, 1, 2, 5]),
  (11, [0, 1, 2, 4, 5, 7]),
  (1110, [0, 6, 4, 7, 1, 2]),
  (76, [0, 6, 7, 1, 2, 5]),
  (1196, [3, 4, 0, 1, 6, 5]),
  (86, [0, 3, 1, 5, 4, 7]),
  (1196, [1, 6, 4, 0, 7, 3]),
  (1185, [1, 3, 6, 7, 5, 0]),
  (86, [0, 6, 4, 7, 1, 5]),
  (1196, [3, 4, 0, 2, 6, 5]),
  (86, [0, 3, 2, 5, 4, 7]),
  (1196, [2, 6, 4, 0, 7, 3]),
  (1185, [2, 3, 6, 7, 5, 0]),
  (86, [0, 6, 4, 7, 2, 5]),
  (1185, [4, 6, 3, 5, 7, 0]),
  (1100, [3, 4, 6, 1, 2, 5]),
  (11, [3, 1, 2, 5, 4, 7]),
  (1108, [3, 6, 4, 7, 1, 2]),
  (1100, [3, 6, 7, 1, 2, 5]),
  (3, [6, 4, 7, 1, 2, 5]),
  (1108, [3, 6, 4, 7, 1, 5]),
  (1108, [3, 6, 4, 7, 2, 5])
]
theorem tagsOK251_6 : checkFootprintTags host251 6 tags251_6 = true := by decide +kernel
theorem tagLabelsOK251_6 : checkTagLabels models6 tags251_6 = true := by decide +kernel

theorem valueTagged251_0 : bTagged0 host251 tags251_4 tags251_5 tags251_6 = -8235837970444800000000000 := by decide +kernel
theorem valueTagged251_1 : bTagged1 host251 tags251_4 tags251_5 tags251_6 = 327835779072000000000000 := by decide +kernel
theorem valueTagged251_2 : bTagged2 host251 tags251_4 tags251_5 tags251_6 = 615312289536000000000000 := by decide +kernel
theorem valueTagged251_3 : bTagged3 host251 tags251_4 tags251_5 tags251_6 = 0 := by decide +kernel
theorem valueTagged251_4 : bTagged4 host251 tags251_4 tags251_5 tags251_6 = 0 := by decide +kernel
theorem valueTagged251_5 : bTagged5 host251 tags251_4 tags251_5 tags251_6 = -1565970374148555496300800 := by decide +kernel
theorem valueTagged251_6 : bTagged6 host251 tags251_4 tags251_5 tags251_6 = -17232127722413969071651200 := by decide +kernel
theorem valueTagged251_7 : bTagged7 host251 tags251_4 tags251_5 tags251_6 = 2209383277428683913264000 := by decide +kernel
theorem valueTagged251_8 : bTagged8 host251 tags251_4 tags251_5 tags251_6 = 3543140568997290496392000 := by decide +kernel
theorem valueTagged251_9 : bTagged9 host251 tags251_4 tags251_5 tags251_6 = 21460448694439617209222400 := by decide +kernel
theorem valueTagged251_10 : bTagged10 host251 tags251_4 tags251_5 tags251_6 = -761462746677917609184000 := by decide +kernel
theorem valueTagged251_11 : bTagged11 host251 tags251_4 tags251_5 tags251_6 = 0 := by decide +kernel
theorem valueTagged251_12 : bTagged12 host251 tags251_4 tags251_5 tags251_6 = -5636448024695326145318400 := by decide +kernel
theorem valueTagged251_13 : bTagged13 host251 tags251_4 tags251_5 tags251_6 = 0 := by decide +kernel
theorem valueTagged251_14 : bTagged14 host251 tags251_4 tags251_5 tags251_6 = 0 := by decide +kernel
theorem valueTagged251_15 : bTagged15 host251 tags251_4 tags251_5 tags251_6 = 901958952124236829680000 := by decide +kernel
theorem valueTagged251_16 : bTagged16 host251 tags251_4 tags251_5 tags251_6 = 3387130042290757636320000 := by decide +kernel
theorem valueTagged251_17 : bTagged17 host251 tags251_4 tags251_5 tags251_6 = 73439012349558029166720 := by decide +kernel
theorem valueTagged251_18 : bTagged18 host251 tags251_4 tags251_5 tags251_6 = 778972705955629441866240 := by decide +kernel
theorem valueTagged251_19 : bTagged19 host251 tags251_4 tags251_5 tags251_6 = 75929908825158935430720 := by decide +kernel
end Erdos23Certificate103R1H8Core
