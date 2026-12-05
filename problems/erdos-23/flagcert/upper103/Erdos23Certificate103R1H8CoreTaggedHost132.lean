import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags132_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (13, [0, 5, 6, 1]),
  (3, [0, 1, 5, 7]),
  (12, [0, 6, 7, 1]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 5, 6, 2]),
  (3, [0, 2, 5, 7]),
  (12, [0, 6, 7, 2]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (3, [5, 0, 6, 3]),
  (1, [0, 5, 3, 7]),
  (1, [6, 7, 0, 3]),
  (3, [5, 0, 6, 4]),
  (1, [0, 5, 4, 7]),
  (1, [6, 7, 0, 4]),
  (13, [5, 6, 7, 0]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (1, [5, 6, 1, 2]),
  (0, [1, 2, 5, 7]),
  (1, [6, 7, 1, 2]),
  (3, [3, 1, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (12, [1, 5, 6, 3]),
  (1, [1, 3, 5, 7]),
  (12, [1, 6, 7, 3]),
  (1, [5, 6, 1, 4]),
  (0, [1, 4, 5, 7]),
  (1, [6, 7, 1, 4]),
  (3, [6, 5, 7, 1]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (1, [5, 6, 2, 3]),
  (0, [2, 3, 5, 7]),
  (1, [6, 7, 2, 3]),
  (12, [2, 5, 6, 4]),
  (1, [2, 4, 5, 7]),
  (12, [2, 6, 7, 4]),
  (3, [6, 5, 7, 2]),
  (12, [3, 5, 6, 4]),
  (1, [3, 4, 5, 7]),
  (12, [3, 6, 7, 4]),
  (3, [6, 5, 7, 3]),
  (3, [6, 5, 7, 4])
]
theorem tagsOK132_4 : checkFootprintTags host132 4 tags132_4 = true := by decide +kernel
theorem tagLabelsOK132_4 : checkTagLabels models4 tags132_4 = true := by decide +kernel

def tags132_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (13, [0, 1, 3, 2, 6]),
  (13, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (13, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (77, [0, 5, 6, 1, 2]),
  (11, [0, 1, 2, 5, 7]),
  (76, [0, 6, 7, 1, 2]),
  (86, [0, 3, 1, 4, 5]),
  (13, [1, 3, 4, 0, 6]),
  (13, [1, 3, 4, 0, 7]),
  (86, [1, 5, 0, 6, 3]),
  (13, [0, 1, 3, 5, 7]),
  (76, [1, 6, 7, 0, 3]),
  (13, [0, 5, 6, 1, 4]),
  (3, [0, 1, 5, 4, 7]),
  (12, [0, 6, 7, 1, 4]),
  (86, [0, 6, 5, 7, 1]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (13, [2, 4, 3, 0, 7]),
  (13, [0, 5, 6, 2, 3]),
  (3, [0, 2, 5, 3, 7]),
  (12, [0, 6, 7, 2, 3]),
  (86, [2, 5, 0, 6, 4]),
  (13, [0, 2, 4, 5, 7]),
  (76, [2, 6, 7, 0, 4]),
  (86, [0, 6, 5, 7, 2]),
  (76, [5, 3, 4, 0, 6]),
  (12, [0, 3, 4, 5, 7]),
  (12, [3, 6, 7, 4, 0]),
  (13, [5, 6, 7, 0, 3]),
  (13, [5, 6, 7, 0, 4]),
  (13, [3, 4, 2, 1, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (12, [1, 5, 6, 3, 2]),
  (1, [1, 3, 2, 5, 7]),
  (12, [1, 6, 7, 3, 2]),
  (12, [2, 5, 6, 4, 1]),
  (1, [2, 4, 1, 5, 7]),
  (12, [2, 6, 7, 4, 1]),
  (3, [6, 5, 7, 1, 2]),
  (76, [3, 5, 6, 1, 4]),
  (3, [3, 1, 4, 5, 7]),
  (76, [3, 6, 7, 1, 4]),
  (76, [6, 1, 3, 5, 7]),
  (3, [6, 5, 7, 1, 4]),
  (76, [4, 5, 6, 2, 3]),
  (3, [4, 2, 3, 5, 7]),
  (76, [4, 6, 7, 2, 3]),
  (3, [6, 5, 7, 2, 3]),
  (76, [6, 2, 4, 5, 7]),
  (76, [6, 3, 4, 5, 7])
]
theorem tagsOK132_5 : checkFootprintTags host132 5 tags132_5 = true := by decide +kernel
theorem tagLabelsOK132_5 : checkTagLabels models5 tags132_5 = true := by decide +kernel

def tags132_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (236, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1187, [0, 1, 5, 6, 3, 2]),
  (77, [0, 1, 3, 2, 5, 7]),
  (1185, [0, 1, 6, 7, 3, 2]),
  (1187, [0, 2, 5, 6, 4, 1]),
  (77, [0, 2, 4, 1, 5, 7]),
  (1185, [0, 2, 6, 7, 4, 1]),
  (1110, [0, 6, 5, 7, 1, 2]),
  (1196, [3, 5, 0, 1, 6, 4]),
  (86, [0, 3, 1, 4, 5, 7]),
  (1185, [1, 3, 6, 7, 4, 0]),
  (1196, [1, 6, 5, 0, 7, 3]),
  (86, [0, 6, 5, 7, 1, 4]),
  (1196, [4, 5, 0, 2, 6, 3]),
  (86, [0, 4, 2, 3, 5, 7]),
  (1185, [2, 4, 6, 7, 3, 0]),
  (86, [0, 6, 5, 7, 2, 3]),
  (1196, [2, 6, 5, 0, 7, 4]),
  (1185, [5, 6, 3, 4, 7, 0]),
  (1185, [3, 4, 5, 6, 2, 1]),
  (13, [3, 4, 2, 1, 5, 7]),
  (1185, [3, 4, 6, 7, 2, 1]),
  (76, [6, 1, 3, 5, 7, 2]),
  (76, [6, 2, 4, 5, 7, 1]),
  (1108, [3, 6, 5, 7, 1, 4]),
  (1108, [4, 6, 5, 7, 2, 3])
]
theorem tagsOK132_6 : checkFootprintTags host132 6 tags132_6 = true := by decide +kernel
theorem tagLabelsOK132_6 : checkTagLabels models6 tags132_6 = true := by decide +kernel

theorem valueTagged132_0 : bTagged0 host132 tags132_4 tags132_5 tags132_6 = -13229554754880000000000000 := by decide +kernel
theorem valueTagged132_1 : bTagged1 host132 tags132_4 tags132_5 tags132_6 = 0 := by decide +kernel
theorem valueTagged132_2 : bTagged2 host132 tags132_4 tags132_5 tags132_6 = -1412066275008000000000000 := by decide +kernel
theorem valueTagged132_3 : bTagged3 host132 tags132_4 tags132_5 tags132_6 = 0 := by decide +kernel
theorem valueTagged132_4 : bTagged4 host132 tags132_4 tags132_5 tags132_6 = 0 := by decide +kernel
theorem valueTagged132_5 : bTagged5 host132 tags132_4 tags132_5 tags132_6 = 0 := by decide +kernel
theorem valueTagged132_6 : bTagged6 host132 tags132_4 tags132_5 tags132_6 = -8980579701826796078092800 := by decide +kernel
theorem valueTagged132_7 : bTagged7 host132 tags132_4 tags132_5 tags132_6 = -3800435719719463012166400 := by decide +kernel
theorem valueTagged132_8 : bTagged8 host132 tags132_4 tags132_5 tags132_6 = 30407072351310156015504000 := by decide +kernel
theorem valueTagged132_9 : bTagged9 host132 tags132_4 tags132_5 tags132_6 = -16201637053628570116185600 := by decide +kernel
theorem valueTagged132_10 : bTagged10 host132 tags132_4 tags132_5 tags132_6 = 2603146058556202495411200 := by decide +kernel
theorem valueTagged132_11 : bTagged11 host132 tags132_4 tags132_5 tags132_6 = 7611291280252375132619520 := by decide +kernel
theorem valueTagged132_12 : bTagged12 host132 tags132_4 tags132_5 tags132_6 = 0 := by decide +kernel
theorem valueTagged132_13 : bTagged13 host132 tags132_4 tags132_5 tags132_6 = 0 := by decide +kernel
theorem valueTagged132_14 : bTagged14 host132 tags132_4 tags132_5 tags132_6 = 0 := by decide +kernel
theorem valueTagged132_15 : bTagged15 host132 tags132_4 tags132_5 tags132_6 = 0 := by decide +kernel
theorem valueTagged132_16 : bTagged16 host132 tags132_4 tags132_5 tags132_6 = 2858214620117153005286400 := by decide +kernel
theorem valueTagged132_17 : bTagged17 host132 tags132_4 tags132_5 tags132_6 = 692427370024163559430080 := by decide +kernel
theorem valueTagged132_18 : bTagged18 host132 tags132_4 tags132_5 tags132_6 = -220239627534986192904960 := by decide +kernel
theorem valueTagged132_19 : bTagged19 host132 tags132_4 tags132_5 tags132_6 = -385862357511787061121600 := by decide +kernel
end Erdos23Certificate103R1H8Core
