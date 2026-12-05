import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags205_4 : List (RootTag 8) := [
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
  (12, [0, 4, 7, 1]),
  (3, [0, 1, 6, 5]),
  (1, [0, 1, 5, 7]),
  (3, [0, 1, 6, 7]),
  (3, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (13, [0, 2, 3, 6]),
  (3, [2, 0, 3, 7]),
  (12, [0, 4, 5, 2]),
  (3, [0, 2, 6, 4]),
  (12, [0, 4, 7, 2]),
  (3, [0, 2, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (1, [4, 5, 0, 3]),
  (1, [0, 6, 3, 4]),
  (1, [4, 7, 0, 3]),
  (1, [0, 6, 3, 5]),
  (0, [0, 3, 5, 7]),
  (1, [0, 6, 3, 7]),
  (12, [0, 4, 5, 6]),
  (3, [4, 5, 7, 0]),
  (12, [0, 4, 7, 6]),
  (1, [0, 6, 5, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [4, 5, 1, 2]),
  (0, [1, 2, 4, 6]),
  (1, [4, 7, 1, 2]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (12, [1, 4, 5, 3]),
  (1, [1, 3, 4, 6]),
  (12, [1, 4, 7, 3]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (1, [4, 5, 1, 6]),
  (3, [4, 5, 7, 1]),
  (1, [4, 7, 1, 6]),
  (0, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (1, [2, 3, 4, 6]),
  (12, [2, 4, 7, 3]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [4, 5, 2, 6]),
  (3, [4, 5, 7, 2]),
  (1, [4, 7, 2, 6]),
  (0, [2, 5, 6, 7]),
  (1, [4, 5, 3, 6]),
  (3, [4, 5, 7, 3]),
  (1, [4, 7, 3, 6]),
  (0, [3, 5, 6, 7]),
  (3, [4, 5, 7, 6])
]
theorem tagsOK205_4 : checkFootprintTags host205 4 tags205_4 = true := by decide +kernel
theorem tagLabelsOK205_4 : checkTagLabels models4 tags205_4 = true := by decide +kernel

def tags205_5 : List (RootTag 8) := [
  (30, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (94, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (76, [0, 4, 5, 1, 2]),
  (11, [0, 1, 2, 6, 4]),
  (76, [0, 4, 7, 1, 2]),
  (11, [0, 1, 2, 6, 5]),
  (3, [0, 1, 2, 5, 7]),
  (11, [0, 1, 2, 6, 7]),
  (76, [1, 4, 5, 0, 3]),
  (13, [0, 1, 3, 6, 4]),
  (76, [1, 4, 7, 0, 3]),
  (13, [0, 1, 3, 6, 5]),
  (3, [1, 0, 3, 5, 7]),
  (13, [0, 1, 3, 6, 7]),
  (76, [0, 4, 5, 1, 6]),
  (76, [4, 0, 1, 5, 7]),
  (76, [0, 4, 7, 1, 6]),
  (3, [0, 1, 6, 5, 7]),
  (76, [2, 4, 5, 0, 3]),
  (13, [0, 2, 3, 6, 4]),
  (76, [2, 4, 7, 0, 3]),
  (13, [0, 2, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (13, [0, 2, 3, 6, 7]),
  (76, [0, 4, 5, 2, 6]),
  (76, [4, 0, 2, 5, 7]),
  (76, [0, 4, 7, 2, 6]),
  (3, [0, 2, 6, 5, 7]),
  (12, [0, 4, 5, 6, 3]),
  (3, [4, 5, 7, 0, 3]),
  (12, [0, 4, 7, 6, 3]),
  (1, [0, 6, 3, 5, 7]),
  (76, [4, 0, 6, 5, 7]),
  (76, [3, 4, 5, 1, 2]),
  (3, [3, 1, 2, 4, 6]),
  (76, [3, 4, 7, 1, 2]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (1, [4, 5, 1, 2, 6]),
  (3, [4, 5, 7, 1, 2]),
  (1, [4, 7, 1, 2, 6]),
  (0, [1, 2, 5, 6, 7]),
  (12, [1, 4, 5, 3, 6]),
  (76, [4, 1, 3, 5, 7]),
  (12, [1, 4, 7, 3, 6]),
  (1, [1, 3, 5, 6, 7]),
  (3, [4, 5, 7, 1, 6]),
  (12, [2, 4, 5, 3, 6]),
  (76, [4, 2, 3, 5, 7]),
  (12, [2, 4, 7, 3, 6]),
  (1, [2, 3, 5, 6, 7]),
  (3, [4, 5, 7, 2, 6]),
  (3, [4, 5, 7, 3, 6])
]
theorem tagsOK205_5 : checkFootprintTags host205 5 tags205_5 = true := by decide +kernel
theorem tagLabelsOK205_5 : checkTagLabels models5 tags205_5 = true := by decide +kernel

def tags205_6 : List (RootTag 8) := [
  (3296, [0, 3, 4, 5, 1, 2]),
  (94, [0, 3, 1, 2, 6, 4]),
  (3296, [0, 3, 4, 7, 1, 2]),
  (94, [0, 3, 1, 2, 6, 5]),
  (30, [0, 3, 1, 2, 5, 7]),
  (94, [0, 3, 1, 2, 6, 7]),
  (1100, [0, 4, 5, 1, 2, 6]),
  (1108, [0, 4, 5, 7, 1, 2]),
  (1100, [0, 4, 7, 1, 2, 6]),
  (11, [0, 1, 2, 6, 5, 7]),
  (1185, [0, 1, 4, 5, 3, 6]),
  (1108, [1, 4, 5, 7, 0, 3]),
  (1185, [0, 1, 4, 7, 3, 6]),
  (13, [0, 1, 3, 6, 5, 7]),
  (1108, [0, 4, 5, 7, 1, 6]),
  (1185, [0, 2, 4, 5, 3, 6]),
  (1108, [2, 4, 5, 7, 0, 3]),
  (1185, [0, 2, 4, 7, 3, 6]),
  (13, [0, 2, 3, 6, 5, 7]),
  (1108, [0, 4, 5, 7, 2, 6]),
  (76, [4, 0, 6, 5, 7, 3]),
  (76, [3, 4, 5, 1, 2, 6]),
  (1108, [3, 4, 5, 7, 1, 2]),
  (76, [3, 4, 7, 1, 2, 6]),
  (3, [3, 1, 2, 5, 6, 7]),
  (3, [4, 5, 7, 1, 2, 6]),
  (76, [4, 1, 3, 5, 7, 6]),
  (76, [4, 2, 3, 5, 7, 6])
]
theorem tagsOK205_6 : checkFootprintTags host205 6 tags205_6 = true := by decide +kernel
theorem tagLabelsOK205_6 : checkTagLabels models6 tags205_6 = true := by decide +kernel

theorem valueTagged205_0 : bTagged0 host205 tags205_4 tags205_5 tags205_6 = -13581860761267200000000000 := by decide +kernel
theorem valueTagged205_1 : bTagged1 host205 tags205_4 tags205_5 tags205_6 = 371840581632000000000000 := by decide +kernel
theorem valueTagged205_2 : bTagged2 host205 tags205_4 tags205_5 tags205_6 = 1805055472704000000000000 := by decide +kernel
theorem valueTagged205_3 : bTagged3 host205 tags205_4 tags205_5 tags205_6 = 0 := by decide +kernel
theorem valueTagged205_4 : bTagged4 host205 tags205_4 tags205_5 tags205_6 = 0 := by decide +kernel
theorem valueTagged205_5 : bTagged5 host205 tags205_4 tags205_5 tags205_6 = -1899591751873964210553600 := by decide +kernel
theorem valueTagged205_6 : bTagged6 host205 tags205_4 tags205_5 tags205_6 = 14349783858804055123315200 := by decide +kernel
theorem valueTagged205_7 : bTagged7 host205 tags205_4 tags205_5 tags205_6 = 2178218018025527497632000 := by decide +kernel
theorem valueTagged205_8 : bTagged8 host205 tags205_4 tags205_5 tags205_6 = 14254775876032503925334400 := by decide +kernel
theorem valueTagged205_9 : bTagged9 host205 tags205_4 tags205_5 tags205_6 = -16033697833367188942272000 := by decide +kernel
theorem valueTagged205_10 : bTagged10 host205 tags205_4 tags205_5 tags205_6 = 0 := by decide +kernel
theorem valueTagged205_11 : bTagged11 host205 tags205_4 tags205_5 tags205_6 = 0 := by decide +kernel
theorem valueTagged205_12 : bTagged12 host205 tags205_4 tags205_5 tags205_6 = 6835141820286844089638400 := by decide +kernel
theorem valueTagged205_13 : bTagged13 host205 tags205_4 tags205_5 tags205_6 = 0 := by decide +kernel
theorem valueTagged205_14 : bTagged14 host205 tags205_4 tags205_5 tags205_6 = 0 := by decide +kernel
theorem valueTagged205_15 : bTagged15 host205 tags205_4 tags205_5 tags205_6 = -7940347072513062177254400 := by decide +kernel
theorem valueTagged205_16 : bTagged16 host205 tags205_4 tags205_5 tags205_6 = 0 := by decide +kernel
theorem valueTagged205_17 : bTagged17 host205 tags205_4 tags205_5 tags205_6 = 209825983462640090050560 := by decide +kernel
theorem valueTagged205_18 : bTagged18 host205 tags205_4 tags205_5 tags205_6 = -542346398339840000913600 := by decide +kernel
theorem valueTagged205_19 : bTagged19 host205 tags205_4 tags205_5 tags205_6 = -64953896792933547028800 := by decide +kernel
end Erdos23Certificate103R1H8Core
