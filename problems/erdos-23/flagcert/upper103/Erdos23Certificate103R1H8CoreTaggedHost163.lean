import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags163_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (30, [0, 6, 1, 2]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (13, [1, 3, 7, 0]),
  (3, [1, 0, 5, 4]),
  (3, [1, 0, 6, 4]),
  (1, [0, 1, 4, 7]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [2, 0, 6, 3]),
  (12, [0, 3, 7, 2]),
  (11, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (11, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (3, [2, 0, 6, 7]),
  (1, [3, 4, 0, 5]),
  (1, [3, 4, 0, 6]),
  (3, [3, 4, 7, 0]),
  (0, [0, 3, 5, 6]),
  (1, [3, 7, 0, 5]),
  (1, [3, 7, 0, 6]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (13, [1, 6, 2, 3]),
  (3, [3, 1, 7, 2]),
  (13, [2, 5, 1, 4]),
  (13, [2, 6, 1, 4]),
  (1, [2, 4, 1, 7]),
  (30, [1, 2, 5, 6]),
  (3, [5, 1, 2, 7]),
  (3, [6, 1, 2, 7]),
  (13, [1, 3, 4, 5]),
  (13, [1, 3, 4, 6]),
  (11, [3, 1, 4, 7]),
  (11, [1, 3, 5, 6]),
  (13, [1, 3, 7, 5]),
  (13, [1, 3, 7, 6]),
  (3, [1, 5, 6, 4]),
  (1, [1, 5, 4, 7]),
  (1, [1, 6, 4, 7]),
  (3, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (13, [2, 4, 3, 6]),
  (13, [3, 4, 2, 7]),
  (3, [2, 5, 6, 3]),
  (12, [2, 3, 7, 5]),
  (12, [2, 3, 7, 6]),
  (11, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (3, [2, 4, 6, 7]),
  (3, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (3, [3, 4, 7, 5]),
  (3, [3, 4, 7, 6]),
  (1, [3, 7, 5, 6]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK163_4 : checkFootprintTags host163 4 tags163_4 = true := by decide +kernel
theorem tagLabelsOK163_4 : checkTagLabels models4 tags163_4 = true := by decide +kernel

def tags163_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [1, 2, 0, 6, 3]),
  (86, [0, 3, 1, 7, 2]),
  (94, [2, 1, 0, 5, 4]),
  (94, [2, 1, 0, 6, 4]),
  (13, [0, 2, 4, 1, 7]),
  (222, [1, 2, 0, 5, 6]),
  (30, [0, 5, 1, 2, 7]),
  (30, [0, 6, 1, 2, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [1, 3, 4, 0, 6]),
  (77, [3, 1, 0, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (77, [1, 3, 7, 0, 5]),
  (77, [1, 3, 7, 0, 6]),
  (11, [1, 0, 5, 6, 4]),
  (3, [1, 0, 5, 4, 7]),
  (3, [1, 0, 6, 4, 7]),
  (11, [1, 0, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (77, [2, 4, 3, 0, 6]),
  (86, [2, 3, 4, 7, 0]),
  (11, [2, 0, 5, 6, 3]),
  (76, [2, 3, 7, 0, 5]),
  (76, [2, 3, 7, 0, 6]),
  (75, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 5, 7]),
  (11, [2, 0, 4, 6, 7]),
  (11, [2, 0, 5, 6, 7]),
  (1, [3, 4, 0, 5, 6]),
  (3, [3, 4, 7, 0, 5]),
  (3, [3, 4, 7, 0, 6]),
  (1, [3, 7, 0, 5, 6]),
  (0, [0, 4, 5, 6, 7]),
  (236, [1, 2, 4, 3, 5]),
  (236, [1, 2, 4, 3, 6]),
  (77, [3, 4, 2, 1, 7]),
  (94, [1, 2, 5, 6, 3]),
  (86, [3, 5, 1, 2, 7]),
  (86, [3, 6, 1, 2, 7]),
  (94, [2, 1, 5, 6, 4]),
  (13, [2, 5, 1, 4, 7]),
  (13, [2, 6, 1, 4, 7]),
  (30, [1, 2, 5, 6, 7]),
  (77, [1, 3, 4, 5, 6]),
  (77, [3, 1, 5, 4, 7]),
  (77, [3, 1, 6, 4, 7]),
  (77, [1, 3, 7, 5, 6]),
  (3, [1, 5, 6, 4, 7]),
  (77, [2, 4, 3, 5, 6]),
  (86, [2, 3, 4, 7, 5]),
  (86, [2, 3, 4, 7, 6]),
  (76, [2, 3, 7, 5, 6]),
  (11, [2, 4, 5, 6, 7]),
  (3, [3, 4, 7, 5, 6])
]
theorem tagsOK163_5 : checkFootprintTags host163 5 tags163_5 = true := by decide +kernel
theorem tagLabelsOK163_5 : checkTagLabels models5 tags163_5 = true := by decide +kernel

def tags163_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [1, 2, 4, 3, 0, 6]),
  (1260, [3, 0, 2, 4, 1, 7]),
  (1246, [1, 2, 0, 5, 6, 3]),
  (3298, [1, 2, 3, 7, 0, 5]),
  (3298, [1, 2, 3, 7, 0, 6]),
  (1246, [2, 1, 0, 5, 6, 4]),
  (94, [2, 1, 0, 5, 4, 7]),
  (94, [2, 1, 0, 6, 4, 7]),
  (222, [1, 2, 0, 5, 6, 7]),
  (1101, [1, 3, 4, 0, 5, 6]),
  (1109, [1, 3, 4, 7, 0, 5]),
  (1109, [1, 3, 4, 7, 0, 6]),
  (1101, [1, 3, 7, 0, 5, 6]),
  (11, [1, 0, 5, 6, 4, 7]),
  (1101, [2, 4, 3, 0, 5, 6]),
  (1110, [2, 3, 4, 7, 0, 5]),
  (1110, [2, 3, 4, 7, 0, 6]),
  (1100, [2, 3, 7, 0, 5, 6]),
  (75, [2, 0, 4, 5, 6, 7]),
  (3, [3, 4, 7, 0, 5, 6]),
  (3308, [1, 2, 4, 3, 5, 6]),
  (1260, [3, 2, 5, 1, 4, 7]),
  (1260, [3, 2, 6, 1, 4, 7]),
  (3298, [1, 2, 3, 7, 5, 6]),
  (94, [2, 1, 5, 6, 4, 7]),
  (1109, [1, 3, 4, 7, 5, 6]),
  (1110, [2, 3, 4, 7, 5, 6])
]
theorem tagsOK163_6 : checkFootprintTags host163 6 tags163_6 = true := by decide +kernel
theorem tagLabelsOK163_6 : checkTagLabels models6 tags163_6 = true := by decide +kernel

theorem valueTagged163_0 : bTagged0 host163 tags163_4 tags163_5 tags163_6 = 1162679924620800000000000 := by decide +kernel
theorem valueTagged163_1 : bTagged1 host163 tags163_4 tags163_5 tags163_6 = -134214647808000000000000 := by decide +kernel
theorem valueTagged163_2 : bTagged2 host163 tags163_4 tags163_5 tags163_6 = -511890814656000000000000 := by decide +kernel
theorem valueTagged163_3 : bTagged3 host163 tags163_4 tags163_5 tags163_6 = -878243195977503339422880 := by decide +kernel
theorem valueTagged163_4 : bTagged4 host163 tags163_4 tags163_5 tags163_6 = 0 := by decide +kernel
theorem valueTagged163_5 : bTagged5 host163 tags163_4 tags163_5 tags163_6 = -715920797971856911017600 := by decide +kernel
theorem valueTagged163_6 : bTagged6 host163 tags163_4 tags163_5 tags163_6 = 0 := by decide +kernel
theorem valueTagged163_7 : bTagged7 host163 tags163_4 tags163_5 tags163_6 = 3226652604005179334745600 := by decide +kernel
theorem valueTagged163_8 : bTagged8 host163 tags163_4 tags163_5 tags163_6 = -10006808979416709912264000 := by decide +kernel
theorem valueTagged163_9 : bTagged9 host163 tags163_4 tags163_5 tags163_6 = 0 := by decide +kernel
theorem valueTagged163_10 : bTagged10 host163 tags163_4 tags163_5 tags163_6 = 7316185590385793109273600 := by decide +kernel
theorem valueTagged163_11 : bTagged11 host163 tags163_4 tags163_5 tags163_6 = 7643355161178835768320000 := by decide +kernel
theorem valueTagged163_12 : bTagged12 host163 tags163_4 tags163_5 tags163_6 = -1066162889914190713785600 := by decide +kernel
theorem valueTagged163_13 : bTagged13 host163 tags163_4 tags163_5 tags163_6 = -7196203914113154340800000 := by decide +kernel
theorem valueTagged163_14 : bTagged14 host163 tags163_4 tags163_5 tags163_6 = 0 := by decide +kernel
theorem valueTagged163_15 : bTagged15 host163 tags163_4 tags163_5 tags163_6 = -685097960058898558531200 := by decide +kernel
theorem valueTagged163_16 : bTagged16 host163 tags163_4 tags163_5 tags163_6 = -594023489516719151251200 := by decide +kernel
theorem valueTagged163_17 : bTagged17 host163 tags163_4 tags163_5 tags163_6 = 2018268308164220548319040 := by decide +kernel
theorem valueTagged163_18 : bTagged18 host163 tags163_4 tags163_5 tags163_6 = 36795712615172362134720 := by decide +kernel
theorem valueTagged163_19 : bTagged19 host163 tags163_4 tags163_5 tags163_6 = 326384426804218413864000 := by decide +kernel
end Erdos23Certificate103R1H8Core
