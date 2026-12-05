import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags266_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (3, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (11, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (3, [1, 0, 5, 7]),
  (13, [0, 6, 7, 1]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (13, [0, 2, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (11, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 6, 5]),
  (1, [0, 2, 5, 7]),
  (13, [0, 6, 7, 2]),
  (3, [4, 0, 5, 3]),
  (3, [0, 4, 6, 3]),
  (1, [0, 4, 3, 7]),
  (1, [0, 6, 3, 5]),
  (0, [0, 3, 5, 7]),
  (3, [6, 0, 7, 3]),
  (13, [0, 4, 5, 6]),
  (3, [4, 0, 5, 7]),
  (13, [0, 6, 7, 4]),
  (3, [6, 0, 7, 5]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (1, [1, 5, 2, 6]),
  (1, [1, 5, 2, 7]),
  (1, [6, 7, 1, 2]),
  (13, [1, 5, 4, 3]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (12, [1, 6, 7, 3]),
  (3, [5, 1, 4, 6]),
  (3, [5, 1, 4, 7]),
  (1, [6, 7, 1, 4]),
  (12, [1, 6, 7, 5]),
  (12, [2, 4, 5, 3]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (12, [2, 6, 7, 3]),
  (1, [4, 5, 2, 6]),
  (1, [4, 5, 2, 7]),
  (1, [6, 7, 2, 4]),
  (1, [6, 7, 2, 5]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (1, [6, 7, 3, 4]),
  (1, [6, 7, 3, 5]),
  (12, [4, 6, 7, 5])
]
theorem tagsOK266_4 : checkFootprintTags host266 4 tags266_4 = true := by decide +kernel
theorem tagLabelsOK266_4 : checkTagLabels models4 tags266_4 = true := by decide +kernel

def tags266_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (75, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (77, [0, 1, 5, 2, 6]),
  (13, [0, 1, 5, 2, 7]),
  (77, [0, 6, 7, 1, 2]),
  (94, [1, 4, 0, 5, 3]),
  (77, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (77, [1, 0, 6, 3, 5]),
  (11, [1, 0, 3, 5, 7]),
  (86, [1, 6, 0, 7, 3]),
  (94, [0, 5, 1, 4, 6]),
  (30, [0, 5, 1, 4, 7]),
  (77, [0, 6, 7, 1, 4]),
  (86, [1, 6, 0, 7, 5]),
  (86, [2, 4, 0, 5, 3]),
  (77, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (13, [0, 2, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (86, [2, 6, 0, 7, 3]),
  (77, [0, 4, 5, 2, 6]),
  (13, [0, 4, 5, 2, 7]),
  (77, [0, 6, 7, 2, 4]),
  (13, [0, 6, 7, 2, 5]),
  (13, [0, 4, 5, 6, 3]),
  (3, [4, 0, 5, 3, 7]),
  (13, [0, 6, 7, 4, 3]),
  (3, [6, 0, 7, 3, 5]),
  (86, [4, 6, 0, 7, 5]),
  (86, [3, 5, 1, 4, 2]),
  (3, [3, 1, 2, 4, 6]),
  (3, [3, 1, 2, 4, 7]),
  (13, [1, 3, 2, 5, 6]),
  (13, [1, 3, 2, 5, 7]),
  (76, [3, 6, 7, 1, 2]),
  (3, [5, 1, 4, 2, 6]),
  (3, [5, 1, 4, 2, 7]),
  (1, [6, 7, 1, 2, 4]),
  (12, [1, 6, 7, 5, 2]),
  (13, [1, 5, 4, 3, 6]),
  (13, [1, 5, 4, 3, 7]),
  (12, [1, 6, 7, 3, 4]),
  (76, [1, 6, 7, 3, 5]),
  (76, [5, 6, 7, 1, 4]),
  (12, [2, 4, 5, 3, 6]),
  (12, [2, 4, 5, 3, 7]),
  (12, [2, 6, 7, 3, 4]),
  (12, [2, 6, 7, 3, 5]),
  (12, [4, 6, 7, 5, 2]),
  (12, [4, 6, 7, 5, 3])
]
theorem tagsOK266_5 : checkFootprintTags host266 5 tags266_5 = true := by decide +kernel
theorem tagLabelsOK266_5 : checkTagLabels models5 tags266_5 = true := by decide +kernel

def tags266_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (1118, [0, 3, 1, 2, 4, 6]),
  (94, [0, 3, 1, 2, 4, 7]),
  (1197, [0, 1, 3, 2, 5, 6]),
  (94, [1, 2, 0, 3, 5, 7]),
  (3298, [0, 3, 6, 7, 1, 2]),
  (1118, [0, 5, 1, 4, 2, 6]),
  (94, [0, 5, 1, 4, 2, 7]),
  (1101, [0, 6, 7, 1, 2, 4]),
  (1187, [0, 1, 6, 7, 5, 2]),
  (1197, [0, 1, 5, 4, 3, 6]),
  (94, [1, 4, 0, 5, 3, 7]),
  (1187, [0, 1, 6, 7, 3, 4]),
  (1110, [1, 6, 0, 7, 3, 5]),
  (3298, [0, 5, 6, 7, 1, 4]),
  (1187, [0, 2, 4, 5, 3, 6]),
  (86, [2, 4, 0, 5, 3, 7]),
  (1187, [0, 2, 6, 7, 3, 4]),
  (86, [2, 6, 0, 7, 3, 5]),
  (1187, [0, 4, 6, 7, 5, 2]),
  (86, [4, 6, 0, 7, 5, 3]),
  (86, [3, 5, 1, 4, 2, 6]),
  (86, [3, 5, 1, 4, 2, 7]),
  (76, [3, 6, 7, 1, 2, 4]),
  (1185, [1, 3, 6, 7, 2, 5]),
  (76, [5, 6, 7, 1, 4, 2]),
  (1185, [1, 5, 6, 7, 4, 3]),
  (1184, [2, 4, 6, 7, 5, 3])
]
theorem tagsOK266_6 : checkFootprintTags host266 6 tags266_6 = true := by decide +kernel
theorem tagLabelsOK266_6 : checkTagLabels models6 tags266_6 = true := by decide +kernel

theorem valueTagged266_0 : bTagged0 host266 tags266_4 tags266_5 tags266_6 = 990391016908800000000000 := by decide +kernel
theorem valueTagged266_1 : bTagged1 host266 tags266_4 tags266_5 tags266_6 = 0 := by decide +kernel
theorem valueTagged266_2 : bTagged2 host266 tags266_4 tags266_5 tags266_6 = 485295904224000000000000 := by decide +kernel
theorem valueTagged266_3 : bTagged3 host266 tags266_4 tags266_5 tags266_6 = 0 := by decide +kernel
theorem valueTagged266_4 : bTagged4 host266 tags266_4 tags266_5 tags266_6 = 0 := by decide +kernel
theorem valueTagged266_5 : bTagged5 host266 tags266_4 tags266_5 tags266_6 = 0 := by decide +kernel
theorem valueTagged266_6 : bTagged6 host266 tags266_4 tags266_5 tags266_6 = 1660744428737569639833600 := by decide +kernel
theorem valueTagged266_7 : bTagged7 host266 tags266_4 tags266_5 tags266_6 = -7538274338143220179286400 := by decide +kernel
theorem valueTagged266_8 : bTagged8 host266 tags266_4 tags266_5 tags266_6 = 1018627191582585422803200 := by decide +kernel
theorem valueTagged266_9 : bTagged9 host266 tags266_4 tags266_5 tags266_6 = -3659494854055779537321600 := by decide +kernel
theorem valueTagged266_10 : bTagged10 host266 tags266_4 tags266_5 tags266_6 = 0 := by decide +kernel
theorem valueTagged266_11 : bTagged11 host266 tags266_4 tags266_5 tags266_6 = -2399502912203163918355200 := by decide +kernel
theorem valueTagged266_12 : bTagged12 host266 tags266_4 tags266_5 tags266_6 = 7416722186424626930092800 := by decide +kernel
theorem valueTagged266_13 : bTagged13 host266 tags266_4 tags266_5 tags266_6 = 0 := by decide +kernel
theorem valueTagged266_14 : bTagged14 host266 tags266_4 tags266_5 tags266_6 = 6193022846049408080937600 := by decide +kernel
theorem valueTagged266_15 : bTagged15 host266 tags266_4 tags266_5 tags266_6 = 0 := by decide +kernel
theorem valueTagged266_16 : bTagged16 host266 tags266_4 tags266_5 tags266_6 = -3640989435291747256416000 := by decide +kernel
theorem valueTagged266_17 : bTagged17 host266 tags266_4 tags266_5 tags266_6 = -430295083390214938625280 := by decide +kernel
theorem valueTagged266_18 : bTagged18 host266 tags266_4 tags266_5 tags266_6 = -42953040041266140868800 := by decide +kernel
theorem valueTagged266_19 : bTagged19 host266 tags266_4 tags266_5 tags266_6 = -111449165511982669677120 := by decide +kernel
end Erdos23Certificate103R1H8Core
