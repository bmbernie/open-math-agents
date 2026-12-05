import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags187_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (13, [0, 2, 6, 1]),
  (13, [0, 1, 7, 2]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [1, 3, 6, 0]),
  (11, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (1, [0, 1, 4, 6]),
  (3, [1, 0, 7, 4]),
  (3, [1, 0, 5, 6]),
  (11, [1, 0, 5, 7]),
  (3, [1, 0, 7, 6]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (13, [2, 6, 3, 0]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (11, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (3, [2, 0, 6, 7]),
  (1, [3, 4, 0, 5]),
  (3, [3, 4, 6, 0]),
  (1, [3, 4, 0, 7]),
  (1, [3, 6, 0, 5]),
  (0, [0, 3, 5, 7]),
  (1, [3, 6, 0, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (13, [3, 6, 2, 1]),
  (3, [1, 3, 7, 2]),
  (13, [2, 5, 1, 4]),
  (3, [2, 4, 6, 1]),
  (12, [1, 2, 4, 7]),
  (13, [2, 5, 1, 6]),
  (13, [1, 5, 2, 7]),
  (12, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (13, [1, 3, 4, 7]),
  (13, [1, 3, 6, 5]),
  (11, [1, 3, 5, 7]),
  (13, [1, 3, 6, 7]),
  (1, [1, 5, 4, 6]),
  (3, [1, 5, 7, 4]),
  (1, [1, 7, 4, 6]),
  (3, [1, 5, 7, 6]),
  (13, [2, 4, 3, 5]),
  (30, [2, 3, 4, 6]),
  (3, [4, 2, 3, 7]),
  (13, [2, 6, 3, 5]),
  (1, [2, 5, 3, 7]),
  (3, [6, 2, 3, 7]),
  (11, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (3, [2, 4, 6, 7]),
  (3, [2, 5, 6, 7]),
  (3, [3, 4, 6, 5]),
  (1, [3, 4, 5, 7]),
  (3, [3, 4, 6, 7]),
  (1, [3, 6, 5, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK187_4 : checkFootprintTags host187 4 tags187_4 = true := by decide +kernel
theorem tagLabelsOK187_4 : checkTagLabels models4 tags187_4 = true := by decide +kernel

def tags187_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (236, [0, 3, 6, 2, 1]),
  (77, [1, 0, 2, 3, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [2, 0, 1, 4, 6]),
  (86, [1, 2, 0, 4, 7]),
  (94, [2, 1, 0, 5, 6]),
  (94, [1, 2, 0, 5, 7]),
  (86, [1, 2, 0, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [3, 1, 0, 4, 6]),
  (77, [1, 3, 4, 0, 7]),
  (77, [1, 3, 6, 0, 5]),
  (75, [1, 0, 3, 5, 7]),
  (77, [1, 3, 6, 0, 7]),
  (3, [1, 0, 5, 4, 6]),
  (11, [1, 0, 5, 7, 4]),
  (3, [1, 0, 7, 4, 6]),
  (11, [1, 0, 5, 7, 6]),
  (77, [2, 4, 3, 0, 5]),
  (94, [2, 3, 4, 6, 0]),
  (13, [2, 4, 3, 0, 7]),
  (77, [2, 6, 3, 0, 5]),
  (3, [2, 0, 5, 3, 7]),
  (13, [2, 6, 3, 0, 7]),
  (75, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 5, 7]),
  (11, [2, 0, 4, 6, 7]),
  (11, [2, 0, 5, 6, 7]),
  (3, [3, 4, 6, 0, 5]),
  (1, [3, 4, 0, 5, 7]),
  (3, [3, 4, 6, 0, 7]),
  (1, [3, 6, 0, 5, 7]),
  (0, [0, 4, 5, 6, 7]),
  (236, [1, 2, 4, 3, 5]),
  (94, [3, 2, 4, 6, 1]),
  (86, [1, 4, 3, 2, 7]),
  (236, [1, 2, 6, 3, 5]),
  (77, [1, 5, 2, 3, 7]),
  (86, [1, 6, 3, 2, 7]),
  (77, [2, 5, 1, 4, 6]),
  (86, [1, 2, 5, 4, 7]),
  (76, [2, 1, 7, 4, 6]),
  (86, [1, 2, 5, 6, 7]),
  (77, [3, 1, 5, 4, 6]),
  (77, [1, 3, 4, 5, 7]),
  (77, [3, 1, 7, 4, 6]),
  (77, [1, 3, 6, 5, 7]),
  (3, [1, 5, 7, 4, 6]),
  (94, [2, 3, 4, 6, 5]),
  (13, [2, 4, 3, 5, 7]),
  (30, [2, 3, 4, 6, 7]),
  (13, [2, 6, 3, 5, 7]),
  (11, [2, 4, 5, 6, 7]),
  (3, [3, 4, 6, 5, 7])
]
theorem tagsOK187_5 : checkFootprintTags host187 5 tags187_5 = true := by decide +kernel
theorem tagLabelsOK187_5 : checkTagLabels models5 tags187_5 = true := by decide +kernel

def tags187_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [2, 3, 1, 0, 4, 6]),
  (1260, [1, 2, 4, 3, 0, 7]),
  (3308, [1, 2, 6, 3, 0, 5]),
  (1118, [1, 2, 0, 5, 3, 7]),
  (1260, [1, 2, 6, 3, 0, 7]),
  (1118, [2, 1, 0, 5, 4, 6]),
  (1182, [1, 2, 0, 5, 4, 7]),
  (1110, [2, 1, 0, 7, 4, 6]),
  (1182, [1, 2, 0, 5, 6, 7]),
  (1109, [1, 3, 4, 6, 0, 5]),
  (1101, [1, 3, 4, 0, 5, 7]),
  (1109, [1, 3, 4, 6, 0, 7]),
  (1101, [1, 3, 6, 0, 5, 7]),
  (11, [1, 0, 5, 7, 4, 6]),
  (1118, [2, 3, 4, 6, 0, 5]),
  (77, [2, 4, 3, 0, 5, 7]),
  (94, [2, 3, 4, 6, 0, 7]),
  (77, [2, 6, 3, 0, 5, 7]),
  (75, [2, 0, 4, 5, 6, 7]),
  (3, [3, 4, 6, 0, 5, 7]),
  (3308, [2, 3, 1, 5, 4, 6]),
  (1260, [1, 2, 4, 3, 5, 7]),
  (3298, [3, 2, 1, 7, 4, 6]),
  (1260, [1, 2, 6, 3, 5, 7]),
  (1110, [2, 1, 5, 7, 4, 6]),
  (1109, [1, 3, 4, 6, 5, 7]),
  (94, [2, 3, 4, 6, 5, 7])
]
theorem tagsOK187_6 : checkFootprintTags host187 6 tags187_6 = true := by decide +kernel
theorem tagLabelsOK187_6 : checkTagLabels models6 tags187_6 = true := by decide +kernel

theorem valueTagged187_0 : bTagged0 host187 tags187_4 tags187_5 tags187_6 = 576548763379200000000000 := by decide +kernel
theorem valueTagged187_1 : bTagged1 host187 tags187_4 tags187_5 tags187_6 = -134214647808000000000000 := by decide +kernel
theorem valueTagged187_2 : bTagged2 host187 tags187_4 tags187_5 tags187_6 = -708034070976000000000000 := by decide +kernel
theorem valueTagged187_3 : bTagged3 host187 tags187_4 tags187_5 tags187_6 = 0 := by decide +kernel
theorem valueTagged187_4 : bTagged4 host187 tags187_4 tags187_5 tags187_6 = 0 := by decide +kernel
theorem valueTagged187_5 : bTagged5 host187 tags187_4 tags187_5 tags187_6 = 1736840253797453761680000 := by decide +kernel
theorem valueTagged187_6 : bTagged6 host187 tags187_4 tags187_5 tags187_6 = -10391456527200588175200000 := by decide +kernel
theorem valueTagged187_7 : bTagged7 host187 tags187_4 tags187_5 tags187_6 = -1023125198104303020000000 := by decide +kernel
theorem valueTagged187_8 : bTagged8 host187 tags187_4 tags187_5 tags187_6 = 14869446445585674832953600 := by decide +kernel
theorem valueTagged187_9 : bTagged9 host187 tags187_4 tags187_5 tags187_6 = -1955286956040418349683200 := by decide +kernel
theorem valueTagged187_10 : bTagged10 host187 tags187_4 tags187_5 tags187_6 = 0 := by decide +kernel
theorem valueTagged187_11 : bTagged11 host187 tags187_4 tags187_5 tags187_6 = -45763266557424586982400 := by decide +kernel
theorem valueTagged187_12 : bTagged12 host187 tags187_4 tags187_5 tags187_6 = 375428782346554916294400 := by decide +kernel
theorem valueTagged187_13 : bTagged13 host187 tags187_4 tags187_5 tags187_6 = -1502017691815378757318400 := by decide +kernel
theorem valueTagged187_14 : bTagged14 host187 tags187_4 tags187_5 tags187_6 = 0 := by decide +kernel
theorem valueTagged187_15 : bTagged15 host187 tags187_4 tags187_5 tags187_6 = 0 := by decide +kernel
theorem valueTagged187_16 : bTagged16 host187 tags187_4 tags187_5 tags187_6 = 459269443611721067558400 := by decide +kernel
theorem valueTagged187_17 : bTagged17 host187 tags187_4 tags187_5 tags187_6 = 88181285918953028856000 := by decide +kernel
theorem valueTagged187_18 : bTagged18 host187 tags187_4 tags187_5 tags187_6 = -690011044139881308818880 := by decide +kernel
theorem valueTagged187_19 : bTagged19 host187 tags187_4 tags187_5 tags187_6 = -1714014903968828981377920 := by decide +kernel
end Erdos23Certificate103R1H8Core
