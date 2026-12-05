import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags166_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (30, [0, 6, 1, 2]),
  (11, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (13, [0, 1, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [1, 0, 6, 4]),
  (3, [0, 1, 7, 4]),
  (11, [1, 0, 5, 6]),
  (30, [0, 5, 1, 7]),
  (13, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [2, 0, 6, 3]),
  (3, [0, 2, 7, 3]),
  (11, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (13, [0, 2, 4, 7]),
  (11, [2, 0, 5, 6]),
  (30, [0, 5, 2, 7]),
  (13, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (1, [3, 4, 0, 6]),
  (12, [0, 3, 4, 7]),
  (0, [0, 3, 5, 6]),
  (3, [7, 0, 5, 3]),
  (1, [0, 7, 3, 6]),
  (0, [0, 4, 5, 6]),
  (3, [7, 0, 5, 4]),
  (1, [0, 7, 4, 6]),
  (3, [7, 0, 5, 6]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (13, [1, 6, 2, 3]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (13, [2, 6, 1, 4]),
  (1, [2, 4, 1, 7]),
  (30, [1, 2, 5, 6]),
  (11, [5, 1, 2, 7]),
  (3, [6, 1, 2, 7]),
  (13, [1, 3, 4, 5]),
  (13, [1, 3, 4, 6]),
  (3, [3, 1, 4, 7]),
  (11, [1, 3, 5, 6]),
  (13, [1, 5, 7, 3]),
  (3, [1, 3, 6, 7]),
  (3, [1, 5, 6, 4]),
  (3, [5, 1, 7, 4]),
  (1, [1, 6, 4, 7]),
  (13, [1, 5, 7, 6]),
  (13, [2, 4, 3, 5]),
  (13, [2, 4, 3, 6]),
  (3, [4, 2, 3, 7]),
  (3, [2, 5, 6, 3]),
  (3, [5, 2, 7, 3]),
  (1, [2, 6, 3, 7]),
  (11, [2, 4, 5, 6]),
  (13, [2, 5, 7, 4]),
  (3, [2, 4, 6, 7]),
  (13, [2, 5, 7, 6]),
  (1, [3, 4, 5, 6]),
  (12, [3, 5, 7, 4]),
  (1, [3, 4, 6, 7]),
  (1, [5, 7, 3, 6]),
  (1, [5, 7, 4, 6])
]
theorem tagsOK166_4 : checkFootprintTags host166 4 tags166_4 = true := by decide +kernel
theorem tagLabelsOK166_4 : checkTagLabels models4 tags166_4 = true := by decide +kernel

def tags166_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [1, 2, 0, 6, 3]),
  (77, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (94, [2, 1, 0, 6, 4]),
  (77, [0, 2, 4, 1, 7]),
  (222, [1, 2, 0, 5, 6]),
  (222, [0, 5, 1, 2, 7]),
  (94, [0, 6, 1, 2, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [1, 3, 4, 0, 6]),
  (86, [0, 3, 1, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (94, [1, 7, 0, 5, 3]),
  (77, [1, 0, 7, 3, 6]),
  (11, [1, 0, 5, 6, 4]),
  (30, [0, 5, 1, 7, 4]),
  (13, [0, 1, 6, 7, 4]),
  (94, [1, 7, 0, 5, 6]),
  (77, [2, 4, 3, 0, 5]),
  (77, [2, 4, 3, 0, 6]),
  (86, [0, 4, 2, 3, 7]),
  (11, [2, 0, 5, 6, 3]),
  (30, [0, 5, 2, 7, 3]),
  (13, [0, 2, 6, 7, 3]),
  (75, [2, 0, 4, 5, 6]),
  (94, [2, 7, 0, 5, 4]),
  (77, [2, 0, 7, 4, 6]),
  (94, [2, 7, 0, 5, 6]),
  (1, [3, 4, 0, 5, 6]),
  (76, [7, 3, 4, 0, 5]),
  (12, [0, 3, 4, 7, 6]),
  (3, [7, 0, 5, 3, 6]),
  (3, [7, 0, 5, 4, 6]),
  (236, [1, 2, 4, 3, 5]),
  (236, [1, 2, 4, 3, 6]),
  (13, [3, 4, 2, 1, 7]),
  (94, [1, 2, 5, 6, 3]),
  (77, [5, 1, 3, 2, 7]),
  (13, [1, 6, 2, 3, 7]),
  (94, [2, 1, 5, 6, 4]),
  (77, [5, 2, 4, 1, 7]),
  (13, [2, 6, 1, 4, 7]),
  (94, [5, 6, 1, 2, 7]),
  (77, [1, 3, 4, 5, 6]),
  (86, [3, 5, 1, 7, 4]),
  (13, [1, 3, 4, 6, 7]),
  (77, [1, 5, 7, 3, 6]),
  (13, [1, 5, 7, 6, 4]),
  (77, [2, 4, 3, 5, 6]),
  (86, [4, 5, 2, 7, 3]),
  (13, [2, 4, 3, 6, 7]),
  (13, [2, 5, 7, 6, 3]),
  (77, [2, 5, 7, 4, 6]),
  (12, [3, 5, 7, 4, 6])
]
theorem tagsOK166_5 : checkFootprintTags host166 5 tags166_5 = true := by decide +kernel
theorem tagLabelsOK166_5 : checkTagLabels models5 tags166_5 = true := by decide +kernel

def tags166_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [1, 2, 4, 3, 0, 6]),
  (1260, [0, 3, 4, 2, 1, 7]),
  (1246, [1, 2, 0, 5, 6, 3]),
  (3302, [0, 5, 1, 3, 2, 7]),
  (1197, [0, 1, 6, 2, 3, 7]),
  (1246, [2, 1, 0, 5, 6, 4]),
  (3302, [0, 5, 2, 4, 1, 7]),
  (1197, [0, 2, 6, 1, 4, 7]),
  (3576, [0, 5, 6, 1, 2, 7]),
  (1101, [1, 3, 4, 0, 5, 6]),
  (3298, [1, 7, 3, 4, 0, 5]),
  (1187, [1, 0, 3, 4, 7, 6]),
  (1118, [1, 7, 0, 5, 3, 6]),
  (94, [1, 7, 0, 5, 6, 4]),
  (1101, [2, 4, 3, 0, 5, 6]),
  (3298, [2, 7, 4, 3, 0, 5]),
  (1187, [2, 0, 4, 3, 7, 6]),
  (94, [2, 7, 0, 5, 6, 3]),
  (1118, [2, 7, 0, 5, 4, 6]),
  (76, [7, 3, 4, 0, 5, 6]),
  (3308, [1, 2, 4, 3, 5, 6]),
  (1260, [5, 3, 4, 2, 1, 7]),
  (236, [1, 2, 4, 3, 6, 7]),
  (1197, [1, 5, 2, 6, 7, 3]),
  (1197, [2, 5, 1, 6, 7, 4]),
  (1187, [1, 3, 5, 7, 4, 6]),
  (1187, [2, 4, 5, 7, 3, 6])
]
theorem tagsOK166_6 : checkFootprintTags host166 6 tags166_6 = true := by decide +kernel
theorem tagLabelsOK166_6 : checkTagLabels models6 tags166_6 = true := by decide +kernel

theorem valueTagged166_0 : bTagged0 host166 tags166_4 tags166_5 tags166_6 = 4329390042777600000000000 := by decide +kernel
theorem valueTagged166_1 : bTagged1 host166 tags166_4 tags166_5 tags166_6 = 0 := by decide +kernel
theorem valueTagged166_2 : bTagged2 host166 tags166_4 tags166_5 tags166_6 = -76288530048000000000000 := by decide +kernel
theorem valueTagged166_3 : bTagged3 host166 tags166_4 tags166_5 tags166_6 = 270374306109105170400480 := by decide +kernel
theorem valueTagged166_4 : bTagged4 host166 tags166_4 tags166_5 tags166_6 = 0 := by decide +kernel
theorem valueTagged166_5 : bTagged5 host166 tags166_4 tags166_5 tags166_6 = 0 := by decide +kernel
theorem valueTagged166_6 : bTagged6 host166 tags166_4 tags166_5 tags166_6 = 3900360960764402851468800 := by decide +kernel
theorem valueTagged166_7 : bTagged7 host166 tags166_4 tags166_5 tags166_6 = -2947368337482779021203200 := by decide +kernel
theorem valueTagged166_8 : bTagged8 host166 tags166_4 tags166_5 tags166_6 = -1333240358042326740364800 := by decide +kernel
theorem valueTagged166_9 : bTagged9 host166 tags166_4 tags166_5 tags166_6 = -22715530224349453500556800 := by decide +kernel
theorem valueTagged166_10 : bTagged10 host166 tags166_4 tags166_5 tags166_6 = 1554541180416000000000000 := by decide +kernel
theorem valueTagged166_11 : bTagged11 host166 tags166_4 tags166_5 tags166_6 = 20240687620294975792465920 := by decide +kernel
theorem valueTagged166_12 : bTagged12 host166 tags166_4 tags166_5 tags166_6 = 2284792285351802533228800 := by decide +kernel
theorem valueTagged166_13 : bTagged13 host166 tags166_4 tags166_5 tags166_6 = -8791290693095233588848000 := by decide +kernel
theorem valueTagged166_14 : bTagged14 host166 tags166_4 tags166_5 tags166_6 = 1089061170318519727104000 := by decide +kernel
theorem valueTagged166_15 : bTagged15 host166 tags166_4 tags166_5 tags166_6 = 0 := by decide +kernel
theorem valueTagged166_16 : bTagged16 host166 tags166_4 tags166_5 tags166_6 = 0 := by decide +kernel
theorem valueTagged166_17 : bTagged17 host166 tags166_4 tags166_5 tags166_6 = -237576328714734863790720 := by decide +kernel
theorem valueTagged166_18 : bTagged18 host166 tags166_4 tags166_5 tags166_6 = -333983255138272102863360 := by decide +kernel
theorem valueTagged166_19 : bTagged19 host166 tags166_4 tags166_5 tags166_6 = 2707798816343730191092800 := by decide +kernel
end Erdos23Certificate103R1H8Core
