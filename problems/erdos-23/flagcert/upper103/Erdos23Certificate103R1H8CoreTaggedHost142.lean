import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags142_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (13, [0, 2, 7, 1]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (3, [1, 0, 6, 4]),
  (1, [0, 1, 4, 7]),
  (30, [0, 6, 1, 5]),
  (13, [0, 5, 7, 1]),
  (3, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (3, [2, 0, 7, 3]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (11, [2, 0, 4, 7]),
  (13, [0, 5, 6, 2]),
  (30, [0, 7, 2, 5]),
  (3, [2, 0, 7, 6]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (3, [5, 0, 6, 3]),
  (3, [5, 0, 7, 3]),
  (0, [0, 3, 6, 7]),
  (3, [5, 0, 6, 4]),
  (3, [5, 0, 7, 4]),
  (0, [0, 4, 6, 7]),
  (11, [5, 0, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (3, [1, 3, 6, 2]),
  (12, [1, 2, 7, 3]),
  (1, [2, 4, 1, 5]),
  (12, [1, 2, 4, 6]),
  (3, [2, 4, 7, 1]),
  (3, [6, 1, 5, 2]),
  (3, [7, 2, 5, 1]),
  (12, [1, 2, 7, 6]),
  (3, [3, 1, 4, 5]),
  (13, [1, 3, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 6, 5, 3]),
  (12, [1, 5, 7, 3]),
  (3, [1, 3, 6, 7]),
  (3, [6, 1, 5, 4]),
  (1, [5, 7, 1, 4]),
  (1, [1, 6, 4, 7]),
  (13, [5, 6, 1, 7]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (13, [2, 4, 3, 7]),
  (1, [5, 6, 2, 3]),
  (3, [7, 2, 5, 3]),
  (1, [2, 7, 3, 6]),
  (12, [2, 5, 6, 4]),
  (13, [2, 7, 5, 4]),
  (3, [2, 4, 7, 6]),
  (13, [5, 7, 2, 6]),
  (12, [3, 5, 6, 4]),
  (12, [3, 5, 7, 4]),
  (1, [3, 4, 6, 7]),
  (3, [5, 6, 7, 3]),
  (3, [5, 6, 7, 4])
]
theorem tagsOK142_4 : checkFootprintTags host142 4 tags142_4 = true := by decide +kernel
theorem tagLabelsOK142_4 : checkTagLabels models4 tags142_4 = true := by decide +kernel

def tags142_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [1, 0, 2, 3, 6]),
  (86, [1, 2, 0, 7, 3]),
  (77, [0, 2, 4, 1, 5]),
  (86, [1, 2, 0, 4, 6]),
  (77, [2, 0, 1, 4, 7]),
  (94, [0, 6, 1, 5, 2]),
  (94, [0, 7, 2, 5, 1]),
  (86, [1, 2, 0, 7, 6]),
  (86, [0, 3, 1, 4, 5]),
  (77, [1, 3, 4, 0, 6]),
  (13, [1, 3, 4, 0, 7]),
  (94, [1, 5, 0, 6, 3]),
  (86, [1, 5, 0, 7, 3]),
  (11, [1, 0, 3, 6, 7]),
  (30, [0, 6, 1, 5, 4]),
  (13, [0, 5, 7, 1, 4]),
  (3, [1, 0, 6, 4, 7]),
  (94, [5, 1, 0, 6, 7]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (77, [2, 4, 3, 0, 7]),
  (13, [0, 5, 6, 2, 3]),
  (30, [0, 7, 2, 5, 3]),
  (3, [2, 0, 7, 3, 6]),
  (86, [2, 5, 0, 6, 4]),
  (94, [2, 5, 0, 7, 4]),
  (11, [2, 0, 4, 7, 6]),
  (94, [5, 2, 0, 7, 6]),
  (76, [5, 3, 4, 0, 6]),
  (76, [5, 3, 4, 0, 7]),
  (1, [3, 4, 0, 6, 7]),
  (11, [5, 0, 6, 7, 3]),
  (11, [5, 0, 6, 7, 4]),
  (13, [3, 4, 2, 1, 5]),
  (86, [1, 4, 3, 2, 6]),
  (86, [2, 3, 4, 1, 7]),
  (13, [1, 6, 5, 3, 2]),
  (76, [7, 1, 3, 2, 5]),
  (76, [1, 2, 7, 3, 6]),
  (76, [6, 2, 4, 1, 5]),
  (13, [2, 7, 5, 4, 1]),
  (76, [2, 1, 6, 4, 7]),
  (86, [6, 7, 5, 2, 1]),
  (86, [3, 6, 1, 5, 4]),
  (76, [3, 5, 7, 1, 4]),
  (13, [1, 3, 4, 6, 7]),
  (86, [1, 5, 6, 7, 3]),
  (13, [5, 6, 1, 7, 4]),
  (76, [4, 5, 6, 2, 3]),
  (86, [4, 7, 2, 5, 3]),
  (13, [2, 4, 3, 7, 6]),
  (13, [5, 7, 2, 6, 3]),
  (86, [2, 5, 7, 6, 4]),
  (76, [5, 3, 4, 6, 7])
]
theorem tagsOK142_5 : checkFootprintTags host142 5 tags142_5 = true := by decide +kernel
theorem tagLabelsOK142_5 : checkTagLabels models5 tags142_5 = true := by decide +kernel

def tags142_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (1260, [2, 1, 3, 4, 0, 7]),
  (1197, [0, 1, 6, 5, 3, 2]),
  (3298, [0, 7, 1, 3, 2, 5]),
  (1110, [1, 2, 0, 7, 3, 6]),
  (3298, [0, 6, 2, 4, 1, 5]),
  (1197, [0, 2, 7, 5, 4, 1]),
  (1110, [2, 1, 0, 6, 4, 7]),
  (3448, [0, 6, 7, 5, 2, 1]),
  (3298, [1, 5, 3, 4, 0, 6]),
  (1196, [3, 5, 0, 1, 7, 4]),
  (77, [1, 3, 4, 0, 6, 7]),
  (1182, [1, 5, 0, 6, 7, 3]),
  (94, [5, 1, 0, 6, 7, 4]),
  (1196, [4, 5, 0, 2, 6, 3]),
  (3298, [2, 5, 4, 3, 0, 7]),
  (77, [2, 4, 3, 0, 7, 6]),
  (94, [5, 2, 0, 7, 6, 3]),
  (1182, [2, 5, 0, 7, 6, 4]),
  (1100, [5, 3, 4, 0, 6, 7]),
  (1196, [4, 6, 1, 3, 5, 2]),
  (1196, [3, 7, 2, 4, 5, 1]),
  (1196, [1, 2, 4, 3, 7, 6]),
  (1196, [1, 7, 5, 6, 2, 3]),
  (1196, [2, 6, 5, 7, 1, 4]),
  (1196, [3, 5, 6, 1, 7, 4]),
  (1196, [4, 5, 7, 2, 6, 3])
]
theorem tagsOK142_6 : checkFootprintTags host142 6 tags142_6 = true := by decide +kernel
theorem tagLabelsOK142_6 : checkTagLabels models6 tags142_6 = true := by decide +kernel

theorem valueTagged142_0 : bTagged0 host142 tags142_4 tags142_5 tags142_6 = -2664449984102400000000000 := by decide +kernel
theorem valueTagged142_1 : bTagged1 host142 tags142_4 tags142_5 tags142_6 = 0 := by decide +kernel
theorem valueTagged142_2 : bTagged2 host142 tags142_4 tags142_5 tags142_6 = 129932275200000000000000 := by decide +kernel
theorem valueTagged142_3 : bTagged3 host142 tags142_4 tags142_5 tags142_6 = 0 := by decide +kernel
theorem valueTagged142_4 : bTagged4 host142 tags142_4 tags142_5 tags142_6 = 0 := by decide +kernel
theorem valueTagged142_5 : bTagged5 host142 tags142_4 tags142_5 tags142_6 = 0 := by decide +kernel
theorem valueTagged142_6 : bTagged6 host142 tags142_4 tags142_5 tags142_6 = -1723357374326888698828800 := by decide +kernel
theorem valueTagged142_7 : bTagged7 host142 tags142_4 tags142_5 tags142_6 = -1868614879554566904441600 := by decide +kernel
theorem valueTagged142_8 : bTagged8 host142 tags142_4 tags142_5 tags142_6 = 0 := by decide +kernel
theorem valueTagged142_9 : bTagged9 host142 tags142_4 tags142_5 tags142_6 = 47520090295724262758400 := by decide +kernel
theorem valueTagged142_10 : bTagged10 host142 tags142_4 tags142_5 tags142_6 = 13199914124279811370540800 := by decide +kernel
theorem valueTagged142_11 : bTagged11 host142 tags142_4 tags142_5 tags142_6 = -6385152320753849521344000 := by decide +kernel
theorem valueTagged142_12 : bTagged12 host142 tags142_4 tags142_5 tags142_6 = -1402941138766470421286400 := by decide +kernel
theorem valueTagged142_13 : bTagged13 host142 tags142_4 tags142_5 tags142_6 = 0 := by decide +kernel
theorem valueTagged142_14 : bTagged14 host142 tags142_4 tags142_5 tags142_6 = 6655735812489031186099200 := by decide +kernel
theorem valueTagged142_15 : bTagged15 host142 tags142_4 tags142_5 tags142_6 = -324419850090052213651200 := by decide +kernel
theorem valueTagged142_16 : bTagged16 host142 tags142_4 tags142_5 tags142_6 = -6003304490269087752672000 := by decide +kernel
theorem valueTagged142_17 : bTagged17 host142 tags142_4 tags142_5 tags142_6 = -410176578073529473955520 := by decide +kernel
theorem valueTagged142_18 : bTagged18 host142 tags142_4 tags142_5 tags142_6 = 21616678136014980405120 := by decide +kernel
theorem valueTagged142_19 : bTagged19 host142 tags142_4 tags142_5 tags142_6 = 669472671491355648026880 := by decide +kernel
end Erdos23Certificate103R1H8Core
