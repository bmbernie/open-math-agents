import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags178_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (11, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (13, [0, 1, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (3, [0, 1, 7, 4]),
  (13, [0, 1, 5, 6]),
  (30, [0, 5, 1, 7]),
  (11, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (13, [0, 6, 3, 2]),
  (3, [0, 2, 7, 3]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (13, [0, 2, 4, 7]),
  (13, [0, 2, 5, 6]),
  (30, [0, 5, 2, 7]),
  (11, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (13, [3, 6, 0, 4]),
  (12, [0, 3, 4, 7]),
  (3, [6, 0, 3, 5]),
  (3, [7, 0, 5, 3]),
  (13, [0, 6, 3, 7]),
  (1, [0, 6, 4, 5]),
  (3, [7, 0, 5, 4]),
  (3, [0, 6, 7, 4]),
  (13, [0, 7, 5, 6]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [3, 1, 6, 2]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (3, [5, 1, 2, 6]),
  (11, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 3, 6, 5]),
  (13, [1, 5, 7, 3]),
  (3, [3, 1, 6, 7]),
  (1, [1, 5, 4, 6]),
  (3, [5, 1, 7, 4]),
  (0, [1, 4, 6, 7]),
  (3, [5, 1, 7, 6]),
  (13, [2, 4, 3, 5]),
  (13, [3, 4, 2, 6]),
  (3, [4, 2, 3, 7]),
  (12, [2, 3, 6, 5]),
  (3, [5, 2, 7, 3]),
  (1, [3, 6, 2, 7]),
  (3, [2, 4, 5, 6]),
  (13, [2, 5, 7, 4]),
  (1, [2, 4, 6, 7]),
  (3, [5, 2, 7, 6]),
  (3, [3, 4, 6, 5]),
  (12, [3, 5, 7, 4]),
  (3, [3, 4, 6, 7]),
  (12, [3, 5, 7, 6]),
  (1, [5, 7, 4, 6])
]
theorem tagsOK178_4 : checkFootprintTags host178 4 tags178_4 = true := by decide +kernel
theorem tagLabelsOK178_4 : checkTagLabels models4 tags178_4 = true := by decide +kernel

def tags178_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [0, 3, 1, 6, 2]),
  (77, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (77, [0, 2, 4, 1, 7]),
  (94, [0, 5, 1, 2, 6]),
  (222, [0, 5, 1, 2, 7]),
  (75, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (94, [3, 0, 1, 6, 4]),
  (86, [0, 3, 1, 4, 7]),
  (94, [1, 6, 0, 3, 5]),
  (94, [1, 7, 0, 5, 3]),
  (94, [0, 3, 1, 6, 7]),
  (13, [0, 1, 5, 6, 4]),
  (30, [0, 5, 1, 7, 4]),
  (11, [0, 1, 6, 7, 4]),
  (94, [0, 5, 1, 7, 6]),
  (77, [2, 4, 3, 0, 5]),
  (236, [0, 3, 4, 2, 6]),
  (86, [0, 4, 2, 3, 7]),
  (86, [2, 6, 0, 3, 5]),
  (30, [0, 5, 2, 7, 3]),
  (77, [0, 6, 3, 2, 7]),
  (77, [2, 0, 6, 4, 5]),
  (94, [2, 7, 0, 5, 4]),
  (77, [0, 2, 4, 6, 7]),
  (94, [0, 5, 2, 7, 6]),
  (13, [3, 6, 0, 4, 5]),
  (76, [7, 3, 4, 0, 5]),
  (86, [0, 3, 6, 4, 7]),
  (86, [6, 7, 0, 5, 3]),
  (13, [0, 7, 5, 6, 4]),
  (236, [1, 2, 4, 3, 5]),
  (77, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (86, [3, 5, 1, 2, 6]),
  (77, [5, 1, 3, 2, 7]),
  (3, [3, 1, 6, 2, 7]),
  (13, [2, 5, 1, 4, 6]),
  (77, [5, 2, 4, 1, 7]),
  (1, [2, 4, 1, 6, 7]),
  (11, [5, 1, 2, 7, 6]),
  (77, [3, 1, 5, 4, 6]),
  (86, [3, 5, 1, 7, 4]),
  (11, [3, 1, 4, 6, 7]),
  (86, [3, 5, 1, 7, 6]),
  (3, [5, 1, 7, 4, 6]),
  (86, [2, 3, 4, 6, 5]),
  (86, [4, 5, 2, 7, 3]),
  (13, [3, 4, 2, 6, 7]),
  (76, [5, 3, 6, 2, 7]),
  (13, [2, 5, 7, 4, 6]),
  (76, [3, 5, 7, 4, 6])
]
theorem tagsOK178_5 : checkFootprintTags host178 5 tags178_5 = true := by decide +kernel
theorem tagLabelsOK178_5 : checkTagLabels models5 tags178_5 = true := by decide +kernel

def tags178_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [0, 3, 4, 2, 1, 6]),
  (1260, [0, 3, 4, 2, 1, 7]),
  (3448, [0, 3, 5, 1, 2, 6]),
  (3302, [0, 5, 1, 3, 2, 7]),
  (1118, [0, 3, 1, 6, 2, 7]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (3302, [0, 5, 2, 4, 1, 7]),
  (1101, [0, 2, 4, 1, 6, 7]),
  (1246, [0, 5, 1, 2, 7, 6]),
  (1197, [1, 3, 6, 0, 4, 5]),
  (3298, [1, 7, 3, 4, 0, 5]),
  (1182, [0, 3, 1, 6, 4, 7]),
  (3448, [0, 3, 5, 1, 7, 6]),
  (94, [0, 5, 1, 7, 6, 4]),
  (1260, [2, 3, 6, 0, 4, 5]),
  (3298, [2, 7, 4, 3, 0, 5]),
  (1260, [0, 3, 4, 2, 6, 7]),
  (3298, [0, 5, 6, 3, 2, 7]),
  (1197, [0, 2, 5, 7, 4, 6]),
  (1196, [3, 7, 0, 6, 5, 4]),
  (1260, [3, 2, 5, 1, 4, 6]),
  (1260, [5, 3, 4, 2, 1, 7]),
  (77, [3, 4, 2, 1, 6, 7]),
  (1110, [5, 3, 1, 6, 2, 7]),
  (77, [5, 2, 4, 1, 7, 6]),
  (1110, [3, 5, 1, 7, 4, 6]),
  (1196, [3, 5, 2, 4, 7, 6])
]
theorem tagsOK178_6 : checkFootprintTags host178 6 tags178_6 = true := by decide +kernel
theorem tagLabelsOK178_6 : checkTagLabels models6 tags178_6 = true := by decide +kernel

theorem valueTagged178_0 : bTagged0 host178 tags178_4 tags178_5 tags178_6 = 621055509580800000000000 := by decide +kernel
theorem valueTagged178_1 : bTagged1 host178 tags178_4 tags178_5 tags178_6 = 0 := by decide +kernel
theorem valueTagged178_2 : bTagged2 host178 tags178_4 tags178_5 tags178_6 = -184770993888000000000000 := by decide +kernel
theorem valueTagged178_3 : bTagged3 host178 tags178_4 tags178_5 tags178_6 = -977274258796539980409120 := by decide +kernel
theorem valueTagged178_4 : bTagged4 host178 tags178_4 tags178_5 tags178_6 = 0 := by decide +kernel
theorem valueTagged178_5 : bTagged5 host178 tags178_4 tags178_5 tags178_6 = 0 := by decide +kernel
theorem valueTagged178_6 : bTagged6 host178 tags178_4 tags178_5 tags178_6 = 795137260241353937961600 := by decide +kernel
theorem valueTagged178_7 : bTagged7 host178 tags178_4 tags178_5 tags178_6 = 1547236114235262026438400 := by decide +kernel
theorem valueTagged178_8 : bTagged8 host178 tags178_4 tags178_5 tags178_6 = 463245273636544235030400 := by decide +kernel
theorem valueTagged178_9 : bTagged9 host178 tags178_4 tags178_5 tags178_6 = 350490475782810157910400 := by decide +kernel
theorem valueTagged178_10 : bTagged10 host178 tags178_4 tags178_5 tags178_6 = -11854364192942864636649600 := by decide +kernel
theorem valueTagged178_11 : bTagged11 host178 tags178_4 tags178_5 tags178_6 = -818657341188240537043200 := by decide +kernel
theorem valueTagged178_12 : bTagged12 host178 tags178_4 tags178_5 tags178_6 = 9191880578229112479772800 := by decide +kernel
theorem valueTagged178_13 : bTagged13 host178 tags178_4 tags178_5 tags178_6 = 5869704398082162309676800 := by decide +kernel
theorem valueTagged178_14 : bTagged14 host178 tags178_4 tags178_5 tags178_6 = -3858755124610153266537600 := by decide +kernel
theorem valueTagged178_15 : bTagged15 host178 tags178_4 tags178_5 tags178_6 = 0 := by decide +kernel
theorem valueTagged178_16 : bTagged16 host178 tags178_4 tags178_5 tags178_6 = -1051136950718058512054400 := by decide +kernel
theorem valueTagged178_17 : bTagged17 host178 tags178_4 tags178_5 tags178_6 = 404718216227017992768000 := by decide +kernel
theorem valueTagged178_18 : bTagged18 host178 tags178_4 tags178_5 tags178_6 = -739974233992128363255360 := by decide +kernel
theorem valueTagged178_19 : bTagged19 host178 tags178_4 tags178_5 tags178_6 = 183288619300210402495680 := by decide +kernel
end Erdos23Certificate103R1H8Core
