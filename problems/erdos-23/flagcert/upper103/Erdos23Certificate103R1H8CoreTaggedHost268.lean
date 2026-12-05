import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags268_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [2, 0, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 5, 6]),
  (3, [4, 0, 5, 7]),
  (1, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (3, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (1, [2, 6, 1, 4]),
  (0, [1, 2, 4, 7]),
  (12, [1, 2, 6, 5]),
  (1, [1, 5, 2, 7]),
  (1, [2, 6, 1, 7]),
  (13, [1, 5, 4, 3]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (3, [5, 1, 4, 6]),
  (3, [5, 1, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (1, [2, 3, 4, 7]),
  (3, [2, 3, 6, 5]),
  (1, [2, 3, 5, 7]),
  (3, [2, 3, 6, 7]),
  (12, [2, 4, 5, 6]),
  (1, [4, 5, 2, 7]),
  (1, [2, 6, 4, 7]),
  (1, [2, 6, 5, 7]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK268_4 : checkFootprintTags host268 4 tags268_4 = true := by decide +kernel
theorem tagLabelsOK268_4 : checkTagLabels models4 tags268_4 = true := by decide +kernel

def tags268_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (77, [0, 2, 6, 1, 4]),
  (11, [0, 1, 2, 4, 7]),
  (86, [1, 2, 0, 6, 5]),
  (13, [0, 1, 5, 2, 7]),
  (13, [0, 2, 6, 1, 7]),
  (94, [1, 4, 0, 5, 3]),
  (13, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (11, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (30, [0, 5, 1, 4, 6]),
  (30, [0, 5, 1, 4, 7]),
  (3, [0, 1, 4, 6, 7]),
  (3, [1, 0, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (13, [0, 2, 3, 4, 7]),
  (11, [2, 0, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (11, [2, 0, 3, 6, 7]),
  (86, [2, 4, 0, 5, 6]),
  (13, [0, 4, 5, 2, 7]),
  (13, [0, 2, 6, 4, 7]),
  (3, [2, 0, 6, 5, 7]),
  (3, [4, 0, 5, 3, 6]),
  (3, [4, 0, 5, 3, 7]),
  (1, [0, 4, 3, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (3, [4, 0, 5, 6, 7]),
  (86, [3, 5, 1, 4, 2]),
  (13, [2, 3, 1, 6, 4]),
  (3, [3, 1, 2, 4, 7]),
  (86, [1, 2, 3, 6, 5]),
  (13, [1, 3, 2, 5, 7]),
  (13, [2, 3, 1, 6, 7]),
  (76, [5, 2, 6, 1, 4]),
  (3, [5, 1, 4, 2, 7]),
  (1, [2, 6, 1, 4, 7]),
  (12, [1, 2, 6, 5, 7]),
  (13, [1, 5, 4, 3, 6]),
  (13, [1, 5, 4, 3, 7]),
  (1, [1, 3, 4, 6, 7]),
  (3, [1, 3, 5, 6, 7]),
  (3, [5, 1, 4, 6, 7]),
  (76, [2, 4, 5, 3, 6]),
  (12, [2, 4, 5, 3, 7]),
  (3, [2, 3, 6, 4, 7]),
  (3, [2, 3, 6, 5, 7]),
  (12, [2, 4, 5, 6, 7]),
  (1, [4, 5, 3, 6, 7])
]
theorem tagsOK268_5 : checkFootprintTags host268 5 tags268_5 = true := by decide +kernel
theorem tagLabelsOK268_5 : checkTagLabels models5 tags268_5 = true := by decide +kernel

def tags268_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (1197, [0, 2, 3, 1, 6, 4]),
  (94, [0, 3, 1, 2, 4, 7]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (94, [1, 2, 0, 3, 5, 7]),
  (94, [2, 1, 0, 3, 6, 7]),
  (3298, [0, 5, 2, 6, 1, 4]),
  (94, [0, 5, 1, 4, 2, 7]),
  (77, [0, 2, 6, 1, 4, 7]),
  (86, [1, 2, 0, 6, 5, 7]),
  (94, [1, 4, 0, 5, 3, 6]),
  (94, [1, 4, 0, 5, 3, 7]),
  (13, [0, 1, 3, 4, 6, 7]),
  (11, [1, 0, 3, 5, 6, 7]),
  (30, [0, 5, 1, 4, 6, 7]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (86, [2, 4, 0, 5, 3, 7]),
  (77, [2, 0, 4, 3, 6, 7]),
  (11, [2, 0, 3, 6, 5, 7]),
  (86, [2, 4, 0, 5, 6, 7]),
  (3, [4, 0, 5, 3, 6, 7]),
  (1196, [2, 5, 1, 3, 4, 6]),
  (86, [3, 5, 1, 4, 2, 7]),
  (13, [2, 3, 1, 6, 4, 7]),
  (86, [1, 2, 3, 6, 5, 7]),
  (76, [5, 2, 6, 1, 4, 7]),
  (13, [1, 5, 4, 3, 6, 7]),
  (76, [2, 4, 5, 3, 6, 7])
]
theorem tagsOK268_6 : checkFootprintTags host268 6 tags268_6 = true := by decide +kernel
theorem tagLabelsOK268_6 : checkTagLabels models6 tags268_6 = true := by decide +kernel

theorem valueTagged268_0 : bTagged0 host268 tags268_4 tags268_5 tags268_6 = -1563614925235200000000000 := by decide +kernel
theorem valueTagged268_1 : bTagged1 host268 tags268_4 tags268_5 tags268_6 = 327835779072000000000000 := by decide +kernel
theorem valueTagged268_2 : bTagged2 host268 tags268_4 tags268_5 tags268_6 = 471876685152000000000000 := by decide +kernel
theorem valueTagged268_3 : bTagged3 host268 tags268_4 tags268_5 tags268_6 = 0 := by decide +kernel
theorem valueTagged268_4 : bTagged4 host268 tags268_4 tags268_5 tags268_6 = 0 := by decide +kernel
theorem valueTagged268_5 : bTagged5 host268 tags268_4 tags268_5 tags268_6 = -1507070350814076222355200 := by decide +kernel
theorem valueTagged268_6 : bTagged6 host268 tags268_4 tags268_5 tags268_6 = 18310846564988757312912000 := by decide +kernel
theorem valueTagged268_7 : bTagged7 host268 tags268_4 tags268_5 tags268_6 = -10915904872808370771638400 := by decide +kernel
theorem valueTagged268_8 : bTagged8 host268 tags268_4 tags268_5 tags268_6 = 0 := by decide +kernel
theorem valueTagged268_9 : bTagged9 host268 tags268_4 tags268_5 tags268_6 = 113391293260997979878400 := by decide +kernel
theorem valueTagged268_10 : bTagged10 host268 tags268_4 tags268_5 tags268_6 = -1975132672766665542172800 := by decide +kernel
theorem valueTagged268_11 : bTagged11 host268 tags268_4 tags268_5 tags268_6 = -2877094376233098489561600 := by decide +kernel
theorem valueTagged268_12 : bTagged12 host268 tags268_4 tags268_5 tags268_6 = -678548134319937595948800 := by decide +kernel
theorem valueTagged268_13 : bTagged13 host268 tags268_4 tags268_5 tags268_6 = 0 := by decide +kernel
theorem valueTagged268_14 : bTagged14 host268 tags268_4 tags268_5 tags268_6 = -1384919298905517614390400 := by decide +kernel
theorem valueTagged268_15 : bTagged15 host268 tags268_4 tags268_5 tags268_6 = 541956726683670515788800 := by decide +kernel
theorem valueTagged268_16 : bTagged16 host268 tags268_4 tags268_5 tags268_6 = -219172298292082249142400 := by decide +kernel
theorem valueTagged268_17 : bTagged17 host268 tags268_4 tags268_5 tags268_6 = 80059920072818154414720 := by decide +kernel
theorem valueTagged268_18 : bTagged18 host268 tags268_4 tags268_5 tags268_6 = 898287074264752077622560 := by decide +kernel
theorem valueTagged268_19 : bTagged19 host268 tags268_4 tags268_5 tags268_6 = 318961108858613768272320 := by decide +kernel
end Erdos23Certificate103R1H8Core
