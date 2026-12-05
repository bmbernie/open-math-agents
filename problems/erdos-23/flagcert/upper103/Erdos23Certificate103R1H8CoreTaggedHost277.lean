import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags277_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (30, [0, 6, 1, 2]),
  (13, [0, 2, 7, 1]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (13, [0, 1, 6, 4]),
  (3, [0, 1, 4, 7]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (11, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (13, [0, 2, 7, 4]),
  (3, [2, 0, 6, 5]),
  (3, [2, 0, 7, 5]),
  (11, [2, 0, 6, 7]),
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
  (30, [1, 2, 3, 6]),
  (13, [2, 3, 1, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 1, 2, 4]),
  (1, [2, 7, 1, 4]),
  (13, [1, 6, 2, 5]),
  (12, [1, 2, 7, 5]),
  (13, [2, 6, 1, 7]),
  (13, [1, 5, 4, 3]),
  (3, [1, 3, 6, 4]),
  (1, [1, 3, 4, 7]),
  (11, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (13, [1, 5, 4, 6]),
  (3, [5, 1, 4, 7]),
  (1, [1, 6, 4, 7]),
  (3, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (3, [2, 3, 7, 4]),
  (3, [2, 3, 6, 5]),
  (3, [2, 3, 7, 5]),
  (11, [2, 3, 6, 7]),
  (12, [2, 4, 5, 6]),
  (12, [2, 4, 5, 7]),
  (3, [2, 6, 7, 4]),
  (3, [2, 6, 7, 5]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK277_4 : checkFootprintTags host277 4 tags277_4 = true := by decide +kernel
theorem tagLabelsOK277_4 : checkTagLabels models4 tags277_4 = true := by decide +kernel

def tags277_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (94, [2, 1, 0, 3, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 1, 2, 4]),
  (77, [0, 2, 7, 1, 4]),
  (94, [1, 2, 0, 6, 5]),
  (86, [1, 2, 0, 7, 5]),
  (94, [2, 1, 0, 6, 7]),
  (94, [1, 4, 0, 5, 3]),
  (77, [1, 0, 4, 3, 6]),
  (13, [0, 1, 3, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (94, [1, 4, 0, 5, 6]),
  (30, [0, 5, 1, 4, 7]),
  (13, [0, 1, 6, 4, 7]),
  (11, [1, 0, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (77, [2, 0, 4, 3, 7]),
  (11, [2, 0, 3, 6, 5]),
  (11, [2, 0, 3, 7, 5]),
  (75, [2, 0, 3, 6, 7]),
  (86, [2, 4, 0, 5, 6]),
  (86, [2, 4, 0, 5, 7]),
  (77, [2, 0, 4, 6, 7]),
  (11, [2, 0, 6, 7, 5]),
  (3, [4, 0, 5, 3, 6]),
  (3, [4, 0, 5, 3, 7]),
  (1, [0, 4, 3, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (3, [4, 0, 5, 6, 7]),
  (86, [3, 5, 1, 4, 2]),
  (30, [1, 2, 3, 6, 4]),
  (13, [2, 3, 1, 7, 4]),
  (94, [1, 2, 3, 6, 5]),
  (86, [1, 2, 3, 7, 5]),
  (94, [2, 1, 3, 6, 7]),
  (86, [5, 6, 1, 2, 4]),
  (76, [5, 2, 7, 1, 4]),
  (13, [2, 6, 1, 7, 4]),
  (86, [1, 2, 6, 7, 5]),
  (77, [1, 5, 4, 3, 6]),
  (13, [1, 5, 4, 3, 7]),
  (3, [1, 3, 6, 4, 7]),
  (11, [1, 3, 5, 6, 7]),
  (13, [1, 5, 4, 6, 7]),
  (76, [2, 4, 5, 3, 6]),
  (76, [2, 4, 5, 3, 7]),
  (11, [2, 3, 6, 7, 4]),
  (11, [2, 3, 6, 7, 5]),
  (76, [2, 4, 5, 6, 7]),
  (1, [4, 5, 3, 6, 7])
]
theorem tagsOK277_5 : checkFootprintTags host277 5 tags277_5 = true := by decide +kernel
theorem tagLabelsOK277_5 : checkTagLabels models5 tags277_5 = true := by decide +kernel

def tags277_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3302, [1, 2, 0, 4, 3, 6]),
  (1197, [0, 2, 3, 1, 7, 4]),
  (1246, [1, 2, 0, 3, 6, 5]),
  (1182, [1, 2, 0, 3, 7, 5]),
  (1246, [2, 1, 0, 3, 6, 7]),
  (3448, [0, 5, 6, 1, 2, 4]),
  (3298, [0, 5, 2, 7, 1, 4]),
  (1197, [0, 2, 6, 1, 7, 4]),
  (1182, [1, 2, 0, 6, 7, 5]),
  (1118, [1, 4, 0, 5, 3, 6]),
  (94, [1, 4, 0, 5, 3, 7]),
  (77, [1, 0, 4, 3, 6, 7]),
  (75, [1, 0, 3, 5, 6, 7]),
  (94, [1, 4, 0, 5, 6, 7]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (1110, [2, 4, 0, 5, 3, 7]),
  (1101, [2, 0, 4, 3, 6, 7]),
  (75, [2, 0, 3, 6, 7, 5]),
  (1110, [2, 4, 0, 5, 6, 7]),
  (3, [4, 0, 5, 3, 6, 7]),
  (3298, [1, 2, 5, 4, 3, 6]),
  (1196, [2, 5, 1, 3, 4, 7]),
  (94, [2, 1, 3, 6, 7, 4]),
  (1182, [1, 2, 3, 6, 7, 5]),
  (1196, [2, 5, 1, 6, 4, 7]),
  (77, [1, 5, 4, 3, 6, 7]),
  (1100, [2, 4, 5, 3, 6, 7])
]
theorem tagsOK277_6 : checkFootprintTags host277 6 tags277_6 = true := by decide +kernel
theorem tagLabelsOK277_6 : checkTagLabels models6 tags277_6 = true := by decide +kernel

theorem valueTagged277_0 : bTagged0 host277 tags277_4 tags277_5 tags277_6 = 3337722215654400000000000 := by decide +kernel
theorem valueTagged277_1 : bTagged1 host277 tags277_4 tags277_5 tags277_6 = 239826173952000000000000 := by decide +kernel
theorem valueTagged277_2 : bTagged2 host277 tags277_4 tags277_5 tags277_6 = -804238433856000000000000 := by decide +kernel
theorem valueTagged277_3 : bTagged3 host277 tags277_4 tags277_5 tags277_6 = 284401916954712888163680 := by decide +kernel
theorem valueTagged277_4 : bTagged4 host277 tags277_4 tags277_5 tags277_6 = 0 := by decide +kernel
theorem valueTagged277_5 : bTagged5 host277 tags277_4 tags277_5 tags277_6 = -1274401942224987357907200 := by decide +kernel
theorem valueTagged277_6 : bTagged6 host277 tags277_4 tags277_5 tags277_6 = -7125678651853146643603200 := by decide +kernel
theorem valueTagged277_7 : bTagged7 host277 tags277_4 tags277_5 tags277_6 = 2405281229017794140716800 := by decide +kernel
theorem valueTagged277_8 : bTagged8 host277 tags277_4 tags277_5 tags277_6 = -1306614374609510801289600 := by decide +kernel
theorem valueTagged277_9 : bTagged9 host277 tags277_4 tags277_5 tags277_6 = 52746943758384320870400 := by decide +kernel
theorem valueTagged277_10 : bTagged10 host277 tags277_4 tags277_5 tags277_6 = 1173782033529757423084800 := by decide +kernel
theorem valueTagged277_11 : bTagged11 host277 tags277_4 tags277_5 tags277_6 = 2706271359678900231724800 := by decide +kernel
theorem valueTagged277_12 : bTagged12 host277 tags277_4 tags277_5 tags277_6 = -3819182127017267123049600 := by decide +kernel
theorem valueTagged277_13 : bTagged13 host277 tags277_4 tags277_5 tags277_6 = 0 := by decide +kernel
theorem valueTagged277_14 : bTagged14 host277 tags277_4 tags277_5 tags277_6 = -1169565856714268223436800 := by decide +kernel
theorem valueTagged277_15 : bTagged15 host277 tags277_4 tags277_5 tags277_6 = 2174145544796938552454400 := by decide +kernel
theorem valueTagged277_16 : bTagged16 host277 tags277_4 tags277_5 tags277_6 = 4555143619210842194764800 := by decide +kernel
theorem valueTagged277_17 : bTagged17 host277 tags277_4 tags277_5 tags277_6 = -404416302743797294910400 := by decide +kernel
theorem valueTagged277_18 : bTagged18 host277 tags277_4 tags277_5 tags277_6 = -392053587038893664953440 := by decide +kernel
theorem valueTagged277_19 : bTagged19 host277 tags277_4 tags277_5 tags277_6 = -691499745618943167269760 := by decide +kernel
end Erdos23Certificate103R1H8Core
