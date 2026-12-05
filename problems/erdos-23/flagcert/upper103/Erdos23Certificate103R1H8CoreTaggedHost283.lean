import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags283_4 : List (RootTag 8) := [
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
  (13, [0, 4, 7, 1]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (11, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (30, [0, 7, 2, 4]),
  (3, [2, 0, 6, 5]),
  (3, [2, 0, 7, 5]),
  (11, [2, 0, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (3, [4, 0, 7, 3]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 5, 6]),
  (11, [4, 0, 5, 7]),
  (3, [4, 0, 7, 6]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (30, [1, 2, 3, 6]),
  (13, [2, 3, 1, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 1, 2, 4]),
  (3, [7, 2, 4, 1]),
  (13, [1, 6, 2, 5]),
  (12, [1, 2, 7, 5]),
  (13, [2, 6, 1, 7]),
  (13, [1, 5, 4, 3]),
  (3, [1, 3, 6, 4]),
  (12, [1, 4, 7, 3]),
  (11, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (13, [1, 5, 4, 6]),
  (13, [4, 5, 1, 7]),
  (12, [1, 4, 7, 6]),
  (3, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (13, [2, 7, 4, 3]),
  (3, [2, 3, 6, 5]),
  (3, [2, 3, 7, 5]),
  (11, [2, 3, 6, 7]),
  (12, [2, 4, 5, 6]),
  (13, [4, 7, 2, 5]),
  (13, [2, 7, 4, 6]),
  (3, [2, 6, 7, 5]),
  (1, [4, 5, 3, 6]),
  (3, [4, 5, 7, 3]),
  (1, [4, 7, 3, 6]),
  (0, [3, 5, 6, 7]),
  (3, [4, 5, 7, 6])
]
theorem tagsOK283_4 : checkFootprintTags host283 4 tags283_4 = true := by decide +kernel
theorem tagLabelsOK283_4 : checkTagLabels models4 tags283_4 = true := by decide +kernel

def tags283_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (94, [2, 1, 0, 3, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 1, 2, 4]),
  (94, [0, 7, 2, 4, 1]),
  (94, [1, 2, 0, 6, 5]),
  (86, [1, 2, 0, 7, 5]),
  (94, [2, 1, 0, 6, 7]),
  (94, [1, 4, 0, 5, 3]),
  (77, [1, 0, 4, 3, 6]),
  (86, [1, 4, 0, 7, 3]),
  (75, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (94, [1, 4, 0, 5, 6]),
  (94, [4, 1, 0, 5, 7]),
  (86, [1, 4, 0, 7, 6]),
  (11, [1, 0, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (94, [2, 4, 0, 7, 3]),
  (11, [2, 0, 3, 6, 5]),
  (11, [2, 0, 3, 7, 5]),
  (75, [2, 0, 3, 6, 7]),
  (86, [2, 4, 0, 5, 6]),
  (94, [4, 2, 0, 7, 5]),
  (94, [2, 4, 0, 7, 6]),
  (11, [2, 0, 6, 7, 5]),
  (3, [4, 0, 5, 3, 6]),
  (11, [4, 0, 5, 7, 3]),
  (3, [4, 0, 7, 3, 6]),
  (0, [0, 3, 5, 6, 7]),
  (11, [4, 0, 5, 7, 6]),
  (86, [3, 5, 1, 4, 2]),
  (30, [1, 2, 3, 6, 4]),
  (86, [3, 7, 2, 4, 1]),
  (94, [1, 2, 3, 6, 5]),
  (86, [1, 2, 3, 7, 5]),
  (94, [2, 1, 3, 6, 7]),
  (86, [5, 6, 1, 2, 4]),
  (86, [5, 7, 4, 2, 1]),
  (86, [6, 7, 2, 4, 1]),
  (86, [1, 2, 6, 7, 5]),
  (77, [1, 5, 4, 3, 6]),
  (86, [1, 4, 5, 7, 3]),
  (76, [1, 4, 7, 3, 6]),
  (11, [1, 3, 5, 6, 7]),
  (86, [1, 4, 5, 7, 6]),
  (76, [2, 4, 5, 3, 6]),
  (86, [2, 4, 7, 5, 3]),
  (77, [2, 7, 4, 3, 6]),
  (11, [2, 3, 6, 7, 5]),
  (86, [2, 4, 7, 5, 6]),
  (3, [4, 5, 7, 3, 6])
]
theorem tagsOK283_5 : checkFootprintTags host283 5 tags283_5 = true := by decide +kernel
theorem tagLabelsOK283_5 : checkTagLabels models5 tags283_5 = true := by decide +kernel

def tags283_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3302, [1, 2, 0, 4, 3, 6]),
  (3448, [0, 3, 7, 2, 4, 1]),
  (1246, [1, 2, 0, 3, 6, 5]),
  (1182, [1, 2, 0, 3, 7, 5]),
  (1246, [2, 1, 0, 3, 6, 7]),
  (3448, [0, 5, 6, 1, 2, 4]),
  (3448, [0, 5, 7, 4, 2, 1]),
  (3448, [0, 6, 7, 2, 4, 1]),
  (1182, [1, 2, 0, 6, 7, 5]),
  (1118, [1, 4, 0, 5, 3, 6]),
  (1182, [1, 4, 0, 5, 7, 3]),
  (1110, [1, 4, 0, 7, 3, 6]),
  (75, [1, 0, 3, 5, 6, 7]),
  (1182, [1, 4, 0, 5, 7, 6]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (1182, [2, 4, 0, 7, 5, 3]),
  (1118, [2, 4, 0, 7, 3, 6]),
  (75, [2, 0, 3, 6, 7, 5]),
  (1182, [2, 4, 0, 7, 5, 6]),
  (11, [4, 0, 5, 7, 3, 6]),
  (3298, [1, 2, 5, 4, 3, 6]),
  (3440, [1, 2, 4, 7, 5, 3]),
  (3298, [2, 1, 7, 4, 3, 6]),
  (1182, [1, 2, 3, 6, 7, 5]),
  (3440, [1, 2, 4, 7, 5, 6]),
  (1110, [1, 4, 5, 7, 3, 6]),
  (1110, [2, 4, 7, 5, 3, 6])
]
theorem tagsOK283_6 : checkFootprintTags host283 6 tags283_6 = true := by decide +kernel
theorem tagLabelsOK283_6 : checkTagLabels models6 tags283_6 = true := by decide +kernel

theorem valueTagged283_0 : bTagged0 host283 tags283_4 tags283_5 tags283_6 = 684966552192000000000000 := by decide +kernel
theorem valueTagged283_1 : bTagged1 host283 tags283_4 tags283_5 tags283_6 = 195821371392000000000000 := by decide +kernel
theorem valueTagged283_2 : bTagged2 host283 tags283_4 tags283_5 tags283_6 = -1184108394816000000000000 := by decide +kernel
theorem valueTagged283_3 : bTagged3 host283 tags283_4 tags283_5 tags283_6 = -1016189591205287111836320 := by decide +kernel
theorem valueTagged283_4 : bTagged4 host283 tags283_4 tags283_5 tags283_6 = 0 := by decide +kernel
theorem valueTagged283_5 : bTagged5 host283 tags283_4 tags283_5 tags283_6 = -563128466133483284102400 := by decide +kernel
theorem valueTagged283_6 : bTagged6 host283 tags283_4 tags283_5 tags283_6 = 0 := by decide +kernel
theorem valueTagged283_7 : bTagged7 host283 tags283_4 tags283_5 tags283_6 = 0 := by decide +kernel
theorem valueTagged283_8 : bTagged8 host283 tags283_4 tags283_5 tags283_6 = -1316279619810210954067200 := by decide +kernel
theorem valueTagged283_9 : bTagged9 host283 tags283_4 tags283_5 tags283_6 = -372770965568535642489600 := by decide +kernel
theorem valueTagged283_10 : bTagged10 host283 tags283_4 tags283_5 tags283_6 = -3856338013248000000000000 := by decide +kernel
theorem valueTagged283_11 : bTagged11 host283 tags283_4 tags283_5 tags283_6 = 0 := by decide +kernel
theorem valueTagged283_12 : bTagged12 host283 tags283_4 tags283_5 tags283_6 = -5188280475562267135680000 := by decide +kernel
theorem valueTagged283_13 : bTagged13 host283 tags283_4 tags283_5 tags283_6 = 10866878307355976423558400 := by decide +kernel
theorem valueTagged283_14 : bTagged14 host283 tags283_4 tags283_5 tags283_6 = 6379481123131133614291200 := by decide +kernel
theorem valueTagged283_15 : bTagged15 host283 tags283_4 tags283_5 tags283_6 = 0 := by decide +kernel
theorem valueTagged283_16 : bTagged16 host283 tags283_4 tags283_5 tags283_6 = -2588402288716435830643200 := by decide +kernel
theorem valueTagged283_17 : bTagged17 host283 tags283_4 tags283_5 tags283_6 = -421335156386493871453440 := by decide +kernel
theorem valueTagged283_18 : bTagged18 host283 tags283_4 tags283_5 tags283_6 = -760571825153956057700160 := by decide +kernel
theorem valueTagged283_19 : bTagged19 host283 tags283_4 tags283_5 tags283_6 = -917983746409588382636160 := by decide +kernel
end Erdos23Certificate103R1H8Core
