import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags40_4 : List (RootTag 8) := [
  (11, [0, 1, 2, 3]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (11, [0, 1, 3, 4]),
  (11, [0, 1, 3, 5]),
  (13, [0, 1, 6, 3]),
  (3, [0, 1, 3, 7]),
  (11, [0, 1, 4, 5]),
  (13, [0, 1, 6, 4]),
  (3, [0, 1, 4, 7]),
  (13, [0, 1, 6, 5]),
  (3, [0, 1, 5, 7]),
  (13, [1, 6, 7, 0]),
  (11, [0, 2, 3, 4]),
  (11, [0, 2, 3, 5]),
  (3, [0, 2, 3, 6]),
  (3, [0, 2, 3, 7]),
  (11, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (12, [0, 6, 7, 2]),
  (11, [0, 3, 4, 5]),
  (3, [0, 3, 4, 6]),
  (3, [0, 3, 4, 7]),
  (3, [0, 3, 5, 6]),
  (3, [0, 3, 5, 7]),
  (12, [0, 6, 7, 3]),
  (3, [0, 4, 5, 6]),
  (3, [0, 4, 5, 7]),
  (12, [0, 6, 7, 4]),
  (12, [0, 6, 7, 5]),
  (0, [1, 2, 3, 4]),
  (0, [1, 2, 3, 5]),
  (1, [1, 6, 2, 3]),
  (0, [1, 2, 3, 7]),
  (0, [1, 2, 4, 5]),
  (1, [1, 6, 2, 4]),
  (0, [1, 2, 4, 7]),
  (1, [1, 6, 2, 5]),
  (0, [1, 2, 5, 7]),
  (3, [6, 1, 7, 2]),
  (0, [1, 3, 4, 5]),
  (1, [1, 6, 3, 4]),
  (0, [1, 3, 4, 7]),
  (1, [1, 6, 3, 5]),
  (0, [1, 3, 5, 7]),
  (3, [6, 1, 7, 3]),
  (1, [1, 6, 4, 5]),
  (0, [1, 4, 5, 7]),
  (3, [6, 1, 7, 4]),
  (3, [6, 1, 7, 5]),
  (0, [2, 3, 4, 5]),
  (0, [2, 3, 4, 6]),
  (0, [2, 3, 4, 7]),
  (0, [2, 3, 5, 6]),
  (0, [2, 3, 5, 7]),
  (1, [6, 7, 2, 3]),
  (0, [2, 4, 5, 6]),
  (0, [2, 4, 5, 7]),
  (1, [6, 7, 2, 4]),
  (1, [6, 7, 2, 5]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (1, [6, 7, 3, 4]),
  (1, [6, 7, 3, 5]),
  (1, [6, 7, 4, 5])
]
theorem tagsOK40_4 : checkFootprintTags host40 4 tags40_4 = true := by decide +kernel
theorem tagLabelsOK40_4 : checkTagLabels models4 tags40_4 = true := by decide +kernel

def tags40_5 : List (RootTag 8) := [
  (75, [0, 1, 2, 3, 4]),
  (75, [0, 1, 2, 3, 5]),
  (77, [0, 1, 6, 2, 3]),
  (11, [0, 1, 2, 3, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 1, 6, 2, 4]),
  (11, [0, 1, 2, 4, 7]),
  (77, [0, 1, 6, 2, 5]),
  (11, [0, 1, 2, 5, 7]),
  (86, [0, 6, 1, 7, 2]),
  (75, [0, 1, 3, 4, 5]),
  (77, [0, 1, 6, 3, 4]),
  (11, [0, 1, 3, 4, 7]),
  (77, [0, 1, 6, 3, 5]),
  (11, [0, 1, 3, 5, 7]),
  (86, [0, 6, 1, 7, 3]),
  (77, [0, 1, 6, 4, 5]),
  (11, [0, 1, 4, 5, 7]),
  (86, [0, 6, 1, 7, 4]),
  (86, [0, 6, 1, 7, 5]),
  (75, [0, 2, 3, 4, 5]),
  (11, [0, 2, 3, 4, 6]),
  (11, [0, 2, 3, 4, 7]),
  (11, [0, 2, 3, 5, 6]),
  (11, [0, 2, 3, 5, 7]),
  (76, [0, 6, 7, 2, 3]),
  (11, [0, 2, 4, 5, 6]),
  (11, [0, 2, 4, 5, 7]),
  (76, [0, 6, 7, 2, 4]),
  (76, [0, 6, 7, 2, 5]),
  (11, [0, 3, 4, 5, 6]),
  (11, [0, 3, 4, 5, 7]),
  (76, [0, 6, 7, 3, 4]),
  (76, [0, 6, 7, 3, 5]),
  (76, [0, 6, 7, 4, 5]),
  (0, [1, 2, 3, 4, 5]),
  (1, [1, 6, 2, 3, 4]),
  (0, [1, 2, 3, 4, 7]),
  (1, [1, 6, 2, 3, 5]),
  (0, [1, 2, 3, 5, 7]),
  (3, [6, 1, 7, 2, 3]),
  (1, [1, 6, 2, 4, 5]),
  (0, [1, 2, 4, 5, 7]),
  (3, [6, 1, 7, 2, 4]),
  (3, [6, 1, 7, 2, 5]),
  (1, [1, 6, 3, 4, 5]),
  (0, [1, 3, 4, 5, 7]),
  (3, [6, 1, 7, 3, 4]),
  (3, [6, 1, 7, 3, 5]),
  (3, [6, 1, 7, 4, 5]),
  (0, [2, 3, 4, 5, 6]),
  (0, [2, 3, 4, 5, 7]),
  (1, [6, 7, 2, 3, 4]),
  (1, [6, 7, 2, 3, 5]),
  (1, [6, 7, 2, 4, 5]),
  (1, [6, 7, 3, 4, 5])
]
theorem tagsOK40_5 : checkFootprintTags host40 5 tags40_5 = true := by decide +kernel
theorem tagLabelsOK40_5 : checkTagLabels models5 tags40_5 = true := by decide +kernel

def tags40_6 : List (RootTag 8) := [
  (1099, [0, 1, 2, 3, 4, 5]),
  (1101, [0, 1, 6, 2, 3, 4]),
  (75, [0, 1, 2, 3, 4, 7]),
  (1101, [0, 1, 6, 2, 3, 5]),
  (75, [0, 1, 2, 3, 5, 7]),
  (1110, [0, 6, 1, 7, 2, 3]),
  (1101, [0, 1, 6, 2, 4, 5]),
  (75, [0, 1, 2, 4, 5, 7]),
  (1110, [0, 6, 1, 7, 2, 4]),
  (1110, [0, 6, 1, 7, 2, 5]),
  (1101, [0, 1, 6, 3, 4, 5]),
  (75, [0, 1, 3, 4, 5, 7]),
  (1110, [0, 6, 1, 7, 3, 4]),
  (1110, [0, 6, 1, 7, 3, 5]),
  (1110, [0, 6, 1, 7, 4, 5]),
  (75, [0, 2, 3, 4, 5, 6]),
  (75, [0, 2, 3, 4, 5, 7]),
  (1100, [0, 6, 7, 2, 3, 4]),
  (1100, [0, 6, 7, 2, 3, 5]),
  (1100, [0, 6, 7, 2, 4, 5]),
  (1100, [0, 6, 7, 3, 4, 5]),
  (1, [1, 6, 2, 3, 4, 5]),
  (0, [1, 2, 3, 4, 5, 7]),
  (3, [6, 1, 7, 2, 3, 4]),
  (3, [6, 1, 7, 2, 3, 5]),
  (3, [6, 1, 7, 2, 4, 5]),
  (3, [6, 1, 7, 3, 4, 5]),
  (1, [6, 7, 2, 3, 4, 5])
]
theorem tagsOK40_6 : checkFootprintTags host40 6 tags40_6 = true := by decide +kernel
theorem tagLabelsOK40_6 : checkTagLabels models6 tags40_6 = true := by decide +kernel

theorem valueTagged40_0 : bTagged0 host40 tags40_4 tags40_5 tags40_6 = -146660504601600000000000 := by decide +kernel
theorem valueTagged40_2 : bTagged2 host40 tags40_4 tags40_5 tags40_6 = 2633769879840000000000000 := by decide +kernel
theorem valueTagged40_3 : bTagged3 host40 tags40_4 tags40_5 tags40_6 = 0 := by decide +kernel
theorem valueTagged40_5 : bTagged5 host40 tags40_4 tags40_5 tags40_6 = 976818995995609572105600 := by decide +kernel
theorem valueTagged40_6 : bTagged6 host40 tags40_4 tags40_5 tags40_6 = 0 := by decide +kernel
theorem valueTagged40_7 : bTagged7 host40 tags40_4 tags40_5 tags40_6 = -3100990820541705660672000 := by decide +kernel
theorem valueTagged40_8 : bTagged8 host40 tags40_4 tags40_5 tags40_6 = 0 := by decide +kernel
theorem valueTagged40_9 : bTagged9 host40 tags40_4 tags40_5 tags40_6 = 0 := by decide +kernel
theorem valueTagged40_10 : bTagged10 host40 tags40_4 tags40_5 tags40_6 = 0 := by decide +kernel
theorem valueTagged40_11 : bTagged11 host40 tags40_4 tags40_5 tags40_6 = 0 := by decide +kernel
theorem valueTagged40_12 : bTagged12 host40 tags40_4 tags40_5 tags40_6 = 0 := by decide +kernel
theorem valueTagged40_13 : bTagged13 host40 tags40_4 tags40_5 tags40_6 = 0 := by decide +kernel
theorem valueTagged40_14 : bTagged14 host40 tags40_4 tags40_5 tags40_6 = -3493521370168245243820800 := by decide +kernel
theorem valueTagged40_15 : bTagged15 host40 tags40_4 tags40_5 tags40_6 = -6966430311859629200985600 := by decide +kernel
theorem valueTagged40_16 : bTagged16 host40 tags40_4 tags40_5 tags40_6 = 8073345623684797282406400 := by decide +kernel
theorem valueTagged40_17 : bTagged17 host40 tags40_4 tags40_5 tags40_6 = -690380170147803791424000 := by decide +kernel
theorem valueTagged40_18 : bTagged18 host40 tags40_4 tags40_5 tags40_6 = 3551508978896376946051200 := by decide +kernel
theorem valueTagged40_19 : bTagged19 host40 tags40_4 tags40_5 tags40_6 = 557745937547479923120000 := by decide +kernel
end Erdos23Certificate103R1H8Core
