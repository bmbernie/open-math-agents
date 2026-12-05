import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags230_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (13, [0, 4, 6, 1]),
  (3, [0, 1, 4, 7]),
  (3, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (12, [0, 6, 7, 1]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (12, [0, 6, 7, 2]),
  (3, [0, 4, 5, 3]),
  (3, [4, 0, 6, 3]),
  (1, [0, 4, 3, 7]),
  (1, [0, 5, 3, 6]),
  (1, [0, 5, 3, 7]),
  (1, [6, 7, 0, 3]),
  (13, [0, 4, 6, 5]),
  (3, [0, 4, 5, 7]),
  (13, [4, 6, 7, 0]),
  (12, [0, 6, 7, 5]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (1, [4, 6, 1, 2]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (1, [6, 7, 1, 2]),
  (1, [1, 3, 4, 5]),
  (12, [1, 4, 6, 3]),
  (1, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (12, [1, 6, 7, 3]),
  (1, [4, 6, 1, 5]),
  (0, [1, 4, 5, 7]),
  (3, [6, 4, 7, 1]),
  (1, [6, 7, 1, 5]),
  (1, [2, 3, 4, 5]),
  (12, [2, 4, 6, 3]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (12, [2, 6, 7, 3]),
  (1, [4, 6, 2, 5]),
  (0, [2, 4, 5, 7]),
  (3, [6, 4, 7, 2]),
  (1, [6, 7, 2, 5]),
  (1, [4, 6, 3, 5]),
  (0, [3, 4, 5, 7]),
  (3, [6, 4, 7, 3]),
  (1, [6, 7, 3, 5]),
  (3, [6, 4, 7, 5])
]
theorem tagsOK230_4 : checkFootprintTags host230 4 tags230_4 = true := by decide +kernel
theorem tagLabelsOK230_4 : checkTagLabels models4 tags230_4 = true := by decide +kernel

def tags230_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 4, 6, 1, 2]),
  (11, [0, 1, 2, 4, 7]),
  (11, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (76, [0, 6, 7, 1, 2]),
  (77, [0, 1, 3, 4, 5]),
  (86, [1, 4, 0, 6, 3]),
  (13, [0, 1, 3, 4, 7]),
  (13, [0, 1, 3, 5, 6]),
  (13, [0, 1, 3, 5, 7]),
  (76, [1, 6, 7, 0, 3]),
  (77, [0, 4, 6, 1, 5]),
  (11, [0, 1, 4, 5, 7]),
  (86, [0, 6, 4, 7, 1]),
  (76, [0, 6, 7, 1, 5]),
  (77, [0, 2, 3, 4, 5]),
  (86, [2, 4, 0, 6, 3]),
  (13, [0, 2, 3, 4, 7]),
  (13, [0, 2, 3, 5, 6]),
  (13, [0, 2, 3, 5, 7]),
  (76, [2, 6, 7, 0, 3]),
  (77, [0, 4, 6, 2, 5]),
  (11, [0, 2, 4, 5, 7]),
  (86, [0, 6, 4, 7, 2]),
  (76, [0, 6, 7, 2, 5]),
  (13, [0, 4, 6, 5, 3]),
  (3, [0, 4, 5, 3, 7]),
  (13, [4, 6, 7, 0, 3]),
  (12, [0, 6, 7, 5, 3]),
  (86, [0, 6, 4, 7, 5]),
  (3, [3, 1, 2, 4, 5]),
  (76, [3, 4, 6, 1, 2]),
  (3, [3, 1, 2, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (76, [3, 6, 7, 1, 2]),
  (1, [4, 6, 1, 2, 5]),
  (0, [1, 2, 4, 5, 7]),
  (3, [6, 4, 7, 1, 2]),
  (1, [6, 7, 1, 2, 5]),
  (12, [1, 4, 6, 3, 5]),
  (1, [1, 3, 4, 5, 7]),
  (76, [6, 1, 3, 4, 7]),
  (12, [1, 6, 7, 3, 5]),
  (3, [6, 4, 7, 1, 5]),
  (12, [2, 4, 6, 3, 5]),
  (1, [2, 3, 4, 5, 7]),
  (76, [6, 2, 3, 4, 7]),
  (12, [2, 6, 7, 3, 5]),
  (3, [6, 4, 7, 2, 5]),
  (3, [6, 4, 7, 3, 5])
]
theorem tagsOK230_5 : checkFootprintTags host230 5 tags230_5 = true := by decide +kernel
theorem tagLabelsOK230_5 : checkTagLabels models5 tags230_5 = true := by decide +kernel

def tags230_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (94, [0, 3, 1, 2, 4, 7]),
  (94, [0, 3, 1, 2, 5, 6]),
  (94, [0, 3, 1, 2, 5, 7]),
  (3296, [0, 3, 6, 7, 1, 2]),
  (1101, [0, 4, 6, 1, 2, 5]),
  (75, [0, 1, 2, 4, 5, 7]),
  (1110, [0, 6, 4, 7, 1, 2]),
  (1100, [0, 6, 7, 1, 2, 5]),
  (1187, [0, 1, 4, 6, 3, 5]),
  (77, [0, 1, 3, 4, 5, 7]),
  (1196, [1, 6, 4, 0, 7, 3]),
  (1185, [0, 1, 6, 7, 3, 5]),
  (1110, [0, 6, 4, 7, 1, 5]),
  (1187, [0, 2, 4, 6, 3, 5]),
  (77, [0, 2, 3, 4, 5, 7]),
  (1196, [2, 6, 4, 0, 7, 3]),
  (1185, [0, 2, 6, 7, 3, 5]),
  (1110, [0, 6, 4, 7, 2, 5]),
  (86, [0, 6, 4, 7, 5, 3]),
  (76, [3, 4, 6, 1, 2, 5]),
  (3, [3, 1, 2, 4, 5, 7]),
  (1108, [3, 6, 4, 7, 1, 2]),
  (76, [3, 6, 7, 1, 2, 5]),
  (3, [6, 4, 7, 1, 2, 5]),
  (76, [6, 1, 3, 4, 7, 5]),
  (76, [6, 2, 3, 4, 7, 5])
]
theorem tagsOK230_6 : checkFootprintTags host230 6 tags230_6 = true := by decide +kernel
theorem tagLabelsOK230_6 : checkTagLabels models6 tags230_6 = true := by decide +kernel

theorem valueTagged230_0 : bTagged0 host230 tags230_4 tags230_5 tags230_6 = -4578863296550400000000000 := by decide +kernel
theorem valueTagged230_1 : bTagged1 host230 tags230_4 tags230_5 tags230_6 = 327835779072000000000000 := by decide +kernel
theorem valueTagged230_2 : bTagged2 host230 tags230_4 tags230_5 tags230_6 = 656872319232000000000000 := by decide +kernel
theorem valueTagged230_3 : bTagged3 host230 tags230_4 tags230_5 tags230_6 = 0 := by decide +kernel
theorem valueTagged230_4 : bTagged4 host230 tags230_4 tags230_5 tags230_6 = 0 := by decide +kernel
theorem valueTagged230_5 : bTagged5 host230 tags230_4 tags230_5 tags230_6 = -1140614036465055135782400 := by decide +kernel
theorem valueTagged230_6 : bTagged6 host230 tags230_4 tags230_5 tags230_6 = -7265148547795109963971200 := by decide +kernel
theorem valueTagged230_7 : bTagged7 host230 tags230_4 tags230_5 tags230_6 = 3247297266021675333004800 := by decide +kernel
theorem valueTagged230_8 : bTagged8 host230 tags230_4 tags230_5 tags230_6 = 2845082540203372779192000 := by decide +kernel
theorem valueTagged230_9 : bTagged9 host230 tags230_4 tags230_5 tags230_6 = -2287465030955312392320000 := by decide +kernel
theorem valueTagged230_10 : bTagged10 host230 tags230_4 tags230_5 tags230_6 = 6521579558073007942176000 := by decide +kernel
theorem valueTagged230_11 : bTagged11 host230 tags230_4 tags230_5 tags230_6 = 0 := by decide +kernel
theorem valueTagged230_12 : bTagged12 host230 tags230_4 tags230_5 tags230_6 = 5923360853359881112656000 := by decide +kernel
theorem valueTagged230_13 : bTagged13 host230 tags230_4 tags230_5 tags230_6 = 0 := by decide +kernel
theorem valueTagged230_14 : bTagged14 host230 tags230_4 tags230_5 tags230_6 = 0 := by decide +kernel
theorem valueTagged230_15 : bTagged15 host230 tags230_4 tags230_5 tags230_6 = -776864972783891727043200 := by decide +kernel
theorem valueTagged230_16 : bTagged16 host230 tags230_4 tags230_5 tags230_6 = -3354928158420961028812800 := by decide +kernel
theorem valueTagged230_17 : bTagged17 host230 tags230_4 tags230_5 tags230_6 = -614387292792762766251840 := by decide +kernel
theorem valueTagged230_18 : bTagged18 host230 tags230_4 tags230_5 tags230_6 = 261280797664121628136800 := by decide +kernel
theorem valueTagged230_19 : bTagged19 host230 tags230_4 tags230_5 tags230_6 = 176698483507053683516160 := by decide +kernel
end Erdos23Certificate103R1H8Core
