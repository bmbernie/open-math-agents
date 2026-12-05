import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags242_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 1, 5, 4]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (13, [1, 5, 7, 0]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [0, 2, 4, 5]),
  (13, [0, 2, 6, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (12, [0, 5, 7, 2]),
  (3, [2, 0, 6, 7]),
  (1, [0, 4, 3, 5]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (1, [5, 7, 0, 3]),
  (0, [0, 3, 6, 7]),
  (1, [0, 4, 5, 6]),
  (12, [0, 5, 7, 4]),
  (1, [0, 4, 6, 7]),
  (1, [5, 7, 0, 6]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (3, [3, 1, 2, 7]),
  (1, [1, 5, 2, 4]),
  (1, [2, 6, 1, 4]),
  (0, [1, 2, 4, 7]),
  (12, [1, 2, 6, 5]),
  (3, [5, 1, 7, 2]),
  (1, [2, 6, 1, 7]),
  (3, [1, 3, 5, 4]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (13, [1, 5, 7, 3]),
  (1, [1, 3, 6, 7]),
  (1, [1, 5, 4, 6]),
  (3, [5, 1, 7, 4]),
  (0, [1, 4, 6, 7]),
  (3, [5, 1, 7, 6]),
  (1, [2, 3, 4, 5]),
  (3, [2, 3, 6, 4]),
  (1, [2, 3, 4, 7]),
  (3, [2, 3, 6, 5]),
  (12, [2, 5, 7, 3]),
  (3, [2, 3, 6, 7]),
  (1, [2, 6, 4, 5]),
  (1, [5, 7, 2, 4]),
  (1, [2, 6, 4, 7]),
  (12, [2, 5, 7, 6]),
  (0, [3, 4, 5, 6]),
  (1, [5, 7, 3, 4]),
  (0, [3, 4, 6, 7]),
  (1, [5, 7, 3, 6]),
  (1, [5, 7, 4, 6])
]
theorem tagsOK242_4 : checkFootprintTags host242 4 tags242_4 = true := by decide +kernel
theorem tagLabelsOK242_4 : checkTagLabels models4 tags242_4 = true := by decide +kernel

def tags242_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (77, [0, 1, 5, 2, 4]),
  (77, [0, 2, 6, 1, 4]),
  (11, [0, 1, 2, 4, 7]),
  (86, [1, 2, 0, 6, 5]),
  (86, [0, 5, 1, 7, 2]),
  (13, [0, 2, 6, 1, 7]),
  (77, [1, 0, 4, 3, 5]),
  (13, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (11, [1, 0, 3, 5, 6]),
  (77, [1, 5, 7, 0, 3]),
  (3, [1, 0, 3, 6, 7]),
  (13, [0, 1, 5, 4, 6]),
  (86, [0, 5, 1, 7, 4]),
  (3, [0, 1, 4, 6, 7]),
  (13, [1, 5, 7, 0, 6]),
  (13, [0, 2, 3, 4, 5]),
  (77, [2, 0, 4, 3, 6]),
  (13, [0, 2, 3, 4, 7]),
  (11, [2, 0, 3, 6, 5]),
  (76, [2, 5, 7, 0, 3]),
  (11, [2, 0, 3, 6, 7]),
  (13, [0, 2, 6, 4, 5]),
  (76, [0, 5, 7, 2, 4]),
  (13, [0, 2, 6, 4, 7]),
  (76, [2, 5, 7, 0, 6]),
  (1, [0, 4, 3, 5, 6]),
  (12, [0, 5, 7, 4, 3]),
  (1, [0, 4, 3, 6, 7]),
  (1, [5, 7, 0, 3, 6]),
  (12, [0, 5, 7, 4, 6]),
  (13, [1, 3, 2, 5, 4]),
  (13, [2, 3, 1, 6, 4]),
  (3, [3, 1, 2, 4, 7]),
  (86, [1, 2, 3, 6, 5]),
  (86, [3, 5, 1, 7, 2]),
  (13, [2, 3, 1, 6, 7]),
  (12, [1, 2, 6, 5, 4]),
  (3, [5, 1, 7, 2, 4]),
  (1, [2, 6, 1, 4, 7]),
  (76, [5, 2, 6, 1, 7]),
  (3, [1, 3, 5, 4, 6]),
  (13, [1, 5, 7, 3, 4]),
  (1, [1, 3, 4, 6, 7]),
  (13, [1, 5, 7, 3, 6]),
  (3, [5, 1, 7, 4, 6]),
  (3, [2, 3, 6, 4, 5]),
  (12, [2, 5, 7, 3, 4]),
  (3, [2, 3, 6, 4, 7]),
  (76, [2, 5, 7, 3, 6]),
  (12, [2, 5, 7, 6, 4]),
  (1, [5, 7, 3, 4, 6])
]
theorem tagsOK242_5 : checkFootprintTags host242 5 tags242_5 = true := by decide +kernel
theorem tagLabelsOK242_5 : checkTagLabels models5 tags242_5 = true := by decide +kernel

def tags242_6 : List (RootTag 8) := [
  (1197, [0, 1, 3, 2, 5, 4]),
  (1197, [0, 2, 3, 1, 6, 4]),
  (94, [0, 3, 1, 2, 4, 7]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (3298, [1, 2, 5, 7, 0, 3]),
  (94, [2, 1, 0, 3, 6, 7]),
  (1187, [0, 1, 2, 6, 5, 4]),
  (1110, [0, 5, 1, 7, 2, 4]),
  (77, [0, 2, 6, 1, 4, 7]),
  (1196, [2, 5, 1, 0, 7, 6]),
  (77, [1, 0, 4, 3, 5, 6]),
  (1187, [1, 0, 5, 7, 4, 3]),
  (13, [0, 1, 3, 4, 6, 7]),
  (77, [1, 5, 7, 0, 3, 6]),
  (86, [0, 5, 1, 7, 4, 6]),
  (77, [2, 0, 4, 3, 6, 5]),
  (1185, [0, 2, 5, 7, 3, 4]),
  (77, [2, 0, 4, 3, 6, 7]),
  (1100, [2, 5, 7, 0, 3, 6]),
  (1185, [0, 2, 5, 7, 6, 4]),
  (12, [0, 5, 7, 4, 3, 6]),
  (86, [1, 2, 3, 6, 5, 4]),
  (86, [3, 5, 1, 7, 2, 4]),
  (13, [2, 3, 1, 6, 4, 7]),
  (1196, [2, 5, 1, 3, 7, 6]),
  (76, [5, 2, 6, 1, 7, 4]),
  (13, [1, 5, 7, 3, 4, 6]),
  (76, [2, 5, 7, 3, 6, 4])
]
theorem tagsOK242_6 : checkFootprintTags host242 6 tags242_6 = true := by decide +kernel
theorem tagLabelsOK242_6 : checkTagLabels models6 tags242_6 = true := by decide +kernel

theorem valueTagged242_0 : bTagged0 host242 tags242_4 tags242_5 tags242_6 = -4241469420403200000000000 := by decide +kernel
theorem valueTagged242_1 : bTagged1 host242 tags242_4 tags242_5 tags242_6 = 0 := by decide +kernel
theorem valueTagged242_2 : bTagged2 host242 tags242_4 tags242_5 tags242_6 = 322430240160000000000000 := by decide +kernel
theorem valueTagged242_3 : bTagged3 host242 tags242_4 tags242_5 tags242_6 = 0 := by decide +kernel
theorem valueTagged242_4 : bTagged4 host242 tags242_4 tags242_5 tags242_6 = 0 := by decide +kernel
theorem valueTagged242_5 : bTagged5 host242 tags242_4 tags242_5 tags242_6 = 0 := by decide +kernel
theorem valueTagged242_6 : bTagged6 host242 tags242_4 tags242_5 tags242_6 = 3367053750645119975068800 := by decide +kernel
theorem valueTagged242_7 : bTagged7 host242 tags242_4 tags242_5 tags242_6 = -6175504123922152623686400 := by decide +kernel
theorem valueTagged242_8 : bTagged8 host242 tags242_4 tags242_5 tags242_6 = 0 := by decide +kernel
theorem valueTagged242_9 : bTagged9 host242 tags242_4 tags242_5 tags242_6 = 5600747082213479766513600 := by decide +kernel
theorem valueTagged242_10 : bTagged10 host242 tags242_4 tags242_5 tags242_6 = 3774165382863325404115200 := by decide +kernel
theorem valueTagged242_11 : bTagged11 host242 tags242_4 tags242_5 tags242_6 = 1348980618773448896774400 := by decide +kernel
theorem valueTagged242_12 : bTagged12 host242 tags242_4 tags242_5 tags242_6 = -1246400060407726455878400 := by decide +kernel
theorem valueTagged242_13 : bTagged13 host242 tags242_4 tags242_5 tags242_6 = 0 := by decide +kernel
theorem valueTagged242_14 : bTagged14 host242 tags242_4 tags242_5 tags242_6 = 0 := by decide +kernel
theorem valueTagged242_15 : bTagged15 host242 tags242_4 tags242_5 tags242_6 = -1036512478591860284179200 := by decide +kernel
theorem valueTagged242_16 : bTagged16 host242 tags242_4 tags242_5 tags242_6 = -800269487685224958412800 := by decide +kernel
theorem valueTagged242_17 : bTagged17 host242 tags242_4 tags242_5 tags242_6 = -278279072306292725133120 := by decide +kernel
theorem valueTagged242_18 : bTagged18 host242 tags242_4 tags242_5 tags242_6 = 140838653576355067396800 := by decide +kernel
theorem valueTagged242_19 : bTagged19 host242 tags242_4 tags242_5 tags242_6 = -834072854886498559536960 := by decide +kernel
end Erdos23Certificate103R1H8Core
