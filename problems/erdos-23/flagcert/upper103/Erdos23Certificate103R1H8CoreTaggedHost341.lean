import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags341_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (13, [0, 1, 4, 6]),
  (3, [1, 0, 4, 7]),
  (13, [0, 1, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (30, [0, 3, 2, 6]),
  (3, [2, 0, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (3, [2, 0, 5, 7]),
  (3, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (3, [6, 0, 3, 4]),
  (0, [0, 3, 4, 7]),
  (3, [6, 0, 3, 5]),
  (0, [0, 3, 5, 7]),
  (3, [6, 0, 3, 7]),
  (1, [0, 6, 4, 5]),
  (0, [0, 4, 5, 7]),
  (1, [0, 6, 4, 7]),
  (1, [0, 6, 5, 7]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (11, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (30, [1, 2, 4, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (11, [1, 3, 4, 5]),
  (13, [1, 3, 6, 4]),
  (3, [1, 3, 4, 7]),
  (13, [1, 3, 6, 5]),
  (3, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (3, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (1, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (11, [2, 3, 4, 5]),
  (13, [2, 3, 6, 4]),
  (3, [2, 3, 4, 7]),
  (13, [2, 3, 6, 5]),
  (3, [2, 3, 5, 7]),
  (3, [3, 2, 6, 7]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (1, [3, 6, 4, 5]),
  (0, [3, 4, 5, 7]),
  (1, [3, 6, 4, 7]),
  (1, [3, 6, 5, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK341_4 : checkFootprintTags host341 4 tags341_4 = true := by decide +kernel
theorem tagLabelsOK341_4 : checkTagLabels models4 tags341_4 = true := by decide +kernel

def tags341_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (222, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (222, [1, 2, 0, 4, 5]),
  (94, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (94, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (11, [0, 1, 2, 6, 7]),
  (75, [1, 0, 3, 4, 5]),
  (94, [1, 6, 0, 3, 4]),
  (11, [1, 0, 3, 4, 7]),
  (94, [1, 6, 0, 3, 5]),
  (11, [1, 0, 3, 5, 7]),
  (30, [0, 3, 1, 6, 7]),
  (77, [1, 0, 6, 4, 5]),
  (11, [1, 0, 4, 5, 7]),
  (13, [0, 1, 4, 6, 7]),
  (13, [0, 1, 5, 6, 7]),
  (75, [2, 0, 3, 4, 5]),
  (94, [2, 6, 0, 3, 4]),
  (11, [2, 0, 3, 4, 7]),
  (94, [2, 6, 0, 3, 5]),
  (11, [2, 0, 3, 5, 7]),
  (30, [0, 3, 2, 6, 7]),
  (77, [2, 0, 6, 4, 5]),
  (11, [2, 0, 4, 5, 7]),
  (13, [0, 2, 4, 6, 7]),
  (13, [0, 2, 5, 6, 7]),
  (3, [6, 0, 3, 4, 5]),
  (0, [0, 3, 4, 5, 7]),
  (3, [6, 0, 3, 4, 7]),
  (3, [6, 0, 3, 5, 7]),
  (1, [0, 6, 4, 5, 7]),
  (222, [1, 2, 3, 4, 5]),
  (94, [3, 4, 1, 2, 6]),
  (30, [1, 2, 3, 4, 7]),
  (94, [3, 5, 1, 2, 6]),
  (30, [1, 2, 3, 5, 7]),
  (11, [3, 1, 2, 6, 7]),
  (30, [1, 2, 4, 5, 6]),
  (30, [1, 2, 4, 5, 7]),
  (3, [4, 1, 2, 6, 7]),
  (3, [5, 1, 2, 6, 7]),
  (77, [1, 3, 6, 4, 5]),
  (11, [1, 3, 4, 5, 7]),
  (13, [1, 3, 6, 4, 7]),
  (13, [1, 3, 6, 5, 7]),
  (3, [1, 4, 5, 6, 7]),
  (77, [2, 3, 6, 4, 5]),
  (11, [2, 3, 4, 5, 7]),
  (13, [2, 3, 6, 4, 7]),
  (13, [2, 3, 6, 5, 7]),
  (3, [2, 4, 5, 6, 7]),
  (1, [3, 6, 4, 5, 7])
]
theorem tagsOK341_5 : checkFootprintTags host341 5 tags341_5 = true := by decide +kernel
theorem tagLabelsOK341_5 : checkTagLabels models5 tags341_5 = true := by decide +kernel

def tags341_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3576, [0, 3, 4, 1, 2, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (3576, [0, 3, 5, 1, 2, 6]),
  (222, [1, 2, 0, 3, 5, 7]),
  (222, [0, 3, 1, 2, 6, 7]),
  (3302, [1, 2, 0, 6, 4, 5]),
  (222, [1, 2, 0, 4, 5, 7]),
  (94, [0, 4, 1, 2, 6, 7]),
  (94, [0, 5, 1, 2, 6, 7]),
  (1118, [1, 6, 0, 3, 4, 5]),
  (75, [1, 0, 3, 4, 5, 7]),
  (94, [1, 6, 0, 3, 4, 7]),
  (94, [1, 6, 0, 3, 5, 7]),
  (77, [1, 0, 6, 4, 5, 7]),
  (1118, [2, 6, 0, 3, 4, 5]),
  (75, [2, 0, 3, 4, 5, 7]),
  (94, [2, 6, 0, 3, 4, 7]),
  (94, [2, 6, 0, 3, 5, 7]),
  (77, [2, 0, 6, 4, 5, 7]),
  (3, [6, 0, 3, 4, 5, 7]),
  (3302, [1, 2, 3, 6, 4, 5]),
  (222, [1, 2, 3, 4, 5, 7]),
  (94, [3, 4, 1, 2, 6, 7]),
  (94, [3, 5, 1, 2, 6, 7]),
  (30, [1, 2, 4, 5, 6, 7]),
  (77, [1, 3, 6, 4, 5, 7]),
  (77, [2, 3, 6, 4, 5, 7])
]
theorem tagsOK341_6 : checkFootprintTags host341 6 tags341_6 = true := by decide +kernel
theorem tagLabelsOK341_6 : checkTagLabels models6 tags341_6 = true := by decide +kernel

theorem valueTagged341_0 : bTagged0 host341 tags341_4 tags341_5 tags341_6 = 9716745727872000000000000 := by decide +kernel
theorem valueTagged341_1 : bTagged1 host341 tags341_4 tags341_5 tags341_6 = 239826173952000000000000 := by decide +kernel
theorem valueTagged341_2 : bTagged2 host341 tags341_4 tags341_5 tags341_6 = 1051031018304000000000000 := by decide +kernel
theorem valueTagged341_3 : bTagged3 host341 tags341_4 tags341_5 tags341_6 = 4754728829675723885590560 := by decide +kernel
theorem valueTagged341_4 : bTagged4 host341 tags341_4 tags341_5 tags341_6 = 0 := by decide +kernel
theorem valueTagged341_5 : bTagged5 host341 tags341_4 tags341_5 tags341_6 = -13236182536623804057600 := by decide +kernel
theorem valueTagged341_6 : bTagged6 host341 tags341_4 tags341_5 tags341_6 = -5981438993160918120192000 := by decide +kernel
theorem valueTagged341_7 : bTagged7 host341 tags341_4 tags341_5 tags341_6 = 2261700900848123770406400 := by decide +kernel
theorem valueTagged341_8 : bTagged8 host341 tags341_4 tags341_5 tags341_6 = 303362541685364912179200 := by decide +kernel
theorem valueTagged341_9 : bTagged9 host341 tags341_4 tags341_5 tags341_6 = 0 := by decide +kernel
theorem valueTagged341_10 : bTagged10 host341 tags341_4 tags341_5 tags341_6 = -1368468924188174498592000 := by decide +kernel
theorem valueTagged341_11 : bTagged11 host341 tags341_4 tags341_5 tags341_6 = 0 := by decide +kernel
theorem valueTagged341_12 : bTagged12 host341 tags341_4 tags341_5 tags341_6 = -6331696080719336137612800 := by decide +kernel
theorem valueTagged341_13 : bTagged13 host341 tags341_4 tags341_5 tags341_6 = 480506202432000000000000 := by decide +kernel
theorem valueTagged341_14 : bTagged14 host341 tags341_4 tags341_5 tags341_6 = -8654335499226846455884800 := by decide +kernel
theorem valueTagged341_15 : bTagged15 host341 tags341_4 tags341_5 tags341_6 = 4444379507602974251577600 := by decide +kernel
theorem valueTagged341_16 : bTagged16 host341 tags341_4 tags341_5 tags341_6 = 0 := by decide +kernel
theorem valueTagged341_17 : bTagged17 host341 tags341_4 tags341_5 tags341_6 = -483968535061720486016640 := by decide +kernel
theorem valueTagged341_18 : bTagged18 host341 tags341_4 tags341_5 tags341_6 = -1365152029087348096056000 := by decide +kernel
theorem valueTagged341_19 : bTagged19 host341 tags341_4 tags341_5 tags341_6 = 887739884230186641114240 := by decide +kernel
end Erdos23Certificate103R1H8Core
