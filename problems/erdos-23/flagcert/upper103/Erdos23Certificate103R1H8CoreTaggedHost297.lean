import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags297_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 1, 4, 5]),
  (3, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (3, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [0, 5, 3, 4]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (1, [0, 5, 3, 6]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (1, [0, 5, 4, 6]),
  (1, [0, 5, 4, 7]),
  (0, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [4, 1, 2, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (1, [1, 4, 5, 6]),
  (1, [1, 4, 5, 7]),
  (1, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [2, 4, 5, 6]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK297_4 : checkFootprintTags host297 4 tags297_4 = true := by decide +kernel
theorem tagLabelsOK297_4 : checkTagLabels models4 tags297_4 = true := by decide +kernel

def tags297_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 4, 1, 2, 5]),
  (30, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (11, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [1, 0, 5, 3, 4]),
  (11, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (13, [0, 1, 3, 5, 6]),
  (13, [0, 1, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (13, [0, 1, 4, 5, 6]),
  (13, [0, 1, 4, 5, 7]),
  (3, [1, 0, 4, 6, 7]),
  (3, [0, 1, 5, 6, 7]),
  (77, [2, 0, 5, 3, 4]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (13, [0, 2, 3, 5, 6]),
  (13, [0, 2, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (13, [0, 2, 4, 5, 6]),
  (13, [0, 2, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (3, [0, 2, 5, 6, 7]),
  (1, [0, 5, 3, 4, 6]),
  (1, [0, 5, 3, 4, 7]),
  (0, [0, 3, 4, 6, 7]),
  (1, [0, 5, 3, 6, 7]),
  (1, [0, 5, 4, 6, 7]),
  (30, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (3, [4, 1, 2, 5, 6]),
  (3, [4, 1, 2, 5, 7]),
  (3, [4, 1, 2, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (3, [1, 3, 4, 5, 6]),
  (3, [1, 3, 4, 5, 7]),
  (3, [1, 3, 4, 6, 7]),
  (1, [1, 3, 5, 6, 7]),
  (1, [1, 4, 5, 6, 7]),
  (3, [2, 3, 4, 5, 6]),
  (3, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK297_5 : checkFootprintTags host297 5 tags297_5 = true := by decide +kernel
theorem tagLabelsOK297_5 : checkTagLabels models5 tags297_5 = true := by decide +kernel

def tags297_6 : List (RootTag 8) := [
  (3302, [1, 2, 0, 5, 3, 4]),
  (222, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (94, [0, 3, 1, 2, 5, 6]),
  (94, [0, 3, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (94, [0, 4, 1, 2, 5, 6]),
  (94, [0, 4, 1, 2, 5, 7]),
  (30, [0, 4, 1, 2, 6, 7]),
  (11, [0, 1, 2, 5, 6, 7]),
  (77, [1, 0, 5, 3, 4, 6]),
  (77, [1, 0, 5, 3, 4, 7]),
  (11, [1, 0, 3, 4, 6, 7]),
  (13, [0, 1, 3, 5, 6, 7]),
  (13, [0, 1, 4, 5, 6, 7]),
  (77, [2, 0, 5, 3, 4, 6]),
  (77, [2, 0, 5, 3, 4, 7]),
  (11, [2, 0, 3, 4, 6, 7]),
  (13, [0, 2, 3, 5, 6, 7]),
  (13, [0, 2, 4, 5, 6, 7]),
  (1, [0, 5, 3, 4, 6, 7]),
  (30, [1, 2, 3, 4, 5, 6]),
  (30, [1, 2, 3, 4, 5, 7]),
  (30, [1, 2, 3, 4, 6, 7]),
  (3, [3, 1, 2, 5, 6, 7]),
  (3, [4, 1, 2, 5, 6, 7]),
  (3, [1, 3, 4, 5, 6, 7]),
  (3, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK297_6 : checkFootprintTags host297 6 tags297_6 = true := by decide +kernel
theorem tagLabelsOK297_6 : checkTagLabels models6 tags297_6 = true := by decide +kernel

theorem valueTagged297_0 : bTagged0 host297 tags297_4 tags297_5 tags297_6 = -3761860836096000000000000 := by decide +kernel
theorem valueTagged297_1 : bTagged1 host297 tags297_4 tags297_5 tags297_6 = 367440101376000000000000 := by decide +kernel
theorem valueTagged297_2 : bTagged2 host297 tags297_4 tags297_5 tags297_6 = 0 := by decide +kernel
theorem valueTagged297_3 : bTagged3 host297 tags297_4 tags297_5 tags297_6 = 2000106685146176705364480 := by decide +kernel
theorem valueTagged297_4 : bTagged4 host297 tags297_4 tags297_5 tags297_6 = 0 := by decide +kernel
theorem valueTagged297_5 : bTagged5 host297 tags297_4 tags297_5 tags297_6 = 5435005565539978358918400 := by decide +kernel
theorem valueTagged297_6 : bTagged6 host297 tags297_4 tags297_5 tags297_6 = -2898250577460967001702400 := by decide +kernel
theorem valueTagged297_7 : bTagged7 host297 tags297_4 tags297_5 tags297_6 = -8201689093960307964633600 := by decide +kernel
theorem valueTagged297_8 : bTagged8 host297 tags297_4 tags297_5 tags297_6 = 0 := by decide +kernel
theorem valueTagged297_9 : bTagged9 host297 tags297_4 tags297_5 tags297_6 = 0 := by decide +kernel
theorem valueTagged297_10 : bTagged10 host297 tags297_4 tags297_5 tags297_6 = -1000673010329205696307200 := by decide +kernel
theorem valueTagged297_11 : bTagged11 host297 tags297_4 tags297_5 tags297_6 = 0 := by decide +kernel
theorem valueTagged297_12 : bTagged12 host297 tags297_4 tags297_5 tags297_6 = 1968936399035094652876800 := by decide +kernel
theorem valueTagged297_13 : bTagged13 host297 tags297_4 tags297_5 tags297_6 = 0 := by decide +kernel
theorem valueTagged297_14 : bTagged14 host297 tags297_4 tags297_5 tags297_6 = 5343477619434513525196800 := by decide +kernel
theorem valueTagged297_15 : bTagged15 host297 tags297_4 tags297_5 tags297_6 = -8409442085435652978614400 := by decide +kernel
theorem valueTagged297_16 : bTagged16 host297 tags297_4 tags297_5 tags297_6 = 0 := by decide +kernel
theorem valueTagged297_17 : bTagged17 host297 tags297_4 tags297_5 tags297_6 = -115353062457800843627520 := by decide +kernel
theorem valueTagged297_18 : bTagged18 host297 tags297_4 tags297_5 tags297_6 = 4458153509096532384360000 := by decide +kernel
theorem valueTagged297_19 : bTagged19 host297 tags297_4 tags297_5 tags297_6 = 4755980849567693129967360 := by decide +kernel
end Erdos23Certificate103R1H8Core
