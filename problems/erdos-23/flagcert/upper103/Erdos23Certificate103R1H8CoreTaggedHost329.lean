import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags329_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (13, [0, 1, 7, 2]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (11, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (13, [0, 1, 4, 6]),
  (11, [1, 0, 4, 7]),
  (13, [0, 1, 5, 6]),
  (11, [1, 0, 5, 7]),
  (13, [0, 1, 7, 6]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (13, [0, 2, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (3, [2, 0, 5, 7]),
  (3, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (1, [0, 6, 3, 4]),
  (0, [0, 3, 4, 7]),
  (1, [0, 6, 3, 5]),
  (0, [0, 3, 5, 7]),
  (1, [0, 6, 3, 7]),
  (1, [0, 6, 4, 5]),
  (0, [0, 4, 5, 7]),
  (1, [0, 6, 4, 7]),
  (1, [0, 6, 5, 7]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (3, [3, 1, 2, 6]),
  (13, [1, 3, 2, 7]),
  (30, [1, 2, 4, 5]),
  (3, [4, 1, 2, 6]),
  (13, [1, 4, 2, 7]),
  (3, [5, 1, 2, 6]),
  (13, [1, 5, 2, 7]),
  (1, [1, 7, 2, 6]),
  (11, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (11, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (11, [1, 3, 5, 7]),
  (3, [1, 3, 7, 6]),
  (3, [1, 4, 5, 6]),
  (11, [1, 4, 5, 7]),
  (3, [1, 4, 7, 6]),
  (3, [1, 5, 7, 6]),
  (11, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (3, [2, 3, 5, 6]),
  (3, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK329_4 : checkFootprintTags host329 4 tags329_4 = true := by decide +kernel
theorem tagLabelsOK329_4 : checkTagLabels models4 tags329_4 = true := by decide +kernel

def tags329_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (94, [0, 3, 1, 2, 6]),
  (94, [1, 2, 0, 3, 7]),
  (222, [1, 2, 0, 4, 5]),
  (94, [0, 4, 1, 2, 6]),
  (94, [1, 2, 0, 4, 7]),
  (94, [0, 5, 1, 2, 6]),
  (94, [1, 2, 0, 5, 7]),
  (77, [0, 1, 7, 2, 6]),
  (75, [1, 0, 3, 4, 5]),
  (77, [1, 0, 6, 3, 4]),
  (75, [1, 0, 3, 4, 7]),
  (77, [1, 0, 6, 3, 5]),
  (75, [1, 0, 3, 5, 7]),
  (77, [1, 0, 6, 3, 7]),
  (77, [1, 0, 6, 4, 5]),
  (75, [1, 0, 4, 5, 7]),
  (77, [1, 0, 6, 4, 7]),
  (77, [1, 0, 6, 5, 7]),
  (75, [2, 0, 3, 4, 5]),
  (77, [2, 0, 6, 3, 4]),
  (11, [2, 0, 3, 4, 7]),
  (77, [2, 0, 6, 3, 5]),
  (11, [2, 0, 3, 5, 7]),
  (13, [0, 2, 3, 6, 7]),
  (77, [2, 0, 6, 4, 5]),
  (11, [2, 0, 4, 5, 7]),
  (13, [0, 2, 4, 6, 7]),
  (13, [0, 2, 5, 6, 7]),
  (1, [0, 6, 3, 4, 5]),
  (0, [0, 3, 4, 5, 7]),
  (1, [0, 6, 3, 4, 7]),
  (1, [0, 6, 3, 5, 7]),
  (1, [0, 6, 4, 5, 7]),
  (222, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (94, [1, 2, 3, 4, 7]),
  (30, [1, 2, 3, 5, 6]),
  (94, [1, 2, 3, 5, 7]),
  (13, [1, 3, 2, 7, 6]),
  (30, [1, 2, 4, 5, 6]),
  (94, [1, 2, 4, 5, 7]),
  (13, [1, 4, 2, 7, 6]),
  (13, [1, 5, 2, 7, 6]),
  (11, [1, 3, 4, 5, 6]),
  (75, [1, 3, 4, 5, 7]),
  (11, [1, 3, 4, 7, 6]),
  (11, [1, 3, 5, 7, 6]),
  (11, [1, 4, 5, 7, 6]),
  (11, [2, 3, 4, 5, 6]),
  (11, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (3, [2, 3, 5, 6, 7]),
  (3, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK329_5 : checkFootprintTags host329 5 tags329_5 = true := by decide +kernel
theorem tagLabelsOK329_5 : checkTagLabels models5 tags329_5 = true := by decide +kernel

def tags329_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3302, [1, 2, 0, 6, 3, 4]),
  (1246, [1, 2, 0, 3, 4, 7]),
  (3302, [1, 2, 0, 6, 3, 5]),
  (1246, [1, 2, 0, 3, 5, 7]),
  (1197, [0, 1, 3, 2, 7, 6]),
  (3302, [1, 2, 0, 6, 4, 5]),
  (1246, [1, 2, 0, 4, 5, 7]),
  (1197, [0, 1, 4, 2, 7, 6]),
  (1197, [0, 1, 5, 2, 7, 6]),
  (1101, [1, 0, 6, 3, 4, 5]),
  (1099, [1, 0, 3, 4, 5, 7]),
  (1101, [1, 0, 6, 3, 4, 7]),
  (1101, [1, 0, 6, 3, 5, 7]),
  (1101, [1, 0, 6, 4, 5, 7]),
  (1101, [2, 0, 6, 3, 4, 5]),
  (75, [2, 0, 3, 4, 5, 7]),
  (77, [2, 0, 6, 3, 4, 7]),
  (77, [2, 0, 6, 3, 5, 7]),
  (77, [2, 0, 6, 4, 5, 7]),
  (1, [0, 6, 3, 4, 5, 7]),
  (222, [1, 2, 3, 4, 5, 6]),
  (1246, [1, 2, 3, 4, 5, 7]),
  (94, [1, 2, 3, 4, 7, 6]),
  (94, [1, 2, 3, 5, 7, 6]),
  (94, [1, 2, 4, 5, 7, 6]),
  (75, [1, 3, 4, 5, 7, 6]),
  (11, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK329_6 : checkFootprintTags host329 6 tags329_6 = true := by decide +kernel
theorem tagLabelsOK329_6 : checkTagLabels models6 tags329_6 = true := by decide +kernel

theorem valueTagged329_0 : bTagged0 host329 tags329_4 tags329_5 tags329_6 = 6773433190041600000000000 := by decide +kernel
theorem valueTagged329_1 : bTagged1 host329 tags329_4 tags329_5 tags329_6 = -268429295616000000000000 := by decide +kernel
theorem valueTagged329_2 : bTagged2 host329 tags329_4 tags329_5 tags329_6 = 124698595392000000000000 := by decide +kernel
theorem valueTagged329_3 : bTagged3 host329 tags329_4 tags329_5 tags329_6 = 4514661723405915044479680 := by decide +kernel
theorem valueTagged329_4 : bTagged4 host329 tags329_4 tags329_5 tags329_6 = 0 := by decide +kernel
theorem valueTagged329_5 : bTagged5 host329 tags329_4 tags329_5 tags329_6 = -546689534885439562598400 := by decide +kernel
theorem valueTagged329_6 : bTagged6 host329 tags329_4 tags329_5 tags329_6 = -9900169092628132278816000 := by decide +kernel
theorem valueTagged329_7 : bTagged7 host329 tags329_4 tags329_5 tags329_6 = -7018583918276332009843200 := by decide +kernel
theorem valueTagged329_8 : bTagged8 host329 tags329_4 tags329_5 tags329_6 = 0 := by decide +kernel
theorem valueTagged329_9 : bTagged9 host329 tags329_4 tags329_5 tags329_6 = 0 := by decide +kernel
theorem valueTagged329_10 : bTagged10 host329 tags329_4 tags329_5 tags329_6 = -505084868374720801536000 := by decide +kernel
theorem valueTagged329_11 : bTagged11 host329 tags329_4 tags329_5 tags329_6 = 13484489506266552404601600 := by decide +kernel
theorem valueTagged329_12 : bTagged12 host329 tags329_4 tags329_5 tags329_6 = -6796024743572125875417600 := by decide +kernel
theorem valueTagged329_13 : bTagged13 host329 tags329_4 tags329_5 tags329_6 = 522073222887325239417600 := by decide +kernel
theorem valueTagged329_14 : bTagged14 host329 tags329_4 tags329_5 tags329_6 = 1142606507834005793632800 := by decide +kernel
theorem valueTagged329_15 : bTagged15 host329 tags329_4 tags329_5 tags329_6 = 0 := by decide +kernel
theorem valueTagged329_16 : bTagged16 host329 tags329_4 tags329_5 tags329_6 = -707772307276800000000000 := by decide +kernel
theorem valueTagged329_17 : bTagged17 host329 tags329_4 tags329_5 tags329_6 = 759519721714684980960000 := by decide +kernel
theorem valueTagged329_18 : bTagged18 host329 tags329_4 tags329_5 tags329_6 = 463755792296746674086400 := by decide +kernel
theorem valueTagged329_19 : bTagged19 host329 tags329_4 tags329_5 tags329_6 = -2100865402334373638690880 := by decide +kernel
end Erdos23Certificate103R1H8Core
