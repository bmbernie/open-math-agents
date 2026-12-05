import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags185_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (13, [0, 2, 6, 1]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [1, 3, 6, 0]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (13, [2, 6, 3, 0]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (11, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (3, [2, 0, 6, 7]),
  (1, [3, 4, 0, 5]),
  (3, [3, 4, 6, 0]),
  (1, [3, 4, 0, 7]),
  (1, [3, 6, 0, 5]),
  (0, [0, 3, 5, 7]),
  (1, [3, 6, 0, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (13, [3, 6, 2, 1]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (3, [2, 4, 6, 1]),
  (1, [2, 4, 1, 7]),
  (13, [2, 5, 1, 6]),
  (3, [5, 1, 2, 7]),
  (1, [2, 6, 1, 7]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 3, 6, 5]),
  (3, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (30, [2, 3, 4, 6]),
  (3, [4, 2, 3, 7]),
  (13, [2, 6, 3, 5]),
  (1, [2, 5, 3, 7]),
  (3, [6, 2, 3, 7]),
  (11, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (3, [2, 4, 6, 7]),
  (3, [2, 5, 6, 7]),
  (3, [3, 4, 6, 5]),
  (1, [3, 4, 5, 7]),
  (3, [3, 4, 6, 7]),
  (1, [3, 6, 5, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK185_4 : checkFootprintTags host185 4 tags185_4 = true := by decide +kernel
theorem tagLabelsOK185_4 : checkTagLabels models4 tags185_4 = true := by decide +kernel

def tags185_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (236, [0, 3, 6, 2, 1]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [2, 0, 1, 4, 6]),
  (13, [0, 2, 4, 1, 7]),
  (94, [2, 1, 0, 5, 6]),
  (30, [0, 5, 1, 2, 7]),
  (13, [0, 2, 6, 1, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [3, 1, 0, 4, 6]),
  (13, [1, 3, 4, 0, 7]),
  (77, [1, 3, 6, 0, 5]),
  (11, [1, 0, 3, 5, 7]),
  (13, [1, 3, 6, 0, 7]),
  (3, [1, 0, 5, 4, 6]),
  (3, [1, 0, 5, 4, 7]),
  (1, [0, 1, 4, 6, 7]),
  (3, [1, 0, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (94, [2, 3, 4, 6, 0]),
  (13, [2, 4, 3, 0, 7]),
  (77, [2, 6, 3, 0, 5]),
  (3, [2, 0, 5, 3, 7]),
  (13, [2, 6, 3, 0, 7]),
  (75, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 5, 7]),
  (11, [2, 0, 4, 6, 7]),
  (11, [2, 0, 5, 6, 7]),
  (3, [3, 4, 6, 0, 5]),
  (1, [3, 4, 0, 5, 7]),
  (3, [3, 4, 6, 0, 7]),
  (1, [3, 6, 0, 5, 7]),
  (0, [0, 4, 5, 6, 7]),
  (236, [1, 2, 4, 3, 5]),
  (94, [3, 2, 4, 6, 1]),
  (13, [3, 4, 2, 1, 7]),
  (236, [1, 2, 6, 3, 5]),
  (13, [1, 5, 2, 3, 7]),
  (13, [3, 6, 2, 1, 7]),
  (77, [2, 5, 1, 4, 6]),
  (13, [2, 5, 1, 4, 7]),
  (3, [2, 4, 6, 1, 7]),
  (13, [2, 5, 1, 6, 7]),
  (77, [3, 1, 5, 4, 6]),
  (13, [1, 3, 4, 5, 7]),
  (11, [3, 1, 4, 6, 7]),
  (13, [1, 3, 6, 5, 7]),
  (1, [1, 5, 4, 6, 7]),
  (94, [2, 3, 4, 6, 5]),
  (13, [2, 4, 3, 5, 7]),
  (30, [2, 3, 4, 6, 7]),
  (13, [2, 6, 3, 5, 7]),
  (11, [2, 4, 5, 6, 7]),
  (3, [3, 4, 6, 5, 7])
]
theorem tagsOK185_5 : checkFootprintTags host185 5 tags185_5 = true := by decide +kernel
theorem tagLabelsOK185_5 : checkTagLabels models5 tags185_5 = true := by decide +kernel

def tags185_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [2, 3, 1, 0, 4, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (3308, [1, 2, 6, 3, 0, 5]),
  (94, [1, 2, 0, 5, 3, 7]),
  (236, [0, 3, 6, 2, 1, 7]),
  (1118, [2, 1, 0, 5, 4, 6]),
  (94, [2, 1, 0, 5, 4, 7]),
  (77, [2, 0, 1, 4, 6, 7]),
  (94, [2, 1, 0, 5, 6, 7]),
  (1109, [1, 3, 4, 6, 0, 5]),
  (77, [1, 3, 4, 0, 5, 7]),
  (77, [3, 1, 0, 4, 6, 7]),
  (77, [1, 3, 6, 0, 5, 7]),
  (3, [1, 0, 5, 4, 6, 7]),
  (1118, [2, 3, 4, 6, 0, 5]),
  (77, [2, 4, 3, 0, 5, 7]),
  (94, [2, 3, 4, 6, 0, 7]),
  (77, [2, 6, 3, 0, 5, 7]),
  (75, [2, 0, 4, 5, 6, 7]),
  (3, [3, 4, 6, 0, 5, 7]),
  (3308, [2, 3, 1, 5, 4, 6]),
  (236, [1, 2, 4, 3, 5, 7]),
  (94, [3, 2, 4, 6, 1, 7]),
  (236, [1, 2, 6, 3, 5, 7]),
  (77, [2, 5, 1, 4, 6, 7]),
  (77, [3, 1, 5, 4, 6, 7]),
  (94, [2, 3, 4, 6, 5, 7])
]
theorem tagsOK185_6 : checkFootprintTags host185 6 tags185_6 = true := by decide +kernel
theorem tagLabelsOK185_6 : checkTagLabels models6 tags185_6 = true := by decide +kernel

theorem valueTagged185_0 : bTagged0 host185 tags185_4 tags185_5 tags185_6 = -187200954777600000000000 := by decide +kernel
theorem valueTagged185_1 : bTagged1 host185 tags185_4 tags185_5 tags185_6 = -90209845248000000000000 := by decide +kernel
theorem valueTagged185_2 : bTagged2 host185 tags185_4 tags185_5 tags185_6 = 80163382752000000000000 := by decide +kernel
theorem valueTagged185_3 : bTagged3 host185 tags185_4 tags185_5 tags185_6 = 0 := by decide +kernel
theorem valueTagged185_4 : bTagged4 host185 tags185_4 tags185_5 tags185_6 = 0 := by decide +kernel
theorem valueTagged185_5 : bTagged5 host185 tags185_4 tags185_5 tags185_6 = -17699889656161883750400 := by decide +kernel
theorem valueTagged185_6 : bTagged6 host185 tags185_4 tags185_5 tags185_6 = -16988541319131557451379200 := by decide +kernel
theorem valueTagged185_7 : bTagged7 host185 tags185_4 tags185_5 tags185_6 = 27279380801335095514713600 := by decide +kernel
theorem valueTagged185_8 : bTagged8 host185 tags185_4 tags185_5 tags185_6 = -667875831164710296451200 := by decide +kernel
theorem valueTagged185_9 : bTagged9 host185 tags185_4 tags185_5 tags185_6 = 0 := by decide +kernel
theorem valueTagged185_10 : bTagged10 host185 tags185_4 tags185_5 tags185_6 = 0 := by decide +kernel
theorem valueTagged185_11 : bTagged11 host185 tags185_4 tags185_5 tags185_6 = -10735874816375323108270080 := by decide +kernel
theorem valueTagged185_12 : bTagged12 host185 tags185_4 tags185_5 tags185_6 = 0 := by decide +kernel
theorem valueTagged185_13 : bTagged13 host185 tags185_4 tags185_5 tags185_6 = 1702624627446850437004800 := by decide +kernel
theorem valueTagged185_14 : bTagged14 host185 tags185_4 tags185_5 tags185_6 = 0 := by decide +kernel
theorem valueTagged185_15 : bTagged15 host185 tags185_4 tags185_5 tags185_6 = 0 := by decide +kernel
theorem valueTagged185_16 : bTagged16 host185 tags185_4 tags185_5 tags185_6 = 0 := by decide +kernel
theorem valueTagged185_17 : bTagged17 host185 tags185_4 tags185_5 tags185_6 = -385177429098125683296000 := by decide +kernel
theorem valueTagged185_18 : bTagged18 host185 tags185_4 tags185_5 tags185_6 = -941366393370243744681600 := by decide +kernel
theorem valueTagged185_19 : bTagged19 host185 tags185_4 tags185_5 tags185_6 = 893508800065048440629760 := by decide +kernel
end Erdos23Certificate103R1H8Core
