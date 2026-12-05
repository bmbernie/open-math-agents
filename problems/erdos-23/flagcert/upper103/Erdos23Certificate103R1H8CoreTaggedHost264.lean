import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags264_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (11, [0, 1, 2, 6]),
  (13, [0, 2, 7, 1]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (3, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (11, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (13, [0, 2, 3, 6]),
  (11, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (11, [0, 2, 4, 6]),
  (13, [0, 2, 7, 4]),
  (3, [0, 2, 6, 5]),
  (3, [2, 0, 7, 5]),
  (13, [0, 2, 7, 6]),
  (3, [4, 0, 5, 3]),
  (3, [0, 4, 6, 3]),
  (1, [0, 4, 3, 7]),
  (1, [0, 6, 3, 5]),
  (0, [0, 3, 5, 7]),
  (1, [0, 6, 3, 7]),
  (13, [0, 4, 5, 6]),
  (3, [4, 0, 5, 7]),
  (3, [0, 4, 6, 7]),
  (1, [0, 6, 5, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (3, [3, 1, 2, 6]),
  (13, [2, 3, 1, 7]),
  (3, [5, 1, 4, 2]),
  (0, [1, 2, 4, 6]),
  (1, [2, 7, 1, 4]),
  (1, [1, 5, 2, 6]),
  (12, [1, 2, 7, 5]),
  (1, [2, 7, 1, 6]),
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
  (1, [2, 3, 4, 6]),
  (3, [2, 3, 7, 4]),
  (1, [2, 3, 5, 6]),
  (3, [2, 3, 7, 5]),
  (3, [2, 3, 7, 6]),
  (1, [4, 5, 2, 6]),
  (12, [2, 4, 5, 7]),
  (1, [2, 7, 4, 6]),
  (1, [2, 7, 5, 6]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK264_4 : checkFootprintTags host264 4 tags264_4 = true := by decide +kernel
theorem tagLabelsOK264_4 : checkTagLabels models4 tags264_4 = true := by decide +kernel

def tags264_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [0, 3, 1, 2, 6]),
  (94, [2, 1, 0, 3, 7]),
  (94, [0, 5, 1, 4, 2]),
  (75, [0, 1, 2, 4, 6]),
  (77, [0, 2, 7, 1, 4]),
  (77, [0, 1, 5, 2, 6]),
  (86, [1, 2, 0, 7, 5]),
  (77, [0, 2, 7, 1, 6]),
  (94, [1, 4, 0, 5, 3]),
  (77, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (77, [1, 0, 6, 3, 5]),
  (11, [1, 0, 3, 5, 7]),
  (13, [0, 1, 3, 6, 7]),
  (94, [0, 5, 1, 4, 6]),
  (30, [0, 5, 1, 4, 7]),
  (11, [0, 1, 4, 6, 7]),
  (13, [0, 1, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (77, [0, 2, 3, 4, 6]),
  (77, [2, 0, 4, 3, 7]),
  (13, [0, 2, 3, 6, 5]),
  (11, [2, 0, 3, 7, 5]),
  (77, [2, 0, 6, 3, 7]),
  (77, [0, 4, 5, 2, 6]),
  (86, [2, 4, 0, 5, 7]),
  (77, [0, 2, 7, 4, 6]),
  (13, [0, 2, 7, 6, 5]),
  (13, [0, 4, 5, 6, 3]),
  (3, [4, 0, 5, 3, 7]),
  (3, [0, 4, 6, 3, 7]),
  (1, [0, 6, 3, 5, 7]),
  (13, [0, 4, 5, 6, 7]),
  (86, [3, 5, 1, 4, 2]),
  (3, [3, 1, 2, 4, 6]),
  (13, [2, 3, 1, 7, 4]),
  (13, [1, 3, 2, 5, 6]),
  (86, [1, 2, 3, 7, 5]),
  (13, [2, 3, 1, 7, 6]),
  (3, [5, 1, 4, 2, 6]),
  (76, [5, 2, 7, 1, 4]),
  (1, [2, 7, 1, 4, 6]),
  (12, [1, 2, 7, 5, 6]),
  (13, [1, 5, 4, 3, 6]),
  (13, [1, 5, 4, 3, 7]),
  (1, [1, 3, 4, 6, 7]),
  (3, [1, 3, 5, 6, 7]),
  (3, [5, 1, 4, 6, 7]),
  (12, [2, 4, 5, 3, 6]),
  (76, [2, 4, 5, 3, 7]),
  (3, [2, 3, 7, 4, 6]),
  (3, [2, 3, 7, 5, 6]),
  (12, [2, 4, 5, 7, 6]),
  (1, [4, 5, 3, 6, 7])
]
theorem tagsOK264_5 : checkFootprintTags host264 5 tags264_5 = true := by decide +kernel
theorem tagLabelsOK264_5 : checkTagLabels models5 tags264_5 = true := by decide +kernel

def tags264_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (1118, [0, 3, 1, 2, 4, 6]),
  (1197, [0, 2, 3, 1, 7, 4]),
  (1197, [0, 1, 3, 2, 5, 6]),
  (1182, [1, 2, 0, 3, 7, 5]),
  (1197, [0, 2, 3, 1, 7, 6]),
  (1118, [0, 5, 1, 4, 2, 6]),
  (3298, [0, 5, 2, 7, 1, 4]),
  (1101, [0, 2, 7, 1, 4, 6]),
  (1187, [0, 1, 2, 7, 5, 6]),
  (1197, [0, 1, 5, 4, 3, 6]),
  (94, [1, 4, 0, 5, 3, 7]),
  (77, [0, 1, 3, 4, 6, 7]),
  (77, [1, 0, 6, 3, 5, 7]),
  (94, [0, 5, 1, 4, 6, 7]),
  (1187, [0, 2, 4, 5, 3, 6]),
  (1110, [2, 4, 0, 5, 3, 7]),
  (1109, [0, 2, 3, 7, 4, 6]),
  (77, [2, 0, 6, 3, 7, 5]),
  (1187, [0, 2, 4, 5, 7, 6]),
  (13, [0, 4, 5, 6, 3, 7]),
  (86, [3, 5, 1, 4, 2, 6]),
  (1196, [2, 5, 1, 3, 4, 7]),
  (13, [2, 3, 1, 7, 4, 6]),
  (86, [1, 2, 3, 7, 5, 6]),
  (76, [5, 2, 7, 1, 4, 6]),
  (13, [1, 5, 4, 3, 6, 7]),
  (76, [2, 4, 5, 3, 7, 6])
]
theorem tagsOK264_6 : checkFootprintTags host264 6 tags264_6 = true := by decide +kernel
theorem tagLabelsOK264_6 : checkTagLabels models6 tags264_6 = true := by decide +kernel

theorem valueTagged264_0 : bTagged0 host264 tags264_4 tags264_5 tags264_6 = 2460788233344000000000000 := by decide +kernel
theorem valueTagged264_1 : bTagged1 host264 tags264_4 tags264_5 tags264_6 = 0 := by decide +kernel
theorem valueTagged264_2 : bTagged2 host264 tags264_4 tags264_5 tags264_6 = 484626870144000000000000 := by decide +kernel
theorem valueTagged264_3 : bTagged3 host264 tags264_4 tags264_5 tags264_6 = 0 := by decide +kernel
theorem valueTagged264_4 : bTagged4 host264 tags264_4 tags264_5 tags264_6 = 0 := by decide +kernel
theorem valueTagged264_5 : bTagged5 host264 tags264_4 tags264_5 tags264_6 = 0 := by decide +kernel
theorem valueTagged264_6 : bTagged6 host264 tags264_4 tags264_5 tags264_6 = -14099204193465659943484800 := by decide +kernel
theorem valueTagged264_7 : bTagged7 host264 tags264_4 tags264_5 tags264_6 = 10139450565863982313785600 := by decide +kernel
theorem valueTagged264_8 : bTagged8 host264 tags264_4 tags264_5 tags264_6 = -3381679983804240343219200 := by decide +kernel
theorem valueTagged264_9 : bTagged9 host264 tags264_4 tags264_5 tags264_6 = 12458029089451995895219200 := by decide +kernel
theorem valueTagged264_10 : bTagged10 host264 tags264_4 tags264_5 tags264_6 = -2277563212574665542172800 := by decide +kernel
theorem valueTagged264_11 : bTagged11 host264 tags264_4 tags264_5 tags264_6 = -1176896190711205047628800 := by decide +kernel
theorem valueTagged264_12 : bTagged12 host264 tags264_4 tags264_5 tags264_6 = -250952049273407813596800 := by decide +kernel
theorem valueTagged264_13 : bTagged13 host264 tags264_4 tags264_5 tags264_6 = 0 := by decide +kernel
theorem valueTagged264_14 : bTagged14 host264 tags264_4 tags264_5 tags264_6 = -1875600717183274324780800 := by decide +kernel
theorem valueTagged264_15 : bTagged15 host264 tags264_4 tags264_5 tags264_6 = 0 := by decide +kernel
theorem valueTagged264_16 : bTagged16 host264 tags264_4 tags264_5 tags264_6 = 190983328360626827894400 := by decide +kernel
theorem valueTagged264_17 : bTagged17 host264 tags264_4 tags264_5 tags264_6 = -525887246321001506559360 := by decide +kernel
theorem valueTagged264_18 : bTagged18 host264 tags264_4 tags264_5 tags264_6 = -138379845100732208454240 := by decide +kernel
theorem valueTagged264_19 : bTagged19 host264 tags264_4 tags264_5 tags264_6 = -2065994807609950238359680 := by decide +kernel
end Erdos23Certificate103R1H8Core
