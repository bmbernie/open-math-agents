import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags226_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (13, [1, 3, 6, 0]),
  (3, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (12, [0, 6, 7, 1]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (13, [2, 3, 6, 0]),
  (3, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (12, [0, 6, 7, 2]),
  (3, [0, 4, 5, 3]),
  (12, [0, 3, 6, 4]),
  (1, [0, 4, 3, 7]),
  (12, [0, 3, 6, 5]),
  (1, [0, 5, 3, 7]),
  (3, [6, 3, 7, 0]),
  (3, [0, 4, 5, 6]),
  (3, [0, 4, 5, 7]),
  (12, [0, 6, 7, 4]),
  (12, [0, 6, 7, 5]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (11, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (1, [6, 7, 1, 2]),
  (1, [1, 3, 4, 5]),
  (3, [3, 1, 6, 4]),
  (1, [1, 3, 4, 7]),
  (3, [3, 1, 6, 5]),
  (1, [1, 3, 5, 7]),
  (13, [3, 6, 7, 1]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (1, [6, 7, 1, 4]),
  (1, [6, 7, 1, 5]),
  (1, [2, 3, 4, 5]),
  (3, [3, 2, 6, 4]),
  (1, [2, 3, 4, 7]),
  (3, [3, 2, 6, 5]),
  (1, [2, 3, 5, 7]),
  (13, [3, 6, 7, 2]),
  (0, [2, 4, 5, 6]),
  (0, [2, 4, 5, 7]),
  (1, [6, 7, 2, 4]),
  (1, [6, 7, 2, 5]),
  (1, [3, 6, 4, 5]),
  (0, [3, 4, 5, 7]),
  (3, [6, 3, 7, 4]),
  (3, [6, 3, 7, 5]),
  (1, [6, 7, 4, 5])
]
theorem tagsOK226_4 : checkFootprintTags host226 4 tags226_4 = true := by decide +kernel
theorem tagLabelsOK226_4 : checkTagLabels models4 tags226_4 = true := by decide +kernel

def tags226_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [3, 0, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (11, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (11, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (76, [0, 6, 7, 1, 2]),
  (77, [0, 1, 3, 4, 5]),
  (86, [0, 3, 1, 6, 4]),
  (13, [0, 1, 3, 4, 7]),
  (86, [0, 3, 1, 6, 5]),
  (13, [0, 1, 3, 5, 7]),
  (86, [1, 6, 3, 7, 0]),
  (11, [0, 1, 4, 5, 6]),
  (11, [0, 1, 4, 5, 7]),
  (76, [0, 6, 7, 1, 4]),
  (76, [0, 6, 7, 1, 5]),
  (77, [0, 2, 3, 4, 5]),
  (86, [0, 3, 2, 6, 4]),
  (13, [0, 2, 3, 4, 7]),
  (86, [0, 3, 2, 6, 5]),
  (13, [0, 2, 3, 5, 7]),
  (86, [2, 6, 3, 7, 0]),
  (11, [0, 2, 4, 5, 6]),
  (11, [0, 2, 4, 5, 7]),
  (76, [0, 6, 7, 2, 4]),
  (76, [0, 6, 7, 2, 5]),
  (76, [0, 3, 6, 4, 5]),
  (3, [0, 4, 5, 3, 7]),
  (76, [6, 0, 4, 3, 7]),
  (76, [6, 0, 5, 3, 7]),
  (76, [0, 6, 7, 4, 5]),
  (3, [3, 1, 2, 4, 5]),
  (11, [3, 1, 2, 6, 4]),
  (3, [3, 1, 2, 4, 7]),
  (11, [3, 1, 2, 6, 5]),
  (3, [3, 1, 2, 5, 7]),
  (77, [3, 6, 7, 1, 2]),
  (0, [1, 2, 4, 5, 6]),
  (0, [1, 2, 4, 5, 7]),
  (1, [6, 7, 1, 2, 4]),
  (1, [6, 7, 1, 2, 5]),
  (3, [3, 1, 6, 4, 5]),
  (1, [1, 3, 4, 5, 7]),
  (13, [3, 6, 7, 1, 4]),
  (13, [3, 6, 7, 1, 5]),
  (1, [6, 7, 1, 4, 5]),
  (3, [3, 2, 6, 4, 5]),
  (1, [2, 3, 4, 5, 7]),
  (13, [3, 6, 7, 2, 4]),
  (13, [3, 6, 7, 2, 5]),
  (1, [6, 7, 2, 4, 5]),
  (3, [6, 3, 7, 4, 5])
]
theorem tagsOK226_5 : checkFootprintTags host226 5 tags226_5 = true := by decide +kernel
theorem tagLabelsOK226_5 : checkTagLabels models5 tags226_5 = true := by decide +kernel

def tags226_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (1182, [0, 3, 1, 2, 6, 4]),
  (94, [0, 3, 1, 2, 4, 7]),
  (1182, [0, 3, 1, 2, 6, 5]),
  (94, [0, 3, 1, 2, 5, 7]),
  (3298, [3, 0, 6, 7, 1, 2]),
  (75, [0, 1, 2, 4, 5, 6]),
  (75, [0, 1, 2, 4, 5, 7]),
  (1100, [0, 6, 7, 1, 2, 4]),
  (1100, [0, 6, 7, 1, 2, 5]),
  (1110, [0, 3, 1, 6, 4, 5]),
  (77, [0, 1, 3, 4, 5, 7]),
  (1196, [0, 6, 3, 1, 7, 4]),
  (1196, [0, 6, 3, 1, 7, 5]),
  (1100, [0, 6, 7, 1, 4, 5]),
  (1110, [0, 3, 2, 6, 4, 5]),
  (77, [0, 2, 3, 4, 5, 7]),
  (1196, [0, 6, 3, 2, 7, 4]),
  (1196, [0, 6, 3, 2, 7, 5]),
  (1100, [0, 6, 7, 2, 4, 5]),
  (1108, [0, 6, 3, 7, 4, 5]),
  (11, [3, 1, 2, 6, 4, 5]),
  (3, [3, 1, 2, 4, 5, 7]),
  (77, [3, 6, 7, 1, 2, 4]),
  (77, [3, 6, 7, 1, 2, 5]),
  (1, [6, 7, 1, 2, 4, 5]),
  (13, [3, 6, 7, 1, 4, 5]),
  (13, [3, 6, 7, 2, 4, 5])
]
theorem tagsOK226_6 : checkFootprintTags host226 6 tags226_6 = true := by decide +kernel
theorem tagLabelsOK226_6 : checkTagLabels models6 tags226_6 = true := by decide +kernel

theorem valueTagged226_0 : bTagged0 host226 tags226_4 tags226_5 tags226_6 = -2291082472972800000000000 := by decide +kernel
theorem valueTagged226_1 : bTagged1 host226 tags226_4 tags226_5 tags226_6 = 281630736384000000000000 := by decide +kernel
theorem valueTagged226_2 : bTagged2 host226 tags226_4 tags226_5 tags226_6 = 901650939552000000000000 := by decide +kernel
theorem valueTagged226_3 : bTagged3 host226 tags226_4 tags226_5 tags226_6 = 0 := by decide +kernel
theorem valueTagged226_4 : bTagged4 host226 tags226_4 tags226_5 tags226_6 = 0 := by decide +kernel
theorem valueTagged226_5 : bTagged5 host226 tags226_4 tags226_5 tags226_6 = -716168032583394385900800 := by decide +kernel
theorem valueTagged226_6 : bTagged6 host226 tags226_4 tags226_5 tags226_6 = -897466775816240170214400 := by decide +kernel
theorem valueTagged226_7 : bTagged7 host226 tags226_4 tags226_5 tags226_6 = -120113436453649124601600 := by decide +kernel
theorem valueTagged226_8 : bTagged8 host226 tags226_4 tags226_5 tags226_6 = 9693144484340174041075200 := by decide +kernel
theorem valueTagged226_9 : bTagged9 host226 tags226_4 tags226_5 tags226_6 = 791244319289688592070400 := by decide +kernel
theorem valueTagged226_10 : bTagged10 host226 tags226_4 tags226_5 tags226_6 = -11344492013203710942336000 := by decide +kernel
theorem valueTagged226_11 : bTagged11 host226 tags226_4 tags226_5 tags226_6 = 0 := by decide +kernel
theorem valueTagged226_12 : bTagged12 host226 tags226_4 tags226_5 tags226_6 = 661728996642549669926400 := by decide +kernel
theorem valueTagged226_13 : bTagged13 host226 tags226_4 tags226_5 tags226_6 = 0 := by decide +kernel
theorem valueTagged226_14 : bTagged14 host226 tags226_4 tags226_5 tags226_6 = -689543818725618065126400 := by decide +kernel
theorem valueTagged226_15 : bTagged15 host226 tags226_4 tags226_5 tags226_6 = 5720405211113264510457600 := by decide +kernel
theorem valueTagged226_16 : bTagged16 host226 tags226_4 tags226_5 tags226_6 = -3121317702753358402252800 := by decide +kernel
theorem valueTagged226_17 : bTagged17 host226 tags226_4 tags226_5 tags226_6 = -214278013275119531313600 := by decide +kernel
theorem valueTagged226_18 : bTagged18 host226 tags226_4 tags226_5 tags226_6 = -879180667457042702283840 := by decide +kernel
theorem valueTagged226_19 : bTagged19 host226 tags226_4 tags226_5 tags226_6 = -86117889517083558512640 := by decide +kernel
end Erdos23Certificate103R1H8Core
