import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags279_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (30, [0, 6, 1, 2]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (13, [1, 3, 7, 0]),
  (30, [0, 5, 1, 4]),
  (13, [0, 1, 6, 4]),
  (3, [0, 1, 4, 7]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (13, [2, 3, 7, 0]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [2, 0, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (12, [0, 3, 7, 4]),
  (0, [0, 3, 5, 6]),
  (1, [3, 7, 0, 5]),
  (1, [3, 7, 0, 6]),
  (3, [4, 0, 5, 6]),
  (3, [4, 0, 5, 7]),
  (1, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (30, [1, 2, 3, 6]),
  (11, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 1, 2, 4]),
  (0, [1, 2, 4, 7]),
  (13, [1, 6, 2, 5]),
  (1, [1, 5, 2, 7]),
  (3, [6, 1, 2, 7]),
  (13, [1, 5, 4, 3]),
  (3, [1, 3, 6, 4]),
  (3, [3, 1, 7, 4]),
  (11, [1, 3, 5, 6]),
  (13, [1, 3, 7, 5]),
  (13, [1, 3, 7, 6]),
  (13, [1, 5, 4, 6]),
  (3, [5, 1, 4, 7]),
  (1, [1, 6, 4, 7]),
  (3, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (3, [3, 2, 7, 4]),
  (3, [2, 3, 6, 5]),
  (3, [3, 2, 7, 5]),
  (13, [2, 3, 7, 6]),
  (12, [2, 4, 5, 6]),
  (1, [4, 5, 2, 7]),
  (1, [2, 6, 4, 7]),
  (1, [2, 6, 5, 7]),
  (1, [4, 5, 3, 6]),
  (12, [3, 4, 5, 7]),
  (1, [3, 7, 4, 6]),
  (1, [3, 7, 5, 6]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK279_4 : checkFootprintTags host279 4 tags279_4 = true := by decide +kernel
theorem tagLabelsOK279_4 : checkTagLabels models4 tags279_4 = true := by decide +kernel

def tags279_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (94, [3, 0, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 1, 2, 4]),
  (11, [0, 1, 2, 4, 7]),
  (94, [1, 2, 0, 6, 5]),
  (13, [0, 1, 5, 2, 7]),
  (30, [0, 6, 1, 2, 7]),
  (94, [1, 4, 0, 5, 3]),
  (77, [1, 0, 4, 3, 6]),
  (86, [0, 3, 1, 7, 4]),
  (75, [1, 0, 3, 5, 6]),
  (77, [1, 3, 7, 0, 5]),
  (77, [1, 3, 7, 0, 6]),
  (94, [1, 4, 0, 5, 6]),
  (30, [0, 5, 1, 4, 7]),
  (13, [0, 1, 6, 4, 7]),
  (11, [1, 0, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (86, [0, 3, 2, 7, 4]),
  (11, [2, 0, 3, 6, 5]),
  (13, [2, 3, 7, 0, 5]),
  (77, [2, 3, 7, 0, 6]),
  (86, [2, 4, 0, 5, 6]),
  (13, [0, 4, 5, 2, 7]),
  (13, [0, 2, 6, 4, 7]),
  (3, [2, 0, 6, 5, 7]),
  (3, [4, 0, 5, 3, 6]),
  (76, [4, 3, 7, 0, 5]),
  (12, [0, 3, 7, 4, 6]),
  (1, [3, 7, 0, 5, 6]),
  (3, [4, 0, 5, 6, 7]),
  (86, [3, 5, 1, 4, 2]),
  (30, [1, 2, 3, 6, 4]),
  (11, [3, 1, 2, 7, 4]),
  (94, [1, 2, 3, 6, 5]),
  (77, [3, 1, 5, 2, 7]),
  (94, [3, 6, 1, 2, 7]),
  (86, [5, 6, 1, 2, 4]),
  (3, [5, 1, 4, 2, 7]),
  (3, [6, 1, 2, 4, 7]),
  (13, [1, 6, 2, 5, 7]),
  (77, [1, 5, 4, 3, 6]),
  (86, [3, 5, 1, 4, 7]),
  (13, [1, 3, 7, 6, 4]),
  (77, [1, 3, 7, 5, 6]),
  (13, [1, 5, 4, 6, 7]),
  (76, [2, 4, 5, 3, 6]),
  (76, [3, 4, 5, 2, 7]),
  (13, [2, 3, 7, 6, 4]),
  (13, [2, 3, 7, 6, 5]),
  (12, [2, 4, 5, 6, 7]),
  (12, [3, 4, 5, 7, 6])
]
theorem tagsOK279_5 : checkFootprintTags host279 5 tags279_5 = true := by decide +kernel
theorem tagLabelsOK279_5 : checkTagLabels models5 tags279_5 = true := by decide +kernel

def tags279_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3302, [1, 2, 0, 4, 3, 6]),
  (1182, [0, 3, 1, 2, 7, 4]),
  (1246, [1, 2, 0, 3, 6, 5]),
  (1197, [1, 3, 2, 0, 7, 5]),
  (3302, [1, 2, 3, 7, 0, 6]),
  (3448, [0, 5, 6, 1, 2, 4]),
  (94, [0, 5, 1, 4, 2, 7]),
  (94, [0, 6, 1, 2, 4, 7]),
  (94, [1, 2, 0, 6, 5, 7]),
  (1118, [1, 4, 0, 5, 3, 6]),
  (3298, [1, 4, 3, 7, 0, 5]),
  (1187, [1, 0, 3, 7, 4, 6]),
  (1101, [1, 3, 7, 0, 5, 6]),
  (94, [1, 4, 0, 5, 6, 7]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (1196, [3, 4, 0, 2, 5, 7]),
  (1187, [2, 0, 3, 7, 4, 6]),
  (77, [2, 3, 7, 0, 6, 5]),
  (86, [2, 4, 0, 5, 6, 7]),
  (76, [4, 3, 7, 0, 5, 6]),
  (3298, [1, 2, 5, 4, 3, 6]),
  (1110, [3, 5, 1, 4, 2, 7]),
  (94, [3, 6, 1, 2, 7, 4]),
  (1197, [1, 3, 2, 6, 7, 5]),
  (86, [5, 6, 1, 2, 4, 7]),
  (1187, [1, 3, 5, 4, 7, 6]),
  (1185, [2, 3, 4, 5, 7, 6])
]
theorem tagsOK279_6 : checkFootprintTags host279 6 tags279_6 = true := by decide +kernel
theorem tagLabelsOK279_6 : checkTagLabels models6 tags279_6 = true := by decide +kernel

theorem valueTagged279_0 : bTagged0 host279 tags279_4 tags279_5 tags279_6 = 5069684788070400000000000 := by decide +kernel
theorem valueTagged279_1 : bTagged1 host279 tags279_4 tags279_5 tags279_6 = 0 := by decide +kernel
theorem valueTagged279_2 : bTagged2 host279 tags279_4 tags279_5 tags279_6 = 240558177984000000000000 := by decide +kernel
theorem valueTagged279_3 : bTagged3 host279 tags279_4 tags279_5 tags279_6 = 323317249363460019590880 := by decide +kernel
theorem valueTagged279_4 : bTagged4 host279 tags279_4 tags279_5 tags279_6 = 0 := by decide +kernel
theorem valueTagged279_5 : bTagged5 host279 tags279_4 tags279_5 tags279_6 = 0 := by decide +kernel
theorem valueTagged279_6 : bTagged6 host279 tags279_4 tags279_5 tags279_6 = -1025884584364372407129600 := by decide +kernel
theorem valueTagged279_7 : bTagged7 host279 tags279_4 tags279_5 tags279_6 = 3385277041250780181763200 := by decide +kernel
theorem valueTagged279_8 : bTagged8 host279 tags279_4 tags279_5 tags279_6 = -154974585789635930467200 := by decide +kernel
theorem valueTagged279_9 : bTagged9 host279 tags279_4 tags279_5 tags279_6 = -2334437884312606948910400 := by decide +kernel
theorem valueTagged279_10 : bTagged10 host279 tags279_4 tags279_5 tags279_6 = 1673786784865922822736000 := by decide +kernel
theorem valueTagged279_11 : bTagged11 host279 tags279_4 tags279_5 tags279_6 = -4511636580392418923193600 := by decide +kernel
theorem valueTagged279_12 : bTagged12 host279 tags279_4 tags279_5 tags279_6 = -6607135153407992357548800 := by decide +kernel
theorem valueTagged279_13 : bTagged13 host279 tags279_4 tags279_5 tags279_6 = 0 := by decide +kernel
theorem valueTagged279_14 : bTagged14 host279 tags279_4 tags279_5 tags279_6 = 1680405018984354095510400 := by decide +kernel
theorem valueTagged279_15 : bTagged15 host279 tags279_4 tags279_5 tags279_6 = 0 := by decide +kernel
theorem valueTagged279_16 : bTagged16 host279 tags279_4 tags279_5 tags279_6 = 2995822058205020625763200 := by decide +kernel
theorem valueTagged279_17 : bTagged17 host279 tags279_4 tags279_5 tags279_6 = 354937660962628450820160 := by decide +kernel
theorem valueTagged279_18 : bTagged18 host279 tags279_4 tags279_5 tags279_6 = -360585178022327204601120 := by decide +kernel
theorem valueTagged279_19 : bTagged19 host279 tags279_4 tags279_5 tags279_6 = -787429331268314914430400 := by decide +kernel
end Erdos23Certificate103R1H8Core
