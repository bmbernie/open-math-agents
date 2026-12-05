import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags287_4 : List (RootTag 8) := [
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
  (13, [1, 6, 7, 0]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (13, [2, 3, 7, 0]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (1, [0, 2, 5, 7]),
  (13, [2, 6, 7, 0]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (12, [0, 3, 7, 4]),
  (0, [0, 3, 5, 6]),
  (1, [3, 7, 0, 5]),
  (3, [7, 3, 6, 0]),
  (3, [4, 0, 5, 6]),
  (3, [4, 0, 5, 7]),
  (12, [0, 6, 7, 4]),
  (1, [6, 7, 0, 5]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (30, [1, 2, 3, 6]),
  (11, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 1, 2, 4]),
  (0, [1, 2, 4, 7]),
  (13, [1, 6, 2, 5]),
  (1, [1, 5, 2, 7]),
  (11, [6, 1, 2, 7]),
  (13, [1, 5, 4, 3]),
  (3, [1, 3, 6, 4]),
  (3, [3, 1, 7, 4]),
  (11, [1, 3, 5, 6]),
  (13, [1, 3, 7, 5]),
  (30, [1, 7, 3, 6]),
  (13, [1, 5, 4, 6]),
  (3, [5, 1, 4, 7]),
  (3, [6, 1, 7, 4]),
  (13, [1, 6, 7, 5]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (3, [3, 2, 7, 4]),
  (3, [2, 3, 6, 5]),
  (3, [3, 2, 7, 5]),
  (30, [2, 7, 3, 6]),
  (12, [2, 4, 5, 6]),
  (1, [4, 5, 2, 7]),
  (3, [6, 2, 7, 4]),
  (3, [6, 2, 7, 5]),
  (1, [4, 5, 3, 6]),
  (12, [3, 4, 5, 7]),
  (3, [7, 3, 6, 4]),
  (3, [7, 3, 6, 5]),
  (12, [4, 6, 7, 5])
]
theorem tagsOK287_4 : checkFootprintTags host287 4 tags287_4 = true := by decide +kernel
theorem tagLabelsOK287_4 : checkTagLabels models4 tags287_4 = true := by decide +kernel

def tags287_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (94, [3, 0, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 1, 2, 4]),
  (11, [0, 1, 2, 4, 7]),
  (94, [1, 2, 0, 6, 5]),
  (13, [0, 1, 5, 2, 7]),
  (94, [6, 0, 1, 2, 7]),
  (94, [1, 4, 0, 5, 3]),
  (77, [1, 0, 4, 3, 6]),
  (86, [0, 3, 1, 7, 4]),
  (75, [1, 0, 3, 5, 6]),
  (77, [1, 3, 7, 0, 5]),
  (94, [1, 7, 3, 6, 0]),
  (94, [1, 4, 0, 5, 6]),
  (30, [0, 5, 1, 4, 7]),
  (86, [0, 6, 1, 7, 4]),
  (77, [1, 6, 7, 0, 5]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (86, [0, 3, 2, 7, 4]),
  (11, [2, 0, 3, 6, 5]),
  (13, [2, 3, 7, 0, 5]),
  (94, [2, 7, 3, 6, 0]),
  (86, [2, 4, 0, 5, 6]),
  (13, [0, 4, 5, 2, 7]),
  (86, [0, 6, 2, 7, 4]),
  (13, [2, 6, 7, 0, 5]),
  (3, [4, 0, 5, 3, 6]),
  (76, [4, 3, 7, 0, 5]),
  (76, [7, 0, 4, 3, 6]),
  (3, [7, 3, 6, 0, 5]),
  (76, [4, 6, 7, 0, 5]),
  (86, [3, 5, 1, 4, 2]),
  (30, [1, 2, 3, 6, 4]),
  (11, [3, 1, 2, 7, 4]),
  (94, [1, 2, 3, 6, 5]),
  (77, [3, 1, 5, 2, 7]),
  (222, [3, 6, 1, 2, 7]),
  (86, [5, 6, 1, 2, 4]),
  (3, [5, 1, 4, 2, 7]),
  (11, [6, 1, 2, 7, 4]),
  (77, [6, 1, 5, 2, 7]),
  (77, [1, 5, 4, 3, 6]),
  (86, [3, 5, 1, 4, 7]),
  (30, [1, 7, 3, 6, 4]),
  (94, [1, 7, 3, 6, 5]),
  (86, [5, 6, 1, 7, 4]),
  (76, [2, 4, 5, 3, 6]),
  (76, [3, 4, 5, 2, 7]),
  (30, [2, 7, 3, 6, 4]),
  (30, [2, 7, 3, 6, 5]),
  (76, [6, 4, 5, 2, 7]),
  (76, [7, 4, 5, 3, 6])
]
theorem tagsOK287_5 : checkFootprintTags host287 5 tags287_5 = true := by decide +kernel
theorem tagLabelsOK287_5 : checkTagLabels models5 tags287_5 = true := by decide +kernel

def tags287_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3302, [1, 2, 0, 4, 3, 6]),
  (1182, [0, 3, 1, 2, 7, 4]),
  (1246, [1, 2, 0, 3, 6, 5]),
  (1197, [1, 3, 2, 0, 7, 5]),
  (3576, [1, 2, 7, 3, 6, 0]),
  (3448, [0, 5, 6, 1, 2, 4]),
  (94, [0, 5, 1, 4, 2, 7]),
  (1182, [0, 6, 1, 2, 7, 4]),
  (1197, [1, 6, 2, 0, 7, 5]),
  (1118, [1, 4, 0, 5, 3, 6]),
  (3298, [1, 4, 3, 7, 0, 5]),
  (3298, [1, 7, 0, 4, 3, 6]),
  (1118, [1, 7, 3, 6, 0, 5]),
  (3298, [1, 4, 6, 7, 0, 5]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (1196, [3, 4, 0, 2, 5, 7]),
  (3298, [2, 7, 0, 4, 3, 6]),
  (94, [2, 7, 3, 6, 0, 5]),
  (1196, [4, 6, 2, 0, 7, 5]),
  (1108, [4, 7, 3, 6, 0, 5]),
  (3298, [1, 2, 5, 4, 3, 6]),
  (1110, [3, 5, 1, 4, 2, 7]),
  (222, [3, 6, 1, 2, 7, 4]),
  (3302, [3, 6, 1, 5, 2, 7]),
  (1110, [6, 5, 1, 4, 2, 7]),
  (3298, [1, 7, 5, 4, 3, 6]),
  (3296, [2, 7, 4, 5, 3, 6])
]
theorem tagsOK287_6 : checkFootprintTags host287 6 tags287_6 = true := by decide +kernel
theorem tagLabelsOK287_6 : checkTagLabels models6 tags287_6 = true := by decide +kernel

theorem valueTagged287_0 : bTagged0 host287 tags287_4 tags287_5 tags287_6 = 2049651892569600000000000 := by decide +kernel
theorem valueTagged287_1 : bTagged1 host287 tags287_4 tags287_5 tags287_6 = 0 := by decide +kernel
theorem valueTagged287_2 : bTagged2 host287 tags287_4 tags287_5 tags287_6 = -1255467420768000000000000 := by decide +kernel
theorem valueTagged287_3 : bTagged3 host287 tags287_4 tags287_5 tags287_6 = -917314394644463303873280 := by decide +kernel
theorem valueTagged287_4 : bTagged4 host287 tags287_4 tags287_5 tags287_6 = 0 := by decide +kernel
theorem valueTagged287_5 : bTagged5 host287 tags287_4 tags287_5 tags287_6 = 0 := by decide +kernel
theorem valueTagged287_6 : bTagged6 host287 tags287_4 tags287_5 tags287_6 = 0 := by decide +kernel
theorem valueTagged287_7 : bTagged7 host287 tags287_4 tags287_5 tags287_6 = 3877351908218745556665600 := by decide +kernel
theorem valueTagged287_8 : bTagged8 host287 tags287_4 tags287_5 tags287_6 = -574469540160359303448000 := by decide +kernel
theorem valueTagged287_9 : bTagged9 host287 tags287_4 tags287_5 tags287_6 = 1366924318013927549318400 := by decide +kernel
theorem valueTagged287_10 : bTagged10 host287 tags287_4 tags287_5 tags287_6 = 1343696209893117083952000 := by decide +kernel
theorem valueTagged287_11 : bTagged11 host287 tags287_4 tags287_5 tags287_6 = -6915675373087053603225600 := by decide +kernel
theorem valueTagged287_12 : bTagged12 host287 tags287_4 tags287_5 tags287_6 = -2124220541003787663187200 := by decide +kernel
theorem valueTagged287_13 : bTagged13 host287 tags287_4 tags287_5 tags287_6 = 0 := by decide +kernel
theorem valueTagged287_14 : bTagged14 host287 tags287_4 tags287_5 tags287_6 = 2809285577137123909833600 := by decide +kernel
theorem valueTagged287_15 : bTagged15 host287 tags287_4 tags287_5 tags287_6 = 0 := by decide +kernel
theorem valueTagged287_16 : bTagged16 host287 tags287_4 tags287_5 tags287_6 = -102352307813128373068800 := by decide +kernel
theorem valueTagged287_17 : bTagged17 host287 tags287_4 tags287_5 tags287_6 = -38101744698839800708800 := by decide +kernel
theorem valueTagged287_18 : bTagged18 host287 tags287_4 tags287_5 tags287_6 = -88164825004023758023680 := by decide +kernel
theorem valueTagged287_19 : bTagged19 host287 tags287_4 tags287_5 tags287_6 = 510534656637577971350400 := by decide +kernel
end Erdos23Certificate103R1H8Core
