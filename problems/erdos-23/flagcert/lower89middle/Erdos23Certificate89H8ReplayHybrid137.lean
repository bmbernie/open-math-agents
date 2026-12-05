import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B137 : Matrix 8 := fromRows 8 #[38, 73, 145, 146, 12, 65, 34, 12]

def tags137_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK137_2 : checkFootprintTags B137 2 tags137_2 = true := by decide +kernel
theorem labelsOK137_2 : checkTagLabels models2 tags137_2 = true := by decide +kernel

def tags137_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (3, [2, 0, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (1, [3, 7, 0]), (1, [0, 5, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (3, [5, 0, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [1, 6, 2]), (1, [2, 7, 1]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (3, [3, 1, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (0, [1, 4, 7]), (3, [6, 1, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (3, [7, 2, 3]), (1, [2, 4, 5]), (1, [2, 4, 6]), (3, [2, 4, 7]), (1, [5, 6, 2]), (1, [2, 7, 5]), (1, [2, 7, 6]), (1, [3, 4, 5]), (1, [3, 4, 6]), (3, [3, 4, 7]), (1, [5, 6, 3]), (1, [3, 7, 5]), (1, [3, 7, 6]), (1, [5, 6, 4]), (0, [4, 5, 7]), (0, [4, 6, 7]), (1, [5, 6, 7])]
theorem tagsOK137_3 : checkFootprintTags B137 3 tags137_3 = true := by decide +kernel
theorem labelsOK137_3 : checkTagLabels models3 tags137_3 = true := by decide +kernel

def tags137_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (13, [0, 2, 7, 1]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (11, [1, 0, 3, 6]), (13, [1, 3, 7, 0]), (3, [0, 1, 5, 4]), (3, [1, 0, 6, 4]), (1, [0, 1, 4, 7]), (30, [0, 6, 1, 5]), (3, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (1, [0, 2, 3, 6]), (13, [2, 7, 3, 0]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (11, [2, 0, 4, 7]), (13, [0, 5, 6, 2]), (13, [0, 2, 7, 5]), (3, [2, 0, 7, 6]), (12, [0, 3, 4, 5]), (1, [3, 4, 0, 6]), (3, [3, 4, 7, 0]), (3, [5, 0, 6, 3]), (12, [0, 3, 7, 5]), (1, [3, 7, 0, 6]), (3, [5, 0, 6, 4]), (1, [0, 5, 4, 7]), (0, [0, 4, 6, 7]), (3, [5, 0, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (3, [1, 3, 6, 2]), (13, [3, 7, 2, 1]), (1, [2, 4, 1, 5]), (12, [1, 2, 4, 6]), (3, [2, 4, 7, 1]), (3, [6, 1, 5, 2]), (1, [2, 7, 1, 5]), (12, [1, 2, 7, 6]), (3, [3, 1, 4, 5]), (13, [1, 3, 4, 6]), (11, [3, 1, 4, 7]), (13, [1, 6, 5, 3]), (3, [3, 1, 7, 5]), (13, [1, 3, 7, 6]), (3, [6, 1, 5, 4]), (0, [1, 4, 5, 7]), (1, [1, 6, 4, 7]), (3, [6, 1, 5, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (30, [2, 3, 4, 7]), (1, [5, 6, 2, 3]), (3, [7, 2, 3, 5]), (3, [7, 2, 3, 6]), (12, [2, 5, 6, 4]), (3, [2, 4, 7, 5]), (3, [2, 4, 7, 6]), (12, [2, 5, 6, 7]), (12, [3, 5, 6, 4]), (3, [3, 4, 7, 5]), (3, [3, 4, 7, 6]), (12, [3, 5, 6, 7]), (1, [5, 6, 4, 7])]
theorem tagsOK137_4 : checkFootprintTags B137 4 tags137_4 = true := by decide +kernel
theorem labelsOK137_4 : checkTagLabels models4 tags137_4 = true := by decide +kernel

def tags137_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [1, 2, 4, 3, 0, 6]), (3308, [2, 3, 1, 0, 4, 7]), (1197, [0, 1, 6, 5, 3, 2]), (1260, [0, 3, 7, 2, 1, 5]), (1260, [1, 2, 7, 3, 0, 6]), (3298, [0, 6, 2, 4, 1, 5]), (1109, [0, 2, 4, 7, 1, 5]), (1110, [2, 1, 0, 6, 4, 7]), (3298, [0, 6, 2, 7, 1, 5]), (3298, [1, 5, 3, 4, 0, 6]), (1110, [3, 0, 1, 5, 4, 7]), (1109, [1, 3, 4, 7, 0, 6]), (3298, [1, 5, 3, 7, 0, 6]), (30, [0, 6, 1, 5, 4, 7]), (1196, [4, 5, 0, 2, 6, 3]), (3298, [2, 3, 0, 5, 4, 7]), (94, [2, 3, 4, 7, 0, 6]), (1196, [5, 7, 2, 0, 3, 6]), (1110, [2, 5, 0, 6, 4, 7]), (1108, [3, 5, 0, 6, 4, 7]), (1196, [4, 6, 1, 3, 5, 2]), (94, [3, 2, 4, 7, 1, 5]), (3298, [3, 2, 1, 6, 4, 7]), (1196, [6, 7, 3, 1, 2, 5]), (1108, [2, 6, 1, 5, 4, 7]), (1110, [3, 6, 1, 5, 4, 7]), (3296, [2, 3, 5, 6, 4, 7])]
theorem tagsOK137_6 : checkFootprintTags B137 6 tags137_6 = true := by decide +kernel
theorem labelsOK137_6 : checkTagLabels models6 tags137_6 = true := by decide +kernel


theorem score137_0 : Erdos23Certificate89H8.block0 B137 = (-21796682915108344320000000000000) := by decide +kernel


theorem score137_1 : fastTagged1 B137 tags137_4 + 0 = (23098051475401417485764250885120) := by decide +kernel


theorem score137_2 : Erdos23Certificate89H8.independentPairScore B137 + (tg3 B137 tags137_6 + 0) = (0) := by decide +kernel


theorem score137_3 : fastTagged4 B137 tags137_4 + 0 = (284690968585635282845088203520) := by decide +kernel


theorem score137_4 : taggedBlock4 B137 tags137_6 = (-16261938219604628165298159168000) := by decide +kernel


theorem score137_5 : Erdos23Certificate89H8.block5 B137 = (-180666625409867520000000000000) := by decide +kernel


theorem score137_6 : taggedBlock6 B137 tags137_6 = (43771009605981134400000000000000) := by decide +kernel


theorem score137_7 : taggedBlock7 B137 tags137_6 = (0) := by decide +kernel


theorem score137_8 : fastTagged15 B137 tags137_4 + 0 = (-16326527037518166375202449753600) := by decide +kernel


theorem score137_9 : taggedBlock9 B137 tags137_6 = (-26685423189235198080000000000000) := by decide +kernel


theorem score137_10 : fastTagged21 B137 tags137_4 + 0 = (332289146939114044825532513280) := by decide +kernel


theorem score137_11 : taggedBlock11 B137 tags137_6 = (7144402995095641132981939200000) := by decide +kernel


theorem score137_12 : taggedBlock12 B137 tags137_6 = (-1180910716586820569864118528000) := by decide +kernel


theorem score137_13 : memoGram29 B137 tags137_3 + 0 = (12174140983642492725983403244800) := by decide +kernel


theorem score137_14 : fastTagged30 B137 tags137_4 + 0 = (-47128364008137473479642667520) := by decide +kernel


theorem score137_15 : fastTagged31 B137 tags137_4 + 0 = (-2419090937363778129392721580800) := by decide +kernel


theorem score137_16 : taggedBlock16 B137 tags137_6 = (-752073252559009920000000000000) := by decide +kernel


theorem score137_17 : memoGram37 B137 tags137_3 + 0 = (25824220247404143559555860499200) := by decide +kernel


theorem score137_18 : taggedBlock18 B137 tags137_6 = (3044156333213761920000000000000) := by decide +kernel


theorem score137_19 : fastTagged43 B137 tags137_4 + 0 = (-370022832595976971805971315200) := by decide +kernel


theorem score137_20 : taggedBlock20 B137 tags137_6 = (-8343123717473677440000000000000) := by decide +kernel


theorem score137_21 : memoGram48 B137 tags137_3 + 0 = (2451358392614040605530219123200) := by decide +kernel


theorem score137_22 : quadFast49 B137 tags137_2 + 0 = (2434542549839524682931098880000) := by decide +kernel


theorem score137_23 : taggedBlock23 B137 tags137_6 = (0) := by decide +kernel


theorem score137_24 : memoGram51 B137 tags137_2 + 0 = (-240109222346283532195241164800) := by decide +kernel


theorem score137_25 : Erdos23Certificate89H8.block25 B137 = (-25761722512147776000000000000000) := by decide +kernel


theorem score137_26 : taggedBlock26 B137 tags137_6 = (0) := by decide +kernel


theorem score137_27 : Erdos23Certificate89H8.compressedBlock27 B137 = (-314591582192469120000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked137 : score (Erdos23Enumeration.matrix 8 0x1910713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B137 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B137 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B137 x y = Erdos23Certificate89H8Core.B137 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B137 symmetric Erdos23Certificate89H8Core.tags137_2  Erdos23Certificate89H8Core.tags137_3  Erdos23Certificate89H8Core.tags137_4  Erdos23Certificate89H8Core.tags137_6
    Erdos23Certificate89H8Core.tagsOK137_2 Erdos23Certificate89H8Core.labelsOK137_2 Erdos23Certificate89H8Core.tagsOK137_3 Erdos23Certificate89H8Core.labelsOK137_3 Erdos23Certificate89H8Core.tagsOK137_4 Erdos23Certificate89H8Core.labelsOK137_4 Erdos23Certificate89H8Core.tagsOK137_6 Erdos23Certificate89H8Core.labelsOK137_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score137_0, Erdos23Certificate89H8Core.score137_1, Erdos23Certificate89H8Core.score137_2, Erdos23Certificate89H8Core.score137_3, Erdos23Certificate89H8Core.score137_4, Erdos23Certificate89H8Core.score137_5, Erdos23Certificate89H8Core.score137_6, Erdos23Certificate89H8Core.score137_7, Erdos23Certificate89H8Core.score137_8, Erdos23Certificate89H8Core.score137_9, Erdos23Certificate89H8Core.score137_10, Erdos23Certificate89H8Core.score137_11, Erdos23Certificate89H8Core.score137_12, Erdos23Certificate89H8Core.score137_13, Erdos23Certificate89H8Core.score137_14, Erdos23Certificate89H8Core.score137_15, Erdos23Certificate89H8Core.score137_16, Erdos23Certificate89H8Core.score137_17, Erdos23Certificate89H8Core.score137_18, Erdos23Certificate89H8Core.score137_19, Erdos23Certificate89H8Core.score137_20, Erdos23Certificate89H8Core.score137_21, Erdos23Certificate89H8Core.score137_22, Erdos23Certificate89H8Core.score137_23, Erdos23Certificate89H8Core.score137_24, Erdos23Certificate89H8Core.score137_25, Erdos23Certificate89H8Core.score137_26, Erdos23Certificate89H8Core.score137_27]
  decide +kernel

end Erdos23Certificate89H8
