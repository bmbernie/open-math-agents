import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B136 : Matrix 8 := fromRows 8 #[38, 201, 145, 18, 12, 65, 34, 6]

def tags136_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (1, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK136_2 : checkFootprintTags B136 2 tags136_2 = true := by decide +kernel
theorem labelsOK136_2 : checkTagLabels models2 tags136_2 = true := by decide +kernel

def tags136_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (3, [1, 0, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (3, [2, 0, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (3, [5, 0, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [1, 6, 2]), (3, [7, 1, 2]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (3, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (1, [1, 7, 4]), (3, [6, 1, 5]), (1, [1, 7, 5]), (3, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (1, [2, 7, 3]), (1, [2, 4, 5]), (1, [2, 4, 6]), (3, [2, 4, 7]), (1, [5, 6, 2]), (1, [2, 7, 5]), (1, [2, 7, 6]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [5, 6, 4]), (0, [4, 5, 7]), (0, [4, 6, 7]), (1, [5, 6, 7])]
theorem tagsOK136_3 : checkFootprintTags B136 3 tags136_3 = true := by decide +kernel
theorem labelsOK136_3 : checkTagLabels models3 tags136_3 = true := by decide +kernel

def tags136_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (30, [0, 7, 1, 2]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (11, [1, 0, 3, 6]), (11, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (3, [1, 0, 6, 4]), (3, [1, 0, 7, 4]), (30, [0, 6, 1, 5]), (13, [0, 1, 7, 5]), (11, [1, 0, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (1, [0, 2, 3, 6]), (3, [2, 0, 7, 3]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (11, [2, 0, 4, 7]), (13, [0, 5, 6, 2]), (13, [0, 2, 7, 5]), (3, [2, 0, 7, 6]), (12, [0, 3, 4, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (3, [5, 0, 6, 3]), (1, [0, 5, 3, 7]), (0, [0, 3, 6, 7]), (3, [5, 0, 6, 4]), (1, [0, 5, 4, 7]), (0, [0, 4, 6, 7]), (3, [5, 0, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (3, [1, 3, 6, 2]), (13, [1, 7, 2, 3]), (1, [2, 4, 1, 5]), (12, [1, 2, 4, 6]), (13, [2, 7, 1, 4]), (3, [6, 1, 5, 2]), (3, [7, 1, 2, 5]), (13, [1, 7, 2, 6]), (3, [3, 1, 4, 5]), (13, [1, 3, 4, 6]), (13, [1, 3, 4, 7]), (13, [1, 6, 5, 3]), (3, [1, 3, 7, 5]), (11, [1, 3, 6, 7]), (3, [6, 1, 5, 4]), (1, [1, 7, 4, 5]), (3, [1, 6, 7, 4]), (13, [1, 6, 5, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (13, [2, 4, 3, 7]), (1, [5, 6, 2, 3]), (1, [2, 7, 3, 5]), (1, [2, 7, 3, 6]), (12, [2, 5, 6, 4]), (3, [2, 4, 7, 5]), (3, [2, 4, 7, 6]), (12, [2, 5, 6, 7]), (12, [3, 5, 6, 4]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (1, [5, 6, 3, 7]), (1, [5, 6, 4, 7])]
theorem tagsOK136_4 : checkFootprintTags B136 4 tags136_4 = true := by decide +kernel
theorem labelsOK136_4 : checkTagLabels models4 tags136_4 = true := by decide +kernel

def tags136_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [1, 2, 4, 3, 0, 6]), (3308, [1, 2, 4, 3, 0, 7]), (1197, [0, 1, 6, 5, 3, 2]), (1197, [0, 1, 7, 2, 3, 5]), (1118, [1, 2, 0, 7, 3, 6]), (3298, [0, 6, 2, 4, 1, 5]), (1197, [0, 2, 7, 1, 4, 5]), (1182, [1, 2, 0, 7, 4, 6]), (3448, [0, 6, 7, 1, 2, 5]), (3298, [1, 5, 3, 4, 0, 6]), (1187, [1, 0, 3, 4, 5, 7]), (1101, [1, 3, 4, 0, 6, 7]), (1118, [1, 5, 0, 6, 3, 7]), (94, [1, 5, 0, 6, 7, 4]), (1196, [4, 5, 0, 2, 6, 3]), (1187, [2, 0, 4, 3, 5, 7]), (77, [2, 4, 3, 0, 7, 6]), (86, [2, 5, 0, 6, 7, 3]), (1110, [2, 5, 0, 6, 4, 7]), (76, [5, 3, 4, 0, 6, 7]), (1196, [4, 6, 1, 3, 5, 2]), (236, [1, 2, 4, 3, 7, 5]), (1260, [1, 2, 4, 3, 7, 6]), (1187, [1, 6, 7, 2, 5, 3]), (1196, [2, 6, 1, 7, 5, 4]), (1187, [1, 3, 6, 5, 4, 7]), (1185, [2, 4, 5, 6, 3, 7])]
theorem tagsOK136_6 : checkFootprintTags B136 6 tags136_6 = true := by decide +kernel
theorem labelsOK136_6 : checkTagLabels models6 tags136_6 = true := by decide +kernel


theorem score136_0 : Erdos23Certificate89H8.block0 B136 = (-21796682915108344320000000000000) := by decide +kernel


theorem score136_1 : fastTagged1 B136 tags136_4 + 0 = (-831716857676173737865319553600) := by decide +kernel


theorem score136_2 : Erdos23Certificate89H8.independentPairScore B136 + (tg3 B136 tags136_6 + 0) = (0) := by decide +kernel


theorem score136_3 : fastTagged4 B136 tags136_4 + 0 = (-864111932512807405823333081760) := by decide +kernel


theorem score136_4 : taggedBlock4 B136 tags136_6 = (0) := by decide +kernel


theorem score136_5 : Erdos23Certificate89H8.block5 B136 = (-133122776617797120000000000000) := by decide +kernel


theorem score136_6 : taggedBlock6 B136 tags136_6 = (40399688783594601802643613696000) := by decide +kernel


theorem score136_7 : taggedBlock7 B136 tags136_6 = (0) := by decide +kernel


theorem score136_8 : fastTagged15 B136 tags136_4 + 0 = (852688978785591324577862618880) := by decide +kernel


theorem score136_9 : taggedBlock9 B136 tags136_6 = (-19364007977886670560000000000000) := by decide +kernel


theorem score136_10 : fastTagged21 B136 tags136_4 + 0 = (2839268601786403950707133596160) := by decide +kernel


theorem score136_11 : taggedBlock11 B136 tags136_6 = (14725974776769579767212758528000) := by decide +kernel


theorem score136_12 : taggedBlock12 B136 tags136_6 = (5973932553592700806227496224000) := by decide +kernel


theorem score136_13 : memoGram29 B136 tags136_3 + 0 = (-2313731274957843913697243241600) := by decide +kernel


theorem score136_14 : fusedGram30 B136 tags136_4 + 0 = (-7367354629889278789267225873920) := by decide +kernel


theorem score136_15 : fastTagged31 B136 tags136_4 + 0 = (-2880180678086964269899881014400) := by decide +kernel


theorem score136_16 : taggedBlock16 B136 tags136_6 = (-2048119614593575474452488064000) := by decide +kernel


theorem score136_17 : memoGram37 B136 tags136_3 + 0 = (742068089221517537981337158400) := by decide +kernel


theorem score136_18 : taggedBlock18 B136 tags136_6 = (16169677648210548000000000000000) := by decide +kernel


theorem score136_19 : fastTagged43 B136 tags136_4 + 0 = (-3103003487486073563950295485440) := by decide +kernel


theorem score136_20 : taggedBlock20 B136 tags136_6 = (-8006736313242374400000000000000) := by decide +kernel


theorem score136_21 : memoGram48 B136 tags136_3 + 0 = (1690741341050366584695818256000) := by decide +kernel


theorem score136_22 : quadFast49 B136 tags136_2 + 0 = (1151388552664337973722728992000) := by decide +kernel


theorem score136_23 : taggedBlock23 B136 tags136_6 = (-2606195311285325760000000000000) := by decide +kernel


theorem score136_24 : memoGram51 B136 tags136_2 + 0 = (-1811530824665927433703730726400) := by decide +kernel


theorem score136_25 : Erdos23Certificate89H8.block25 B136 = (-5762212733675591424000000000000) := by decide +kernel


theorem score136_26 : taggedBlock26 B136 tags136_6 = (0) := by decide +kernel


theorem score136_27 : Erdos23Certificate89H8.compressedBlock27 B136 = (-5750506772880408000000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked136 : score (Erdos23Enumeration.matrix 8 0xd10713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B136 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B136 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B136 x y = Erdos23Certificate89H8Core.B136 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B136 symmetric Erdos23Certificate89H8Core.tags136_2  Erdos23Certificate89H8Core.tags136_3  Erdos23Certificate89H8Core.tags136_4  Erdos23Certificate89H8Core.tags136_6
    Erdos23Certificate89H8Core.tagsOK136_2 Erdos23Certificate89H8Core.labelsOK136_2 Erdos23Certificate89H8Core.tagsOK136_3 Erdos23Certificate89H8Core.labelsOK136_3 Erdos23Certificate89H8Core.tagsOK136_4 Erdos23Certificate89H8Core.labelsOK136_4 Erdos23Certificate89H8Core.tagsOK136_6 Erdos23Certificate89H8Core.labelsOK136_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score136_0, Erdos23Certificate89H8Core.score136_1, Erdos23Certificate89H8Core.score136_2, Erdos23Certificate89H8Core.score136_3, Erdos23Certificate89H8Core.score136_4, Erdos23Certificate89H8Core.score136_5, Erdos23Certificate89H8Core.score136_6, Erdos23Certificate89H8Core.score136_7, Erdos23Certificate89H8Core.score136_8, Erdos23Certificate89H8Core.score136_9, Erdos23Certificate89H8Core.score136_10, Erdos23Certificate89H8Core.score136_11, Erdos23Certificate89H8Core.score136_12, Erdos23Certificate89H8Core.score136_13, Erdos23Certificate89H8Core.score136_14, Erdos23Certificate89H8Core.score136_15, Erdos23Certificate89H8Core.score136_16, Erdos23Certificate89H8Core.score136_17, Erdos23Certificate89H8Core.score136_18, Erdos23Certificate89H8Core.score136_19, Erdos23Certificate89H8Core.score136_20, Erdos23Certificate89H8Core.score136_21, Erdos23Certificate89H8Core.score136_22, Erdos23Certificate89H8Core.score136_23, Erdos23Certificate89H8Core.score136_24, Erdos23Certificate89H8Core.score136_25, Erdos23Certificate89H8Core.score136_26, Erdos23Certificate89H8Core.score136_27]
  decide +kernel

end Erdos23Certificate89H8
