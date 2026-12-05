import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B37 : Matrix 8 := fromRows 8 #[62, 65, 1, 1, 1, 1, 2, 0]

def tags37_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK37_2 : checkFootprintTags B37 2 tags37_2 = true := by decide +kernel
theorem labelsOK37_2 : checkTagLabels models2 tags37_2 = true := by decide +kernel

def tags37_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (3, [0, 3, 4]), (3, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [1, 6, 2]), (0, [1, 2, 7]), (0, [1, 3, 4]), (0, [1, 3, 5]), (1, [1, 6, 3]), (0, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK37_3 : checkFootprintTags B37 3 tags37_3 = true := by decide +kernel
theorem labelsOK37_3 : checkTagLabels models3 tags37_3 = true := by decide +kernel

def tags37_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (3, [0, 1, 2, 7]), (11, [0, 1, 3, 4]), (11, [0, 1, 3, 5]), (13, [0, 1, 6, 3]), (3, [0, 1, 3, 7]), (11, [0, 1, 4, 5]), (13, [0, 1, 6, 4]), (3, [0, 1, 4, 7]), (13, [0, 1, 6, 5]), (3, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (11, [0, 2, 3, 4]), (11, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (11, [0, 2, 4, 5]), (3, [0, 2, 4, 6]), (3, [0, 2, 4, 7]), (3, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (11, [0, 3, 4, 5]), (3, [0, 3, 4, 6]), (3, [0, 3, 4, 7]), (3, [0, 3, 5, 6]), (3, [0, 3, 5, 7]), (1, [0, 3, 6, 7]), (3, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (0, [1, 2, 3, 4]), (0, [1, 2, 3, 5]), (1, [1, 6, 2, 3]), (0, [1, 2, 3, 7]), (0, [1, 2, 4, 5]), (1, [1, 6, 2, 4]), (0, [1, 2, 4, 7]), (1, [1, 6, 2, 5]), (0, [1, 2, 5, 7]), (1, [1, 6, 2, 7]), (0, [1, 3, 4, 5]), (1, [1, 6, 3, 4]), (0, [1, 3, 4, 7]), (1, [1, 6, 3, 5]), (0, [1, 3, 5, 7]), (1, [1, 6, 3, 7]), (1, [1, 6, 4, 5]), (0, [1, 4, 5, 7]), (1, [1, 6, 4, 7]), (1, [1, 6, 5, 7]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK37_4 : checkFootprintTags B37 4 tags37_4 = true := by decide +kernel
theorem labelsOK37_4 : checkTagLabels models4 tags37_4 = true := by decide +kernel

def tags37_6 : List (RootTag 8) := [(1099, [0, 1, 2, 3, 4, 5]), (1101, [0, 1, 6, 2, 3, 4]), (75, [0, 1, 2, 3, 4, 7]), (1101, [0, 1, 6, 2, 3, 5]), (75, [0, 1, 2, 3, 5, 7]), (77, [0, 1, 6, 2, 3, 7]), (1101, [0, 1, 6, 2, 4, 5]), (75, [0, 1, 2, 4, 5, 7]), (77, [0, 1, 6, 2, 4, 7]), (77, [0, 1, 6, 2, 5, 7]), (1101, [0, 1, 6, 3, 4, 5]), (75, [0, 1, 3, 4, 5, 7]), (77, [0, 1, 6, 3, 4, 7]), (77, [0, 1, 6, 3, 5, 7]), (77, [0, 1, 6, 4, 5, 7]), (75, [0, 2, 3, 4, 5, 6]), (75, [0, 2, 3, 4, 5, 7]), (11, [0, 2, 3, 4, 6, 7]), (11, [0, 2, 3, 5, 6, 7]), (11, [0, 2, 4, 5, 6, 7]), (11, [0, 3, 4, 5, 6, 7]), (1, [1, 6, 2, 3, 4, 5]), (0, [1, 2, 3, 4, 5, 7]), (1, [1, 6, 2, 3, 4, 7]), (1, [1, 6, 2, 3, 5, 7]), (1, [1, 6, 2, 4, 5, 7]), (1, [1, 6, 3, 4, 5, 7]), (0, [2, 3, 4, 5, 6, 7])]
theorem tagsOK37_6 : checkFootprintTags B37 6 tags37_6 = true := by decide +kernel
theorem labelsOK37_6 : checkTagLabels models6 tags37_6 = true := by decide +kernel


theorem score37_0 : Erdos23Certificate89H8.block0 B37 = (29691544443415303680000000000000) := by decide +kernel


theorem score37_1 : fastTagged1 B37 tags37_4 + 0 = (0) := by decide +kernel


theorem score37_2 : Erdos23Certificate89H8.independentPairScore B37 + (tg3 B37 tags37_6 + 0) = (-72516343414269807360000000000000) := by decide +kernel


theorem score37_3 : fastTagged4 B37 tags37_4 + 0 = (6610260115292590428424667228160) := by decide +kernel


theorem score37_4 : taggedBlock4 B37 tags37_6 = (0) := by decide +kernel


theorem score37_5 : Erdos23Certificate89H8.block5 B37 = (-2595894144047043840000000000000) := by decide +kernel


theorem score37_6 : taggedBlock6 B37 tags37_6 = (0) := by decide +kernel


theorem score37_7 : taggedBlock7 B37 tags37_6 = (0) := by decide +kernel


theorem score37_8 : fastTagged15 B37 tags37_4 + 0 = (0) := by decide +kernel


theorem score37_9 : taggedBlock9 B37 tags37_6 = (0) := by decide +kernel


theorem score37_10 : fastTagged21 B37 tags37_4 + 0 = (14669235870520083116501789798400) := by decide +kernel


theorem score37_11 : taggedBlock11 B37 tags37_6 = (-20702734172068576320000000000000) := by decide +kernel


theorem score37_12 : taggedBlock12 B37 tags37_6 = (0) := by decide +kernel


theorem score37_13 : fastTagged29 B37 tags37_3 + 0 = (8926174643764156130757174739200) := by decide +kernel


theorem score37_14 : fastTagged30 B37 tags37_4 + 0 = (23790224877787221882929229288960) := by decide +kernel


theorem score37_15 : fastTagged31 B37 tags37_4 + 0 = (20036164694266385889911619609600) := by decide +kernel


theorem score37_16 : taggedBlock16 B37 tags37_6 = (0) := by decide +kernel


theorem score37_17 : fastTagged37 B37 tags37_3 + 0 = (34803006679747921997170940659200) := by decide +kernel


theorem score37_18 : taggedBlock18 B37 tags37_6 = (-5622529688539283520000000000000) := by decide +kernel


theorem score37_19 : fastTagged43 B37 tags37_4 + 0 = (-14129823937591367791458663513600) := by decide +kernel


theorem score37_20 : taggedBlock20 B37 tags37_6 = (-52363738529613181440000000000000) := by decide +kernel


theorem score37_21 : fastTagged48 B37 tags37_3 + 0 = (4180662191353793280046746912000) := by decide +kernel


theorem score37_22 : quadFast49 B37 tags37_2 + 0 = (8286093843369143679011356992000) := by decide +kernel


theorem score37_23 : taggedBlock23 B37 tags37_6 = (0) := by decide +kernel


theorem score37_24 : fastTagged51 B37 tags37_2 + 0 = (-4999712951535683175366459148800) := by decide +kernel


theorem score37_25 : Erdos23Certificate89H8.block25 B37 = (39024671963402974464000000000000) := by decide +kernel


theorem score37_26 : taggedBlock26 B37 tags37_6 = (4692078958845579840000000000000) := by decide +kernel


theorem score37_27 : Erdos23Certificate89H8.compressedBlock27 B37 = (-21901073946067229760000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked37 : score (Erdos23Enumeration.matrix 8 0x1044b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B37 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B37 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B37 x y = Erdos23Certificate89H8Core.B37 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B37 symmetric Erdos23Certificate89H8Core.tags37_2  Erdos23Certificate89H8Core.tags37_3  Erdos23Certificate89H8Core.tags37_4  Erdos23Certificate89H8Core.tags37_6
    Erdos23Certificate89H8Core.tagsOK37_2 Erdos23Certificate89H8Core.labelsOK37_2 Erdos23Certificate89H8Core.tagsOK37_3 Erdos23Certificate89H8Core.labelsOK37_3 Erdos23Certificate89H8Core.tagsOK37_4 Erdos23Certificate89H8Core.labelsOK37_4 Erdos23Certificate89H8Core.tagsOK37_6 Erdos23Certificate89H8Core.labelsOK37_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score37_0, Erdos23Certificate89H8Core.score37_1, Erdos23Certificate89H8Core.score37_2, Erdos23Certificate89H8Core.score37_3, Erdos23Certificate89H8Core.score37_4, Erdos23Certificate89H8Core.score37_5, Erdos23Certificate89H8Core.score37_6, Erdos23Certificate89H8Core.score37_7, Erdos23Certificate89H8Core.score37_8, Erdos23Certificate89H8Core.score37_9, Erdos23Certificate89H8Core.score37_10, Erdos23Certificate89H8Core.score37_11, Erdos23Certificate89H8Core.score37_12, Erdos23Certificate89H8Core.score37_13, Erdos23Certificate89H8Core.score37_14, Erdos23Certificate89H8Core.score37_15, Erdos23Certificate89H8Core.score37_16, Erdos23Certificate89H8Core.score37_17, Erdos23Certificate89H8Core.score37_18, Erdos23Certificate89H8Core.score37_19, Erdos23Certificate89H8Core.score37_20, Erdos23Certificate89H8Core.score37_21, Erdos23Certificate89H8Core.score37_22, Erdos23Certificate89H8Core.score37_23, Erdos23Certificate89H8Core.score37_24, Erdos23Certificate89H8Core.score37_25, Erdos23Certificate89H8Core.score37_26, Erdos23Certificate89H8Core.score37_27]
  decide +kernel

end Erdos23Certificate89H8

