import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B56 : Matrix 8 := fromRows 8 #[14, 49, 65, 129, 2, 2, 4, 8]

def tags56_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK56_2 : checkFootprintTags B56 2 tags56_2 = true := by decide +kernel
theorem labelsOK56_2 : checkTagLabels models2 tags56_2 = true := by decide +kernel

def tags56_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (1, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (3, [3, 0, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (1, [1, 4, 2]), (1, [1, 5, 2]), (1, [2, 6, 1]), (0, [1, 2, 7]), (1, [1, 4, 3]), (1, [1, 5, 3]), (0, [1, 3, 6]), (1, [3, 7, 1]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (1, [2, 6, 3]), (1, [3, 7, 2]), (0, [2, 4, 5]), (1, [2, 6, 4]), (0, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (1, [3, 7, 4]), (0, [3, 5, 6]), (1, [3, 7, 5]), (1, [3, 7, 6]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK56_3 : checkFootprintTags B56 3 tags56_3 = true := by decide +kernel
theorem labelsOK56_3 : checkTagLabels models3 tags56_3 = true := by decide +kernel

def tags56_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (13, [0, 1, 4, 2]), (13, [0, 1, 5, 2]), (13, [0, 2, 6, 1]), (3, [0, 1, 2, 7]), (13, [0, 1, 4, 3]), (13, [0, 1, 5, 3]), (3, [0, 1, 3, 6]), (13, [0, 3, 7, 1]), (11, [1, 0, 4, 5]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (3, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (13, [0, 2, 6, 3]), (13, [0, 3, 7, 2]), (1, [0, 2, 4, 5]), (3, [2, 0, 6, 4]), (1, [0, 2, 4, 7]), (3, [2, 0, 6, 5]), (1, [0, 2, 5, 7]), (3, [2, 0, 6, 7]), (1, [0, 3, 4, 5]), (1, [0, 3, 4, 6]), (3, [3, 0, 7, 4]), (1, [0, 3, 5, 6]), (3, [3, 0, 7, 5]), (3, [3, 0, 7, 6]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (1, [1, 4, 2, 3]), (1, [1, 5, 2, 3]), (1, [2, 6, 1, 3]), (1, [3, 7, 1, 2]), (3, [1, 4, 5, 2]), (12, [1, 2, 6, 4]), (1, [1, 4, 2, 7]), (12, [1, 2, 6, 5]), (1, [1, 5, 2, 7]), (1, [2, 6, 1, 7]), (3, [1, 4, 5, 3]), (1, [1, 4, 3, 6]), (12, [1, 3, 7, 4]), (1, [1, 5, 3, 6]), (12, [1, 3, 7, 5]), (1, [3, 7, 1, 6]), (3, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (0, [2, 3, 4, 5]), (1, [2, 6, 3, 4]), (1, [3, 7, 2, 4]), (1, [2, 6, 3, 5]), (1, [3, 7, 2, 5]), (12, [2, 3, 7, 6]), (1, [2, 6, 4, 5]), (0, [2, 4, 5, 7]), (1, [2, 6, 4, 7]), (1, [2, 6, 5, 7]), (0, [3, 4, 5, 6]), (1, [3, 7, 4, 5]), (1, [3, 7, 4, 6]), (1, [3, 7, 5, 6]), (0, [4, 5, 6, 7])]
theorem tagsOK56_4 : checkFootprintTags B56 4 tags56_4 = true := by decide +kernel
theorem labelsOK56_4 : checkTagLabels models4 tags56_4 = true := by decide +kernel

def tags56_6 : List (RootTag 8) := [(1109, [0, 1, 4, 5, 2, 3]), (1187, [0, 1, 2, 6, 4, 3]), (1187, [0, 1, 3, 7, 4, 2]), (1187, [0, 1, 2, 6, 5, 3]), (1187, [0, 1, 3, 7, 5, 2]), (1187, [0, 2, 3, 7, 6, 1]), (1110, [1, 2, 0, 6, 4, 5]), (77, [1, 0, 2, 4, 5, 7]), (86, [1, 2, 0, 6, 4, 7]), (86, [1, 2, 0, 6, 5, 7]), (77, [1, 0, 3, 4, 5, 6]), (1110, [1, 3, 0, 7, 4, 5]), (86, [1, 3, 0, 7, 4, 6]), (86, [1, 3, 0, 7, 5, 6]), (11, [1, 0, 4, 5, 6, 7]), (13, [0, 2, 6, 3, 4, 5]), (13, [0, 3, 7, 2, 4, 5]), (86, [2, 3, 0, 7, 6, 4]), (86, [2, 3, 0, 7, 6, 5]), (3, [2, 0, 6, 4, 5, 7]), (3, [3, 0, 7, 4, 5, 6]), (76, [1, 2, 6, 4, 5, 3]), (76, [1, 3, 7, 4, 5, 2]), (1184, [1, 2, 3, 7, 6, 4]), (1184, [1, 2, 3, 7, 6, 5]), (76, [1, 2, 6, 4, 5, 7]), (76, [1, 3, 7, 4, 5, 6]), (12, [2, 3, 7, 6, 4, 5])]
theorem tagsOK56_6 : checkFootprintTags B56 6 tags56_6 = true := by decide +kernel
theorem labelsOK56_6 : checkTagLabels models6 tags56_6 = true := by decide +kernel


theorem score56_0 : Erdos23Certificate89H8.block0 B56 = (16819487603784391680000000000000) := by decide +kernel


theorem score56_1 : fastTagged1 B56 tags56_4 + 0 = (-3020235660344331928260150238080) := by decide +kernel


theorem score56_2 : Erdos23Certificate89H8.independentPairScore B56 + (tg3 B56 tags56_6 + 0) = (-11746494994756944796821415584000) := by decide +kernel


theorem score56_3 : fastTagged4 B56 tags56_4 + 0 = (-2946237374548691407527401667840) := by decide +kernel


theorem score56_4 : taggedBlock4 B56 tags56_6 = (0) := by decide +kernel


theorem score56_5 : Erdos23Certificate89H8.block5 B56 = (627578804055329280000000000000) := by decide +kernel


theorem score56_6 : taggedBlock6 B56 tags56_6 = (49693693727310079952692291104000) := by decide +kernel


theorem score56_7 : taggedBlock7 B56 tags56_6 = (0) := by decide +kernel


theorem score56_8 : fastTagged15 B56 tags56_4 + 0 = (0) := by decide +kernel


theorem score56_9 : taggedBlock9 B56 tags56_6 = (-24147696889821415680000000000000) := by decide +kernel


theorem score56_10 : fastTagged21 B56 tags56_4 + 0 = (4261502661044039435742237273600) := by decide +kernel


theorem score56_11 : taggedBlock11 B56 tags56_6 = (973807589332892160000000000000) := by decide +kernel


theorem score56_12 : taggedBlock12 B56 tags56_6 = (0) := by decide +kernel


theorem score56_13 : fastTagged29 B56 tags56_3 + 0 = (6728257741235000817320471289600) := by decide +kernel


theorem score56_14 : fastTagged30 B56 tags56_4 + 0 = (-15310072051883926951922663316480) := by decide +kernel


theorem score56_15 : fastTagged31 B56 tags56_4 + 0 = (6054329002482127552893774823680) := by decide +kernel


theorem score56_16 : taggedBlock16 B56 tags56_6 = (-10591478196461648640000000000000) := by decide +kernel


theorem score56_17 : fastTagged37 B56 tags56_3 + 0 = (-6812117775337250163830082163200) := by decide +kernel


theorem score56_18 : taggedBlock18 B56 tags56_6 = (4921903576062063360000000000000) := by decide +kernel


theorem score56_19 : fastTagged43 B56 tags56_4 + 0 = (-7849494507083506694903055144960) := by decide +kernel


theorem score56_20 : taggedBlock20 B56 tags56_6 = (-9213763111464764160000000000000) := by decide +kernel


theorem score56_21 : fastTagged48 B56 tags56_3 + 0 = (977370402803134071065995584000) := by decide +kernel


theorem score56_22 : quadFast49 B56 tags56_2 + 0 = (-846336182114648168764460640000) := by decide +kernel


theorem score56_23 : taggedBlock23 B56 tags56_6 = (0) := by decide +kernel


theorem score56_24 : fastTagged51 B56 tags56_2 + 0 = (2290363943506248321340914700800) := by decide +kernel


theorem score56_25 : Erdos23Certificate89H8.block25 B56 = (-5353394330173405824000000000000) := by decide +kernel


theorem score56_26 : taggedBlock26 B56 tags56_6 = (0) := by decide +kernel


theorem score56_27 : Erdos23Certificate89H8.compressedBlock27 B56 = (4351475217406584960000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked56 : score (Erdos23Enumeration.matrix 8 0x102088b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B56 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B56 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B56 x y = Erdos23Certificate89H8Core.B56 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B56 symmetric Erdos23Certificate89H8Core.tags56_2  Erdos23Certificate89H8Core.tags56_3  Erdos23Certificate89H8Core.tags56_4  Erdos23Certificate89H8Core.tags56_6
    Erdos23Certificate89H8Core.tagsOK56_2 Erdos23Certificate89H8Core.labelsOK56_2 Erdos23Certificate89H8Core.tagsOK56_3 Erdos23Certificate89H8Core.labelsOK56_3 Erdos23Certificate89H8Core.tagsOK56_4 Erdos23Certificate89H8Core.labelsOK56_4 Erdos23Certificate89H8Core.tagsOK56_6 Erdos23Certificate89H8Core.labelsOK56_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score56_0, Erdos23Certificate89H8Core.score56_1, Erdos23Certificate89H8Core.score56_2, Erdos23Certificate89H8Core.score56_3, Erdos23Certificate89H8Core.score56_4, Erdos23Certificate89H8Core.score56_5, Erdos23Certificate89H8Core.score56_6, Erdos23Certificate89H8Core.score56_7, Erdos23Certificate89H8Core.score56_8, Erdos23Certificate89H8Core.score56_9, Erdos23Certificate89H8Core.score56_10, Erdos23Certificate89H8Core.score56_11, Erdos23Certificate89H8Core.score56_12, Erdos23Certificate89H8Core.score56_13, Erdos23Certificate89H8Core.score56_14, Erdos23Certificate89H8Core.score56_15, Erdos23Certificate89H8Core.score56_16, Erdos23Certificate89H8Core.score56_17, Erdos23Certificate89H8Core.score56_18, Erdos23Certificate89H8Core.score56_19, Erdos23Certificate89H8Core.score56_20, Erdos23Certificate89H8Core.score56_21, Erdos23Certificate89H8Core.score56_22, Erdos23Certificate89H8Core.score56_23, Erdos23Certificate89H8Core.score56_24, Erdos23Certificate89H8Core.score56_25, Erdos23Certificate89H8Core.score56_26, Erdos23Certificate89H8Core.score56_27]
  decide +kernel

end Erdos23Certificate89H8

