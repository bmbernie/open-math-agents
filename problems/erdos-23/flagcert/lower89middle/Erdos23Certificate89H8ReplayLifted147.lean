import Erdos23Certificate89H7SmallLookup147
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B147 : Matrix 8 := fromRows 8 #[70, 169, 49, 18, 12, 6, 1, 2]

def tags147_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK147_2 : checkFootprintTags B147 2 tags147_2 = true := by decide +kernel
theorem labelsOK147_2 : checkTagLabels models2 tags147_2 = true := by decide +kernel

def tags147_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [0, 6, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (0, [0, 5, 7]), (1, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (1, [1, 7, 2]), (3, [3, 1, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (3, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (1, [1, 7, 4]), (1, [1, 5, 6]), (3, [1, 5, 7]), (1, [1, 7, 6]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (0, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK147_3 : checkFootprintTags B147 3 tags147_3 = true := by decide +kernel
theorem labelsOK147_3 : checkTagLabels models3 tags147_3 = true := by decide +kernel

def tags147_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (13, [0, 1, 7, 2]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [0, 1, 3, 6]), (11, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (3, [1, 0, 7, 4]), (13, [0, 1, 5, 6]), (11, [1, 0, 5, 7]), (13, [0, 1, 7, 6]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [0, 2, 6, 3]), (1, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 5, 6]), (3, [2, 0, 5, 7]), (3, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (12, [0, 3, 4, 6]), (1, [3, 4, 0, 7]), (1, [0, 6, 3, 5]), (0, [0, 3, 5, 7]), (1, [0, 6, 3, 7]), (1, [0, 6, 4, 5]), (0, [0, 4, 5, 7]), (1, [0, 6, 4, 7]), (1, [0, 6, 5, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (1, [1, 3, 2, 6]), (3, [1, 3, 7, 2]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (12, [1, 2, 4, 7]), (3, [5, 1, 2, 6]), (13, [1, 5, 2, 7]), (1, [1, 7, 2, 6]), (13, [1, 3, 4, 5]), (3, [3, 1, 4, 6]), (13, [1, 3, 4, 7]), (3, [1, 3, 5, 6]), (11, [1, 3, 5, 7]), (3, [1, 3, 7, 6]), (1, [1, 5, 4, 6]), (3, [1, 5, 7, 4]), (1, [1, 7, 4, 6]), (3, [1, 5, 7, 6]), (13, [2, 4, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (1, [2, 5, 3, 6]), (1, [2, 5, 3, 7]), (0, [2, 3, 6, 7]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK147_4 : checkFootprintTags B147 4 tags147_4 = true := by decide +kernel
theorem labelsOK147_4 : checkTagLabels models4 tags147_4 = true := by decide +kernel

def tags147_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (1260, [0, 3, 4, 2, 1, 6]), (1260, [1, 2, 4, 3, 0, 7]), (1197, [0, 1, 5, 2, 3, 6]), (1118, [1, 2, 0, 5, 3, 7]), (1109, [0, 1, 3, 7, 2, 6]), (1197, [0, 2, 5, 1, 4, 6]), (1182, [1, 2, 0, 5, 4, 7]), (1187, [0, 1, 2, 4, 7, 6]), (1197, [0, 1, 5, 2, 7, 6]), (1187, [1, 0, 3, 4, 6, 5]), (1101, [1, 3, 4, 0, 5, 7]), (1187, [1, 0, 3, 4, 6, 7]), (1101, [1, 0, 6, 3, 5, 7]), (77, [1, 0, 6, 5, 7, 4]), (1187, [2, 0, 4, 3, 6, 5]), (77, [2, 4, 3, 0, 5, 7]), (86, [0, 4, 2, 3, 6, 7]), (13, [0, 2, 5, 6, 3, 7]), (77, [2, 0, 6, 4, 5, 7]), (12, [0, 3, 4, 6, 5, 7]), (236, [1, 2, 4, 3, 5, 6]), (1260, [1, 2, 4, 3, 5, 7]), (86, [1, 4, 3, 2, 7, 6]), (77, [1, 5, 2, 3, 7, 6]), (86, [1, 2, 5, 4, 7, 6]), (77, [1, 3, 4, 5, 7, 6]), (13, [2, 4, 3, 5, 6, 7])]
theorem tagsOK147_6 : checkFootprintTags B147 6 tags147_6 = true := by decide +kernel
theorem labelsOK147_6 : checkTagLabels models6 tags147_6 = true := by decide +kernel


theorem score147_0 : Erdos23Certificate89H8.block0 B147 = (-8924626075477432320000000000000) := by decide +kernel


theorem score147_1 : fastTagged1 B147 tags147_4 + 0 = (56461376958686555682038002560) := by decide +kernel


theorem score147_2 : Erdos23Certificate89H8.independentPairScore B147 + (tg3 B147 tags147_6 + 0) = (0) := by decide +kernel


theorem score147_3 : fastTagged4 B147 tags147_4 + 0 = (986101597221873938820419328000) := by decide +kernel


theorem score147_4 : taggedBlock4 B147 tags147_6 = (0) := by decide +kernel


theorem score147_5 : Erdos23Certificate89H8.block5 B147 = (85578927825726720000000000000) := by decide +kernel


theorem score147_6 : taggedBlock6 B147 tags147_6 = (-17519862030251021856380794752000) := by decide +kernel


theorem score147_7 : taggedBlock7 B147 tags147_6 = (0) := by decide +kernel


theorem score147_8 : fastTagged15 B147 tags147_4 + 0 = (-1703566483154574541172051880960) := by decide +kernel


theorem score147_9 : taggedBlock9 B147 tags147_6 = (-7568455397516510112000000000000) := by decide +kernel


theorem score147_10 : fastTagged21 B147 tags147_4 + 0 = (3930800206995148713473209374720) := by decide +kernel


theorem score147_11 : taggedBlock11 B147 tags147_6 = (0) := by decide +kernel


theorem score147_12 : taggedBlock12 B147 tags147_6 = (0) := by decide +kernel


theorem score147_13 : memoGram29 B147 tags147_3 + 0 = (-1447554748222331815626981590400) := by
  have symm : Symmetric B147 := by
    change ∀ a b : Fin 8, B147 a b = B147 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B147 tags147_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B147 symm tags147_3 tagsOK147_3 labelsOK147_3,
    ← Erdos23Certificate89H8.coreBlock13 B147 symm]
  have same : B147 = Erdos23Enumeration.matrix 8 0x409b13 := packedMatrix_eq 8 0x409b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_147


theorem score147_14 : fusedGram30 B147 tags147_4 + 0 = (707729222128813326038988357120) := by decide +kernel


theorem score147_15 : fastTagged31 B147 tags147_4 + 0 = (724172603731390495590765521280) := by decide +kernel


theorem score147_16 : taggedBlock16 B147 tags147_6 = (-655400760015133440000000000000) := by decide +kernel


theorem score147_17 : memoGram37 B147 tags147_3 + 0 = (4642643311987991493139484774400) := by
  have symm : Symmetric B147 := by
    change ∀ a b : Fin 8, B147 a b = B147 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B147 tags147_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B147 symm tags147_3 tagsOK147_3 labelsOK147_3,
    ← Erdos23Certificate89H8.coreBlock17 B147 symm]
  have same : B147 = Erdos23Enumeration.matrix 8 0x409b13 := packedMatrix_eq 8 0x409b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_147


theorem score147_18 : taggedBlock18 B147 tags147_6 = (5303222852207353920000000000000) := by decide +kernel


theorem score147_19 : fastTagged43 B147 tags147_4 + 0 = (2245884458570675183833440422400) := by decide +kernel


theorem score147_20 : taggedBlock20 B147 tags147_6 = (9393519947175524160000000000000) := by decide +kernel


theorem score147_21 : memoGram48 B147 tags147_3 + 0 = (2492844394112533255248765696000) := by
  have symm : Symmetric B147 := by
    change ∀ a b : Fin 8, B147 a b = B147 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B147 tags147_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B147 symm tags147_3 tagsOK147_3 labelsOK147_3,
    ← Erdos23Certificate89H8.coreBlock21 B147 symm]
  have same : B147 = Erdos23Enumeration.matrix 8 0x409b13 := packedMatrix_eq 8 0x409b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_147


theorem score147_22 : quadFast49 B147 tags147_2 + 0 = (-9774584863338311212264992000) := by
  have symm : Symmetric B147 := by
    change ∀ a b : Fin 8, B147 a b = B147 b a
    decide +kernel
  rw [quadFast_eq49 B147 symm tags147_2 tagsOK147_2]
  change taggedBlock22 B147 tags147_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B147 symm tags147_2 tagsOK147_2 labelsOK147_2,
    ← Erdos23Certificate89H8.coreBlock22 B147 symm]
  have same : B147 = Erdos23Enumeration.matrix 8 0x409b13 := packedMatrix_eq 8 0x409b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_147


theorem score147_23 : taggedBlock23 B147 tags147_6 = (-1476236504993785920000000000000) := by decide +kernel


theorem score147_24 : memoGram51 B147 tags147_2 + 0 = (456305640594713012372224032000) := by
  have symm : Symmetric B147 := by
    change ∀ a b : Fin 8, B147 a b = B147 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B147 tags147_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B147 symm tags147_2 tagsOK147_2 labelsOK147_2,
    ← Erdos23Certificate89H8.coreBlock24 B147 symm]
  have same : B147 = Erdos23Enumeration.matrix 8 0x409b13 := packedMatrix_eq 8 0x409b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_147


theorem score147_25 : Erdos23Certificate89H8.block25 B147 = (4128085650341423232000000000000) := by decide +kernel


theorem score147_26 : taggedBlock26 B147 tags147_6 = (0) := by decide +kernel


theorem score147_27 : Erdos23Certificate89H8.compressedBlock27 B147 = (4033127084198446080000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked147 : score (Erdos23Enumeration.matrix 8 0x409b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B147 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B147 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B147 x y = Erdos23Certificate89H8Core.B147 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B147 symmetric Erdos23Certificate89H8Core.tags147_2  Erdos23Certificate89H8Core.tags147_3  Erdos23Certificate89H8Core.tags147_4  Erdos23Certificate89H8Core.tags147_6
    Erdos23Certificate89H8Core.tagsOK147_2 Erdos23Certificate89H8Core.labelsOK147_2 Erdos23Certificate89H8Core.tagsOK147_3 Erdos23Certificate89H8Core.labelsOK147_3 Erdos23Certificate89H8Core.tagsOK147_4 Erdos23Certificate89H8Core.labelsOK147_4 Erdos23Certificate89H8Core.tagsOK147_6 Erdos23Certificate89H8Core.labelsOK147_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score147_0, Erdos23Certificate89H8Core.score147_1, Erdos23Certificate89H8Core.score147_2, Erdos23Certificate89H8Core.score147_3, Erdos23Certificate89H8Core.score147_4, Erdos23Certificate89H8Core.score147_5, Erdos23Certificate89H8Core.score147_6, Erdos23Certificate89H8Core.score147_7, Erdos23Certificate89H8Core.score147_8, Erdos23Certificate89H8Core.score147_9, Erdos23Certificate89H8Core.score147_10, Erdos23Certificate89H8Core.score147_11, Erdos23Certificate89H8Core.score147_12, Erdos23Certificate89H8Core.score147_13, Erdos23Certificate89H8Core.score147_14, Erdos23Certificate89H8Core.score147_15, Erdos23Certificate89H8Core.score147_16, Erdos23Certificate89H8Core.score147_17, Erdos23Certificate89H8Core.score147_18, Erdos23Certificate89H8Core.score147_19, Erdos23Certificate89H8Core.score147_20, Erdos23Certificate89H8Core.score147_21, Erdos23Certificate89H8Core.score147_22, Erdos23Certificate89H8Core.score147_23, Erdos23Certificate89H8Core.score147_24, Erdos23Certificate89H8Core.score147_25, Erdos23Certificate89H8Core.score147_26, Erdos23Certificate89H8Core.score147_27]
  decide +kernel

end Erdos23Certificate89H8
