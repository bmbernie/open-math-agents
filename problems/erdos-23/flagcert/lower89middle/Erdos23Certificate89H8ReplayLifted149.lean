import Erdos23Certificate89H7SmallLookup149
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B149 : Matrix 8 := fromRows 8 #[70, 41, 49, 18, 12, 134, 1, 32]

def tags149_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK149_2 : checkFootprintTags B149 2 tags149_2 = true := by decide +kernel
theorem labelsOK149_2 : checkTagLabels models2 tags149_2 = true := by decide +kernel

def tags149_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [0, 6, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (1, [5, 7, 0]), (1, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (3, [5, 1, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (0, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (3, [5, 2, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (1, [5, 7, 3]), (0, [3, 6, 7]), (0, [4, 5, 6]), (1, [5, 7, 4]), (0, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK149_3 : checkFootprintTags B149 3 tags149_3 = true := by decide +kernel
theorem labelsOK149_3 : checkTagLabels models3 tags149_3 = true := by decide +kernel

def tags149_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [0, 1, 3, 6]), (3, [1, 0, 3, 7]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (1, [0, 1, 4, 7]), (13, [0, 1, 5, 6]), (13, [1, 5, 7, 0]), (3, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [0, 2, 6, 3]), (1, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 5, 6]), (13, [2, 5, 7, 0]), (3, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (12, [0, 3, 4, 6]), (1, [3, 4, 0, 7]), (1, [0, 6, 3, 5]), (1, [5, 7, 0, 3]), (1, [0, 6, 3, 7]), (1, [0, 6, 4, 5]), (1, [5, 7, 0, 4]), (1, [0, 6, 4, 7]), (12, [0, 5, 7, 6]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (3, [5, 1, 2, 6]), (11, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (3, [1, 3, 5, 6]), (13, [1, 5, 7, 3]), (1, [1, 3, 6, 7]), (1, [1, 5, 4, 6]), (3, [5, 1, 7, 4]), (0, [1, 4, 6, 7]), (3, [5, 1, 7, 6]), (13, [2, 4, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (1, [2, 5, 3, 6]), (3, [5, 2, 7, 3]), (0, [2, 3, 6, 7]), (3, [2, 4, 5, 6]), (13, [2, 5, 7, 4]), (1, [2, 4, 6, 7]), (3, [5, 2, 7, 6]), (1, [3, 4, 5, 6]), (12, [3, 5, 7, 4]), (1, [3, 4, 6, 7]), (1, [5, 7, 3, 6]), (1, [5, 7, 4, 6])]
theorem tagsOK149_4 : checkFootprintTags B149 4 tags149_4 = true := by decide +kernel
theorem labelsOK149_4 : checkTagLabels models4 tags149_4 = true := by decide +kernel

def tags149_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (1260, [0, 3, 4, 2, 1, 6]), (236, [0, 3, 4, 2, 1, 7]), (1197, [0, 1, 5, 2, 3, 6]), (1197, [1, 5, 2, 0, 7, 3]), (77, [0, 1, 3, 2, 6, 7]), (1197, [0, 2, 5, 1, 4, 6]), (1197, [2, 5, 1, 0, 7, 4]), (77, [0, 2, 4, 1, 6, 7]), (1182, [0, 5, 1, 2, 7, 6]), (1187, [1, 0, 3, 4, 6, 5]), (1187, [1, 3, 5, 7, 4, 0]), (86, [0, 3, 1, 4, 6, 7]), (1187, [1, 0, 5, 7, 6, 3]), (86, [0, 5, 1, 7, 6, 4]), (1187, [2, 0, 4, 3, 6, 5]), (1187, [2, 4, 5, 7, 3, 0]), (86, [0, 4, 2, 3, 6, 7]), (86, [0, 5, 2, 7, 6, 3]), (1187, [2, 0, 5, 7, 6, 4]), (1184, [0, 3, 5, 7, 4, 6]), (236, [1, 2, 4, 3, 5, 6]), (1260, [5, 3, 4, 2, 1, 7]), (13, [3, 4, 2, 1, 6, 7]), (77, [5, 1, 3, 2, 7, 6]), (77, [5, 2, 4, 1, 7, 6]), (86, [3, 5, 1, 7, 4, 6]), (86, [4, 5, 2, 7, 3, 6])]
theorem tagsOK149_6 : checkFootprintTags B149 6 tags149_6 = true := by decide +kernel
theorem labelsOK149_6 : checkTagLabels models6 tags149_6 = true := by decide +kernel


theorem score149_0 : Erdos23Certificate89H8.block0 B149 = (-8924626075477432320000000000000) := by decide +kernel


theorem score149_1 : fastTagged1 B149 tags149_4 + 0 = (9631198795107983020910544481920) := by decide +kernel


theorem score149_2 : Erdos23Certificate89H8.independentPairScore B149 + (tg3 B149 tags149_6 + 0) = (-4522267804532067821311220448000) := by decide +kernel


theorem score149_3 : fastTagged4 B149 tags149_4 + 0 = (-162023534031271815665635783680) := by decide +kernel


theorem score149_4 : taggedBlock4 B149 tags149_6 = (0) := by decide +kernel


theorem score149_5 : Erdos23Certificate89H8.block5 B149 = (722666501639470080000000000000) := by decide +kernel


theorem score149_6 : taggedBlock6 B149 tags149_6 = (-6712487096124902400000000000000) := by decide +kernel


theorem score149_7 : taggedBlock7 B149 tags149_6 = (0) := by decide +kernel


theorem score149_8 : fastTagged15 B149 tags149_4 + 0 = (31764988721710531166049122641920) := by decide +kernel


theorem score149_9 : taggedBlock9 B149 tags149_6 = (-28151217656327614464000000000000) := by decide +kernel


theorem score149_10 : fastTagged21 B149 tags149_4 + 0 = (10278529081995259097935363203840) := by decide +kernel


theorem score149_11 : taggedBlock11 B149 tags149_6 = (0) := by decide +kernel


theorem score149_12 : taggedBlock12 B149 tags149_6 = (0) := by decide +kernel


theorem score149_13 : memoGram29 B149 tags149_3 + 0 = (11658222040791517346901471264000) := by
  have symm : Symmetric B149 := by
    change ∀ a b : Fin 8, B149 a b = B149 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B149 tags149_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B149 symm tags149_3 tagsOK149_3 labelsOK149_3,
    ← Erdos23Certificate89H8.coreBlock13 B149 symm]
  have same : B149 = Erdos23Enumeration.matrix 8 0x4009b13 := packedMatrix_eq 8 0x4009b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_149


theorem score149_14 : fusedGram30 B149 tags149_4 + 0 = (-5533404272671018617012080874240) := by decide +kernel


theorem score149_15 : fastTagged31 B149 tags149_4 + 0 = (-1579020662376230803298189913600) := by decide +kernel


theorem score149_16 : taggedBlock16 B149 tags149_6 = (4127803909015248000000000000000) := by decide +kernel


theorem score149_17 : memoGram37 B149 tags149_3 + 0 = (77872489407827414172716659200) := by
  have symm : Symmetric B149 := by
    change ∀ a b : Fin 8, B149 a b = B149 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B149 tags149_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B149 symm tags149_3 tagsOK149_3 labelsOK149_3,
    ← Erdos23Certificate89H8.coreBlock17 B149 symm]
  have same : B149 = Erdos23Enumeration.matrix 8 0x4009b13 := packedMatrix_eq 8 0x4009b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_149


theorem score149_18 : taggedBlock18 B149 tags149_6 = (-7209408360166467840000000000000) := by decide +kernel


theorem score149_19 : fastTagged43 B149 tags149_4 + 0 = (2508443822756364515780494302720) := by decide +kernel


theorem score149_20 : taggedBlock20 B149 tags149_6 = (-13094515095090105600000000000000) := by decide +kernel


theorem score149_21 : memoGram48 B149 tags149_3 + 0 = (6669834444693776485198482336000) := by
  have symm : Symmetric B149 := by
    change ∀ a b : Fin 8, B149 a b = B149 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B149 tags149_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B149 symm tags149_3 tagsOK149_3 labelsOK149_3,
    ← Erdos23Certificate89H8.coreBlock21 B149 symm]
  have same : B149 = Erdos23Enumeration.matrix 8 0x4009b13 := packedMatrix_eq 8 0x4009b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_149


theorem score149_22 : quadFast49 B149 tags149_2 + 0 = (2380816174067959765722387264000) := by
  have symm : Symmetric B149 := by
    change ∀ a b : Fin 8, B149 a b = B149 b a
    decide +kernel
  rw [quadFast_eq49 B149 symm tags149_2 tagsOK149_2]
  change taggedBlock22 B149 tags149_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B149 symm tags149_2 tagsOK149_2 labelsOK149_2,
    ← Erdos23Certificate89H8.coreBlock22 B149 symm]
  have same : B149 = Erdos23Enumeration.matrix 8 0x4009b13 := packedMatrix_eq 8 0x4009b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_149


theorem score149_23 : taggedBlock23 B149 tags149_6 = (0) := by decide +kernel


theorem score149_24 : memoGram51 B149 tags149_2 + 0 = (2419197020528952900271627468800) := by
  have symm : Symmetric B149 := by
    change ∀ a b : Fin 8, B149 a b = B149 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B149 tags149_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B149 symm tags149_2 tagsOK149_2 labelsOK149_2,
    ← Erdos23Certificate89H8.coreBlock24 B149 symm]
  have same : B149 = Erdos23Enumeration.matrix 8 0x4009b13 := packedMatrix_eq 8 0x4009b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_149


theorem score149_25 : Erdos23Certificate89H8.block25 B149 = (-4955516881504358400000000000000) := by decide +kernel


theorem score149_26 : taggedBlock26 B149 tags149_6 = (0) := by decide +kernel


theorem score149_27 : Erdos23Certificate89H8.compressedBlock27 B149 = (-1496535576237313920000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked149 : score (Erdos23Enumeration.matrix 8 0x4009b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B149 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B149 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B149 x y = Erdos23Certificate89H8Core.B149 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B149 symmetric Erdos23Certificate89H8Core.tags149_2  Erdos23Certificate89H8Core.tags149_3  Erdos23Certificate89H8Core.tags149_4  Erdos23Certificate89H8Core.tags149_6
    Erdos23Certificate89H8Core.tagsOK149_2 Erdos23Certificate89H8Core.labelsOK149_2 Erdos23Certificate89H8Core.tagsOK149_3 Erdos23Certificate89H8Core.labelsOK149_3 Erdos23Certificate89H8Core.tagsOK149_4 Erdos23Certificate89H8Core.labelsOK149_4 Erdos23Certificate89H8Core.tagsOK149_6 Erdos23Certificate89H8Core.labelsOK149_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score149_0, Erdos23Certificate89H8Core.score149_1, Erdos23Certificate89H8Core.score149_2, Erdos23Certificate89H8Core.score149_3, Erdos23Certificate89H8Core.score149_4, Erdos23Certificate89H8Core.score149_5, Erdos23Certificate89H8Core.score149_6, Erdos23Certificate89H8Core.score149_7, Erdos23Certificate89H8Core.score149_8, Erdos23Certificate89H8Core.score149_9, Erdos23Certificate89H8Core.score149_10, Erdos23Certificate89H8Core.score149_11, Erdos23Certificate89H8Core.score149_12, Erdos23Certificate89H8Core.score149_13, Erdos23Certificate89H8Core.score149_14, Erdos23Certificate89H8Core.score149_15, Erdos23Certificate89H8Core.score149_16, Erdos23Certificate89H8Core.score149_17, Erdos23Certificate89H8Core.score149_18, Erdos23Certificate89H8Core.score149_19, Erdos23Certificate89H8Core.score149_20, Erdos23Certificate89H8Core.score149_21, Erdos23Certificate89H8Core.score149_22, Erdos23Certificate89H8Core.score149_23, Erdos23Certificate89H8Core.score149_24, Erdos23Certificate89H8Core.score149_25, Erdos23Certificate89H8Core.score149_26, Erdos23Certificate89H8Core.score149_27]
  decide +kernel

end Erdos23Certificate89H8
