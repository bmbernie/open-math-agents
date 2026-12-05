import Erdos23Certificate89H7SmallLookup194
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B194 : Matrix 8 := fromRows 8 #[198, 41, 49, 18, 12, 198, 33, 33]

def tags194_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK194_2 : checkFootprintTags B194 2 tags194_2 = true := by decide +kernel
theorem labelsOK194_2 : checkTagLabels models2 tags194_2 = true := by decide +kernel

def tags194_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (3, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [0, 6, 3]), (1, [0, 7, 3]), (0, [0, 4, 5]), (1, [0, 6, 4]), (1, [0, 7, 4]), (3, [6, 0, 5]), (3, [7, 0, 5]), (3, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (3, [5, 1, 6]), (3, [5, 1, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (0, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (3, [5, 2, 6]), (3, [5, 2, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (1, [5, 7, 3]), (0, [3, 6, 7]), (1, [5, 6, 4]), (1, [5, 7, 4]), (0, [4, 6, 7]), (3, [5, 6, 7])]
theorem tagsOK194_3 : checkFootprintTags B194 3 tags194_3 = true := by decide +kernel
theorem labelsOK194_3 : checkTagLabels models3 tags194_3 = true := by decide +kernel

def tags194_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (11, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [0, 1, 3, 6]), (13, [0, 1, 3, 7]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (3, [0, 1, 7, 4]), (30, [0, 5, 1, 6]), (30, [0, 5, 1, 7]), (11, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [0, 2, 6, 3]), (3, [0, 2, 7, 3]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (13, [0, 2, 4, 7]), (30, [0, 5, 2, 6]), (30, [0, 5, 2, 7]), (11, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (12, [0, 3, 4, 6]), (12, [0, 3, 4, 7]), (3, [6, 0, 5, 3]), (3, [7, 0, 5, 3]), (3, [0, 6, 7, 3]), (3, [6, 0, 5, 4]), (3, [7, 0, 5, 4]), (3, [0, 6, 7, 4]), (30, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (11, [5, 1, 2, 6]), (11, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (13, [1, 5, 6, 3]), (13, [1, 5, 7, 3]), (1, [1, 3, 6, 7]), (3, [5, 1, 6, 4]), (3, [5, 1, 7, 4]), (0, [1, 4, 6, 7]), (11, [5, 1, 6, 7]), (13, [2, 4, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (3, [5, 2, 6, 3]), (3, [5, 2, 7, 3]), (0, [2, 3, 6, 7]), (13, [2, 5, 6, 4]), (13, [2, 5, 7, 4]), (1, [2, 4, 6, 7]), (11, [5, 2, 6, 7]), (12, [3, 5, 6, 4]), (12, [3, 5, 7, 4]), (1, [3, 4, 6, 7]), (3, [5, 6, 7, 3]), (3, [5, 6, 7, 4])]
theorem tagsOK194_4 : checkFootprintTags B194 4 tags194_4 = true := by decide +kernel
theorem labelsOK194_4 : checkTagLabels models4 tags194_4 = true := by decide +kernel

def tags194_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (1260, [0, 3, 4, 2, 1, 6]), (1260, [0, 3, 4, 2, 1, 7]), (3302, [0, 5, 1, 3, 2, 6]), (3302, [0, 5, 1, 3, 2, 7]), (1101, [0, 1, 3, 2, 6, 7]), (3302, [0, 5, 2, 4, 1, 6]), (3302, [0, 5, 2, 4, 1, 7]), (1101, [0, 2, 4, 1, 6, 7]), (3294, [0, 5, 1, 2, 6, 7]), (3298, [1, 6, 3, 4, 0, 5]), (3298, [1, 7, 3, 4, 0, 5]), (1110, [0, 3, 1, 4, 6, 7]), (3302, [0, 5, 1, 3, 6, 7]), (222, [0, 5, 1, 6, 7, 4]), (3298, [2, 6, 4, 3, 0, 5]), (3298, [2, 7, 4, 3, 0, 5]), (1110, [0, 4, 2, 3, 6, 7]), (222, [0, 5, 2, 6, 7, 3]), (3302, [0, 5, 2, 4, 6, 7]), (3296, [0, 5, 3, 4, 6, 7]), (1260, [5, 3, 4, 2, 1, 6]), (1260, [5, 3, 4, 2, 1, 7]), (13, [3, 4, 2, 1, 6, 7]), (1101, [5, 1, 3, 2, 6, 7]), (1101, [5, 2, 4, 1, 6, 7]), (1110, [5, 3, 1, 4, 6, 7]), (1110, [5, 4, 2, 3, 6, 7])]
theorem tagsOK194_6 : checkFootprintTags B194 6 tags194_6 = true := by decide +kernel
theorem labelsOK194_6 : checkTagLabels models6 tags194_6 = true := by decide +kernel


theorem score194_0 : Erdos23Certificate89H8.block0 B194 = (-34668739754739256320000000000000) := by decide +kernel


theorem score194_1 : fastTagged1 B194 tags194_4 + 0 = (-5903305067816606731996068963840) := by decide +kernel


theorem score194_2 : Erdos23Certificate89H8.independentPairScore B194 + (tg3 B194 tags194_6 + 0) = (0) := by decide +kernel


theorem score194_3 : fastTagged4 B194 tags194_4 + 0 = (-1684396479423393038090591274240) := by decide +kernel


theorem score194_4 : taggedBlock4 B194 tags194_6 = (-10568937212727150863800700352000) := by decide +kernel


theorem score194_5 : Erdos23Certificate89H8.block5 B194 = (1850179636696849920000000000000) := by decide +kernel


theorem score194_6 : taggedBlock6 B194 tags194_6 = (-5517632368710898259154186240000) := by decide +kernel


theorem score194_7 : taggedBlock7 B194 tags194_6 = (0) := by decide +kernel


theorem score194_8 : fastTagged15 B194 tags194_4 + 0 = (4030413070769655791618642192640) := by decide +kernel


theorem score194_9 : taggedBlock9 B194 tags194_6 = (277691294611463040000000000000) := by decide +kernel


theorem score194_10 : fastTagged21 B194 tags194_4 + 0 = (6908982198072218749280513329920) := by decide +kernel


theorem score194_11 : taggedBlock11 B194 tags194_6 = (-24097135065672696461269355520000) := by decide +kernel


theorem score194_12 : taggedBlock12 B194 tags194_6 = (217351693922267520000000000000) := by decide +kernel


theorem score194_13 : memoGram29 B194 tags194_3 + 0 = (11361305520932034411643878316800) := by
  have symm : Symmetric B194 := by
    change ∀ a b : Fin 8, B194 a b = B194 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B194 tags194_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B194 symm tags194_3 tagsOK194_3 labelsOK194_3,
    ← Erdos23Certificate89H8.coreBlock13 B194 symm]
  have same : B194 = Erdos23Enumeration.matrix 8 0x4309b13 := packedMatrix_eq 8 0x4309b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_194


theorem score194_14 : fusedGram30 B194 tags194_4 + 0 = (-2632891304815583837649227493120) := by decide +kernel


theorem score194_15 : fastTagged31 B194 tags194_4 + 0 = (-16512005413187154308654578897920) := by decide +kernel


theorem score194_16 : taggedBlock16 B194 tags194_6 = (0) := by decide +kernel


theorem score194_17 : memoGram37 B194 tags194_3 + 0 = (34505706314900927326951179187200) := by
  have symm : Symmetric B194 := by
    change ∀ a b : Fin 8, B194 a b = B194 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B194 tags194_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B194 symm tags194_3 tagsOK194_3 labelsOK194_3,
    ← Erdos23Certificate89H8.coreBlock17 B194 symm]
  have same : B194 = Erdos23Enumeration.matrix 8 0x4309b13 := packedMatrix_eq 8 0x4309b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_194


theorem score194_18 : taggedBlock18 B194 tags194_6 = (46581467378743503360000000000000) := by decide +kernel


theorem score194_19 : fastTagged43 B194 tags194_4 + 0 = (22456078900465380235054667758080) := by decide +kernel


theorem score194_20 : taggedBlock20 B194 tags194_6 = (7121188107407848320000000000000) := by decide +kernel


theorem score194_21 : memoGram48 B194 tags194_3 + 0 = (-8418634927781038289472590092800) := by
  have symm : Symmetric B194 := by
    change ∀ a b : Fin 8, B194 a b = B194 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B194 tags194_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B194 symm tags194_3 tagsOK194_3 labelsOK194_3,
    ← Erdos23Certificate89H8.coreBlock21 B194 symm]
  have same : B194 = Erdos23Enumeration.matrix 8 0x4309b13 := packedMatrix_eq 8 0x4309b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_194


theorem score194_22 : quadFast49 B194 tags194_2 + 0 = (2249198724155879483005721472000) := by
  have symm : Symmetric B194 := by
    change ∀ a b : Fin 8, B194 a b = B194 b a
    decide +kernel
  rw [quadFast_eq49 B194 symm tags194_2 tagsOK194_2]
  change taggedBlock22 B194 tags194_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B194 symm tags194_2 tagsOK194_2 labelsOK194_2,
    ← Erdos23Certificate89H8.coreBlock22 B194 symm]
  have same : B194 = Erdos23Enumeration.matrix 8 0x4309b13 := packedMatrix_eq 8 0x4309b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_194


theorem score194_23 : taggedBlock23 B194 tags194_6 = (0) := by decide +kernel


theorem score194_24 : memoGram51 B194 tags194_2 + 0 = (-1060959393245123923817549606400) := by
  have symm : Symmetric B194 := by
    change ∀ a b : Fin 8, B194 a b = B194 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B194 tags194_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B194 symm tags194_2 tagsOK194_2 labelsOK194_2,
    ← Erdos23Certificate89H8.coreBlock24 B194 symm]
  have same : B194 = Erdos23Enumeration.matrix 8 0x4309b13 := packedMatrix_eq 8 0x4309b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_194


theorem score194_25 : Erdos23Certificate89H8.block25 B194 = (-13867511554191601152000000000000) := by decide +kernel


theorem score194_26 : taggedBlock26 B194 tags194_6 = (0) := by decide +kernel


theorem score194_27 : Erdos23Certificate89H8.compressedBlock27 B194 = (-12735823169203263360000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked194 : score (Erdos23Enumeration.matrix 8 0x4309b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B194 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B194 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B194 x y = Erdos23Certificate89H8Core.B194 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B194 symmetric Erdos23Certificate89H8Core.tags194_2  Erdos23Certificate89H8Core.tags194_3  Erdos23Certificate89H8Core.tags194_4  Erdos23Certificate89H8Core.tags194_6
    Erdos23Certificate89H8Core.tagsOK194_2 Erdos23Certificate89H8Core.labelsOK194_2 Erdos23Certificate89H8Core.tagsOK194_3 Erdos23Certificate89H8Core.labelsOK194_3 Erdos23Certificate89H8Core.tagsOK194_4 Erdos23Certificate89H8Core.labelsOK194_4 Erdos23Certificate89H8Core.tagsOK194_6 Erdos23Certificate89H8Core.labelsOK194_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score194_0, Erdos23Certificate89H8Core.score194_1, Erdos23Certificate89H8Core.score194_2, Erdos23Certificate89H8Core.score194_3, Erdos23Certificate89H8Core.score194_4, Erdos23Certificate89H8Core.score194_5, Erdos23Certificate89H8Core.score194_6, Erdos23Certificate89H8Core.score194_7, Erdos23Certificate89H8Core.score194_8, Erdos23Certificate89H8Core.score194_9, Erdos23Certificate89H8Core.score194_10, Erdos23Certificate89H8Core.score194_11, Erdos23Certificate89H8Core.score194_12, Erdos23Certificate89H8Core.score194_13, Erdos23Certificate89H8Core.score194_14, Erdos23Certificate89H8Core.score194_15, Erdos23Certificate89H8Core.score194_16, Erdos23Certificate89H8Core.score194_17, Erdos23Certificate89H8Core.score194_18, Erdos23Certificate89H8Core.score194_19, Erdos23Certificate89H8Core.score194_20, Erdos23Certificate89H8Core.score194_21, Erdos23Certificate89H8Core.score194_22, Erdos23Certificate89H8Core.score194_23, Erdos23Certificate89H8Core.score194_24, Erdos23Certificate89H8Core.score194_25, Erdos23Certificate89H8Core.score194_26, Erdos23Certificate89H8Core.score194_27]
  decide +kernel

end Erdos23Certificate89H8
