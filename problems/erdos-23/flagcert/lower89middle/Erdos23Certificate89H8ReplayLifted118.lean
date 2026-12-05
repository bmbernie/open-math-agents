import Erdos23Certificate89H7SmallLookup118
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B118 : Matrix 8 := fromRows 8 #[102, 137, 17, 18, 12, 1, 1, 2]

def tags118_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK118_2 : checkFootprintTags B118 2 tags118_2 = true := by decide +kernel
theorem labelsOK118_2 : checkTagLabels models2 tags118_2 = true := by decide +kernel

def tags118_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (1, [0, 5, 4]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 7, 2]), (3, [3, 1, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (3, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (1, [1, 7, 4]), (0, [1, 5, 6]), (1, [1, 7, 5]), (1, [1, 7, 6]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK118_3 : checkFootprintTags B118 3 tags118_3 = true := by decide +kernel
theorem labelsOK118_3 : checkTagLabels models3 tags118_3 = true := by decide +kernel

def tags118_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (13, [0, 1, 7, 2]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (13, [0, 1, 3, 6]), (11, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (3, [0, 1, 6, 4]), (3, [1, 0, 7, 4]), (11, [0, 1, 5, 6]), (13, [0, 1, 7, 5]), (13, [0, 1, 7, 6]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (3, [0, 2, 6, 3]), (1, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (3, [0, 2, 6, 7]), (12, [0, 3, 4, 5]), (12, [0, 3, 4, 6]), (1, [3, 4, 0, 7]), (3, [0, 5, 6, 3]), (1, [0, 5, 3, 7]), (1, [0, 6, 3, 7]), (3, [0, 5, 6, 4]), (1, [0, 5, 4, 7]), (1, [0, 6, 4, 7]), (3, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (1, [1, 3, 2, 6]), (3, [1, 3, 7, 2]), (1, [2, 4, 1, 5]), (1, [2, 4, 1, 6]), (12, [1, 2, 4, 7]), (0, [1, 2, 5, 6]), (1, [1, 7, 2, 5]), (1, [1, 7, 2, 6]), (3, [3, 1, 4, 5]), (3, [3, 1, 4, 6]), (13, [1, 3, 4, 7]), (1, [1, 3, 5, 6]), (3, [1, 3, 7, 5]), (3, [1, 3, 7, 6]), (0, [1, 4, 5, 6]), (1, [1, 7, 4, 5]), (1, [1, 7, 4, 6]), (1, [1, 7, 5, 6]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (1, [2, 4, 5, 6]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (1, [3, 4, 5, 6]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK118_4 : checkFootprintTags B118 4 tags118_4 = true := by decide +kernel
theorem labelsOK118_4 : checkTagLabels models4 tags118_4 = true := by decide +kernel

def tags118_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [0, 3, 4, 2, 1, 6]), (1260, [1, 2, 4, 3, 0, 7]), (1101, [0, 1, 3, 2, 5, 6]), (1109, [0, 1, 3, 7, 2, 5]), (1109, [0, 1, 3, 7, 2, 6]), (1101, [0, 2, 4, 1, 5, 6]), (1187, [0, 1, 2, 4, 7, 5]), (1187, [0, 1, 2, 4, 7, 6]), (1101, [0, 1, 7, 2, 5, 6]), (1110, [0, 3, 1, 4, 5, 6]), (1187, [1, 0, 3, 4, 5, 7]), (1187, [1, 0, 3, 4, 6, 7]), (1109, [0, 1, 3, 7, 5, 6]), (77, [0, 1, 7, 5, 6, 4]), (1110, [0, 4, 2, 3, 5, 6]), (86, [0, 4, 2, 3, 5, 7]), (86, [0, 4, 2, 3, 6, 7]), (11, [0, 2, 5, 6, 3, 7]), (77, [0, 2, 4, 5, 6, 7]), (76, [0, 3, 4, 5, 6, 7]), (13, [3, 4, 2, 1, 5, 6]), (86, [1, 4, 3, 2, 7, 5]), (86, [1, 4, 3, 2, 7, 6]), (3, [1, 3, 7, 2, 5, 6]), (12, [1, 2, 4, 7, 5, 6]), (13, [1, 3, 4, 7, 5, 6]), (3, [4, 2, 3, 5, 6, 7])]
theorem tagsOK118_6 : checkFootprintTags B118 6 tags118_6 = true := by decide +kernel
theorem labelsOK118_6 : checkTagLabels models6 tags118_6 = true := by decide +kernel


theorem score118_0 : Erdos23Certificate89H8.block0 B118 = (3947430764153479680000000000000) := by decide +kernel


theorem score118_1 : fastTagged1 B118 tags118_4 + 0 = (1961940545242427759189649194880) := by decide +kernel


theorem score118_2 : Erdos23Certificate89H8.independentPairScore B118 + (tg3 B118 tags118_6 + 0) = (0) := by decide +kernel


theorem score118_3 : fastTagged4 B118 tags118_4 + 0 = (-1343792901069915043882338240960) := by decide +kernel


theorem score118_4 : taggedBlock4 B118 tags118_6 = (0) := by decide +kernel


theorem score118_5 : Erdos23Certificate89H8.block5 B118 = (-9508769758414080000000000000) := by decide +kernel


theorem score118_6 : taggedBlock6 B118 tags118_6 = (19408431722731042475738225664000) := by decide +kernel


theorem score118_7 : taggedBlock7 B118 tags118_6 = (0) := by decide +kernel


theorem score118_8 : fastTagged15 B118 tags118_4 + 0 = (0) := by decide +kernel


theorem score118_9 : taggedBlock9 B118 tags118_6 = (-7108495073702557920000000000000) := by decide +kernel


theorem score118_10 : fastTagged21 B118 tags118_4 + 0 = (-5828740635347021131304540532480) := by decide +kernel


theorem score118_11 : taggedBlock11 B118 tags118_6 = (74563624587070080000000000000) := by decide +kernel


theorem score118_12 : taggedBlock12 B118 tags118_6 = (0) := by decide +kernel


theorem score118_13 : memoGram29 B118 tags118_3 + 0 = (-1400736737603030644094903856000) := by
  have symm : Symmetric B118 := by
    change ∀ a b : Fin 8, B118 a b = B118 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B118 tags118_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B118 symm tags118_3 tagsOK118_3 labelsOK118_3,
    ← Erdos23Certificate89H8.coreBlock13 B118 symm]
  have same : B118 = Erdos23Enumeration.matrix 8 0x408713 := packedMatrix_eq 8 0x408713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_118


theorem score118_14 : fusedGram30 B118 tags118_4 + 0 = (4166878333236906498632508890880) := by decide +kernel


theorem score118_15 : fastTagged31 B118 tags118_4 + 0 = (-2976121483300343706448905523200) := by decide +kernel


theorem score118_16 : taggedBlock16 B118 tags118_6 = (-4127216947919049600000000000000) := by decide +kernel


theorem score118_17 : memoGram37 B118 tags118_3 + 0 = (406948155666950142227654179200) := by
  have symm : Symmetric B118 := by
    change ∀ a b : Fin 8, B118 a b = B118 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B118 tags118_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B118 symm tags118_3 tagsOK118_3 labelsOK118_3,
    ← Erdos23Certificate89H8.coreBlock17 B118 symm]
  have same : B118 = Erdos23Enumeration.matrix 8 0x408713 := packedMatrix_eq 8 0x408713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_118


theorem score118_18 : taggedBlock18 B118 tags118_6 = (-12944165010298885440000000000000) := by decide +kernel


theorem score118_19 : fastTagged43 B118 tags118_4 + 0 = (-874772918437623398457540756480) := by decide +kernel


theorem score118_20 : taggedBlock20 B118 tags118_6 = (4375736276049452160000000000000) := by decide +kernel


theorem score118_21 : memoGram48 B118 tags118_3 + 0 = (-1724619259854733665820494451200) := by
  have symm : Symmetric B118 := by
    change ∀ a b : Fin 8, B118 a b = B118 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B118 tags118_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B118 symm tags118_3 tagsOK118_3 labelsOK118_3,
    ← Erdos23Certificate89H8.coreBlock21 B118 symm]
  have same : B118 = Erdos23Enumeration.matrix 8 0x408713 := packedMatrix_eq 8 0x408713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_118


theorem score118_22 : quadFast49 B118 tags118_2 + 0 = (-842963555974447807194867264000) := by
  have symm : Symmetric B118 := by
    change ∀ a b : Fin 8, B118 a b = B118 b a
    decide +kernel
  rw [quadFast_eq49 B118 symm tags118_2 tagsOK118_2]
  change taggedBlock22 B118 tags118_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B118 symm tags118_2 tagsOK118_2 labelsOK118_2,
    ← Erdos23Certificate89H8.coreBlock22 B118 symm]
  have same : B118 = Erdos23Enumeration.matrix 8 0x408713 := packedMatrix_eq 8 0x408713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_118


theorem score118_23 : taggedBlock23 B118 tags118_6 = (0) := by decide +kernel


theorem score118_24 : memoGram51 B118 tags118_2 + 0 = (-372215907564909441993333158400) := by
  have symm : Symmetric B118 := by
    change ∀ a b : Fin 8, B118 a b = B118 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B118 tags118_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B118 symm tags118_2 tagsOK118_2 labelsOK118_2,
    ← Erdos23Certificate89H8.coreBlock24 B118 symm]
  have same : B118 = Erdos23Enumeration.matrix 8 0x408713 := packedMatrix_eq 8 0x408713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_118


theorem score118_25 : Erdos23Certificate89H8.block25 B118 = (3147848880468171264000000000000) := by decide +kernel


theorem score118_26 : taggedBlock26 B118 tags118_6 = (0) := by decide +kernel


theorem score118_27 : Erdos23Certificate89H8.compressedBlock27 B118 = (1937949885948384000000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked118 : score (Erdos23Enumeration.matrix 8 0x408713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B118 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B118 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B118 x y = Erdos23Certificate89H8Core.B118 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B118 symmetric Erdos23Certificate89H8Core.tags118_2  Erdos23Certificate89H8Core.tags118_3  Erdos23Certificate89H8Core.tags118_4  Erdos23Certificate89H8Core.tags118_6
    Erdos23Certificate89H8Core.tagsOK118_2 Erdos23Certificate89H8Core.labelsOK118_2 Erdos23Certificate89H8Core.tagsOK118_3 Erdos23Certificate89H8Core.labelsOK118_3 Erdos23Certificate89H8Core.tagsOK118_4 Erdos23Certificate89H8Core.labelsOK118_4 Erdos23Certificate89H8Core.tagsOK118_6 Erdos23Certificate89H8Core.labelsOK118_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score118_0, Erdos23Certificate89H8Core.score118_1, Erdos23Certificate89H8Core.score118_2, Erdos23Certificate89H8Core.score118_3, Erdos23Certificate89H8Core.score118_4, Erdos23Certificate89H8Core.score118_5, Erdos23Certificate89H8Core.score118_6, Erdos23Certificate89H8Core.score118_7, Erdos23Certificate89H8Core.score118_8, Erdos23Certificate89H8Core.score118_9, Erdos23Certificate89H8Core.score118_10, Erdos23Certificate89H8Core.score118_11, Erdos23Certificate89H8Core.score118_12, Erdos23Certificate89H8Core.score118_13, Erdos23Certificate89H8Core.score118_14, Erdos23Certificate89H8Core.score118_15, Erdos23Certificate89H8Core.score118_16, Erdos23Certificate89H8Core.score118_17, Erdos23Certificate89H8Core.score118_18, Erdos23Certificate89H8Core.score118_19, Erdos23Certificate89H8Core.score118_20, Erdos23Certificate89H8Core.score118_21, Erdos23Certificate89H8Core.score118_22, Erdos23Certificate89H8Core.score118_23, Erdos23Certificate89H8Core.score118_24, Erdos23Certificate89H8Core.score118_25, Erdos23Certificate89H8Core.score118_26, Erdos23Certificate89H8Core.score118_27]
  decide +kernel

end Erdos23Certificate89H8
