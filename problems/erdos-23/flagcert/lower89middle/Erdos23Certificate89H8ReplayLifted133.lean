import Erdos23Certificate89H7SmallLookup133
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B133 : Matrix 8 := fromRows 8 #[38, 73, 17, 18, 12, 65, 34, 0]

def tags133_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK133_2 : checkFootprintTags B133 2 tags133_2 = true := by decide +kernel
theorem labelsOK133_2 : checkTagLabels models2 tags133_2 = true := by decide +kernel

def tags133_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (3, [5, 0, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [1, 6, 2]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (0, [1, 4, 7]), (3, [6, 1, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [5, 6, 2]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [5, 6, 4]), (0, [4, 5, 7]), (0, [4, 6, 7]), (1, [5, 6, 7])]
theorem tagsOK133_3 : checkFootprintTags B133 3 tags133_3 = true := by decide +kernel
theorem labelsOK133_3 : checkTagLabels models3 tags133_3 = true := by decide +kernel

def tags133_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (3, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (3, [0, 1, 5, 4]), (3, [1, 0, 6, 4]), (1, [0, 1, 4, 7]), (30, [0, 6, 1, 5]), (3, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 5, 6, 2]), (3, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (12, [0, 3, 4, 5]), (1, [3, 4, 0, 6]), (1, [3, 4, 0, 7]), (3, [5, 0, 6, 3]), (1, [0, 5, 3, 7]), (0, [0, 3, 6, 7]), (3, [5, 0, 6, 4]), (1, [0, 5, 4, 7]), (0, [0, 4, 6, 7]), (3, [5, 0, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (3, [1, 3, 6, 2]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (12, [1, 2, 4, 6]), (1, [2, 4, 1, 7]), (3, [6, 1, 5, 2]), (0, [1, 2, 5, 7]), (1, [1, 6, 2, 7]), (3, [3, 1, 4, 5]), (13, [1, 3, 4, 6]), (3, [3, 1, 4, 7]), (13, [1, 6, 5, 3]), (1, [1, 3, 5, 7]), (3, [1, 3, 6, 7]), (3, [6, 1, 5, 4]), (0, [1, 4, 5, 7]), (1, [1, 6, 4, 7]), (3, [6, 1, 5, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (1, [5, 6, 2, 3]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (12, [2, 5, 6, 4]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [5, 6, 2, 7]), (12, [3, 5, 6, 4]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (1, [5, 6, 3, 7]), (1, [5, 6, 4, 7])]
theorem tagsOK133_4 : checkFootprintTags B133 4 tags133_4 = true := by decide +kernel
theorem labelsOK133_4 : checkTagLabels models4 tags133_4 = true := by decide +kernel

def tags133_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [1, 2, 4, 3, 0, 6]), (236, [0, 3, 4, 2, 1, 7]), (1197, [0, 1, 6, 5, 3, 2]), (77, [0, 1, 3, 2, 5, 7]), (77, [1, 0, 2, 3, 6, 7]), (3298, [0, 6, 2, 4, 1, 5]), (77, [0, 2, 4, 1, 5, 7]), (86, [1, 2, 0, 4, 6, 7]), (94, [0, 6, 1, 5, 2, 7]), (3298, [1, 5, 3, 4, 0, 6]), (86, [0, 3, 1, 4, 5, 7]), (77, [1, 3, 4, 0, 6, 7]), (94, [1, 5, 0, 6, 3, 7]), (30, [0, 6, 1, 5, 4, 7]), (1196, [4, 5, 0, 2, 6, 3]), (86, [0, 4, 2, 3, 5, 7]), (13, [2, 4, 3, 0, 6, 7]), (13, [0, 5, 6, 2, 3, 7]), (86, [2, 5, 0, 6, 4, 7]), (76, [5, 3, 4, 0, 6, 7]), (1196, [4, 6, 1, 3, 5, 2]), (13, [3, 4, 2, 1, 5, 7]), (86, [1, 4, 3, 2, 6, 7]), (13, [1, 6, 5, 3, 2, 7]), (76, [6, 2, 4, 1, 5, 7]), (86, [3, 6, 1, 5, 4, 7]), (76, [4, 5, 6, 2, 3, 7])]
theorem tagsOK133_6 : checkFootprintTags B133 6 tags133_6 = true := by decide +kernel
theorem labelsOK133_6 : checkTagLabels models6 tags133_6 = true := by decide +kernel


theorem score133_0 : Erdos23Certificate89H8.block0 B133 = (3947430764153479680000000000000) := by decide +kernel


theorem score133_1 : fastTagged1 B133 tags133_4 + 0 = (2183843355042376516963265003520) := by decide +kernel


theorem score133_2 : Erdos23Certificate89H8.independentPairScore B133 + (tg3 B133 tags133_6 + 0) = (0) := by decide +kernel


theorem score133_3 : fastTagged4 B133 tags133_4 + 0 = (-1010168804857646857751591746560) := by decide +kernel


theorem score133_4 : taggedBlock4 B133 tags133_6 = (0) := by decide +kernel


theorem score133_5 : Erdos23Certificate89H8.block5 B133 = (532491106471188480000000000000) := by decide +kernel


theorem score133_6 : taggedBlock6 B133 tags133_6 = (0) := by decide +kernel


theorem score133_7 : taggedBlock7 B133 tags133_6 = (0) := by decide +kernel


theorem score133_8 : fastTagged15 B133 tags133_4 + 0 = (1452342656132391610871653501440) := by decide +kernel


theorem score133_9 : taggedBlock9 B133 tags133_6 = (-5206738187214260928000000000000) := by decide +kernel


theorem score133_10 : fastTagged21 B133 tags133_4 + 0 = (-4968106694533586656359074718720) := by decide +kernel


theorem score133_11 : taggedBlock11 B133 tags133_6 = (-11758207857860721773079127872000) := by decide +kernel


theorem score133_12 : taggedBlock12 B133 tags133_6 = (1722519671615677934473009536000) := by decide +kernel


theorem score133_13 : memoGram29 B133 tags133_3 + 0 = (954756682036277079102800025600) := by
  have symm : Symmetric B133 := by
    change ∀ a b : Fin 8, B133 a b = B133 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B133 tags133_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B133 symm tags133_3 tagsOK133_3 labelsOK133_3,
    ← Erdos23Certificate89H8.coreBlock13 B133 symm]
  have same : B133 = Erdos23Enumeration.matrix 8 0x110713 := packedMatrix_eq 8 0x110713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_133


theorem score133_14 : fusedGram30 B133 tags133_4 + 0 = (-7749722160377107345238679025920) := by decide +kernel


theorem score133_15 : fastTagged31 B133 tags133_4 + 0 = (-2211218137048094386206363747840) := by decide +kernel


theorem score133_16 : taggedBlock16 B133 tags133_6 = (14553436247746038720000000000000) := by decide +kernel


theorem score133_17 : memoGram37 B133 tags133_3 + 0 = (11433555377398466071884891043200) := by
  have symm : Symmetric B133 := by
    change ∀ a b : Fin 8, B133 a b = B133 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B133 tags133_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B133 symm tags133_3 tagsOK133_3 labelsOK133_3,
    ← Erdos23Certificate89H8.coreBlock17 B133 symm]
  have same : B133 = Erdos23Enumeration.matrix 8 0x110713 := packedMatrix_eq 8 0x110713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_133


theorem score133_18 : taggedBlock18 B133 tags133_6 = (-4525734184182953280000000000000) := by decide +kernel


theorem score133_19 : fastTagged43 B133 tags133_4 + 0 = (-7943720548636455777260680965120) := by decide +kernel


theorem score133_20 : taggedBlock20 B133 tags133_6 = (3465359615845733760000000000000) := by decide +kernel


theorem score133_21 : memoGram48 B133 tags133_3 + 0 = (-2311679536961915111373137817600) := by
  have symm : Symmetric B133 := by
    change ∀ a b : Fin 8, B133 a b = B133 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B133 tags133_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B133 symm tags133_3 tagsOK133_3 labelsOK133_3,
    ← Erdos23Certificate89H8.coreBlock21 B133 symm]
  have same : B133 = Erdos23Enumeration.matrix 8 0x110713 := packedMatrix_eq 8 0x110713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_133


theorem score133_22 : quadFast49 B133 tags133_2 + 0 = (3676521762563775686799860160000) := by
  have symm : Symmetric B133 := by
    change ∀ a b : Fin 8, B133 a b = B133 b a
    decide +kernel
  rw [quadFast_eq49 B133 symm tags133_2 tagsOK133_2]
  change taggedBlock22 B133 tags133_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B133 symm tags133_2 tagsOK133_2 labelsOK133_2,
    ← Erdos23Certificate89H8.coreBlock22 B133 symm]
  have same : B133 = Erdos23Enumeration.matrix 8 0x110713 := packedMatrix_eq 8 0x110713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_133


theorem score133_23 : taggedBlock23 B133 tags133_6 = (0) := by decide +kernel


theorem score133_24 : memoGram51 B133 tags133_2 + 0 = (-2419908768037246463042997254400) := by
  have symm : Symmetric B133 := by
    change ∀ a b : Fin 8, B133 a b = B133 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B133 tags133_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B133 symm tags133_2 tagsOK133_2 labelsOK133_2,
    ← Erdos23Certificate89H8.coreBlock24 B133 symm]
  have same : B133 = Erdos23Enumeration.matrix 8 0x110713 := packedMatrix_eq 8 0x110713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_133


theorem score133_25 : Erdos23Certificate89H8.block25 B133 = (6350386882806134784000000000000) := by decide +kernel


theorem score133_26 : taggedBlock26 B133 tags133_6 = (0) := by decide +kernel


theorem score133_27 : Erdos23Certificate89H8.compressedBlock27 B133 = (-277613033131969920000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked133 : score (Erdos23Enumeration.matrix 8 0x110713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B133 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B133 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B133 x y = Erdos23Certificate89H8Core.B133 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B133 symmetric Erdos23Certificate89H8Core.tags133_2  Erdos23Certificate89H8Core.tags133_3  Erdos23Certificate89H8Core.tags133_4  Erdos23Certificate89H8Core.tags133_6
    Erdos23Certificate89H8Core.tagsOK133_2 Erdos23Certificate89H8Core.labelsOK133_2 Erdos23Certificate89H8Core.tagsOK133_3 Erdos23Certificate89H8Core.labelsOK133_3 Erdos23Certificate89H8Core.tagsOK133_4 Erdos23Certificate89H8Core.labelsOK133_4 Erdos23Certificate89H8Core.tagsOK133_6 Erdos23Certificate89H8Core.labelsOK133_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score133_0, Erdos23Certificate89H8Core.score133_1, Erdos23Certificate89H8Core.score133_2, Erdos23Certificate89H8Core.score133_3, Erdos23Certificate89H8Core.score133_4, Erdos23Certificate89H8Core.score133_5, Erdos23Certificate89H8Core.score133_6, Erdos23Certificate89H8Core.score133_7, Erdos23Certificate89H8Core.score133_8, Erdos23Certificate89H8Core.score133_9, Erdos23Certificate89H8Core.score133_10, Erdos23Certificate89H8Core.score133_11, Erdos23Certificate89H8Core.score133_12, Erdos23Certificate89H8Core.score133_13, Erdos23Certificate89H8Core.score133_14, Erdos23Certificate89H8Core.score133_15, Erdos23Certificate89H8Core.score133_16, Erdos23Certificate89H8Core.score133_17, Erdos23Certificate89H8Core.score133_18, Erdos23Certificate89H8Core.score133_19, Erdos23Certificate89H8Core.score133_20, Erdos23Certificate89H8Core.score133_21, Erdos23Certificate89H8Core.score133_22, Erdos23Certificate89H8Core.score133_23, Erdos23Certificate89H8Core.score133_24, Erdos23Certificate89H8Core.score133_25, Erdos23Certificate89H8Core.score133_26, Erdos23Certificate89H8Core.score133_27]
  decide +kernel

end Erdos23Certificate89H8
