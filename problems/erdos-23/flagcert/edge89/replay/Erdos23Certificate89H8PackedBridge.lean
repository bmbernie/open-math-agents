import FlagReplayCorePair
import Erdos23Certificate89H8CoreBridge
import Erdos23Certificate89H8CoreTagged
import FlagReplayTaggedOrbit

namespace Erdos23Certificate89H8
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem checkedAutos (k w : ℕ) (xs : List (List (Fin k)))
    (ok : xs = Erd23Core.prunedRoots (Erd23Core.matrix k w) (Erd23Core.matrix k w)) :
    xs = compactRootLists (matrix k w) k (matrix k w) := by
  rw [ok, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private theorem taggedGroup1 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 4 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models4 ts = true) :
    Erdos23Certificate89H8Core.tg1 A ts = Erdos23Certificate89H8Core.g1 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models4 Erdos23Certificate89H8Core.modelOK4 ts valid
    0xc (by decide +kernel)
  have auto := checkedAutos 4 0xc Erdos23Certificate89H8Core.aut89_1 Erdos23Certificate89H8Core.autOK1
  unfold Erdos23Certificate89H8Core.tg1 Erdos23Certificate89H8Core.g1
  trans fastOrbitBlock 25 A (matrix 4 0xc) (listAveragedTwo (matrix 4 0xc) (Erd23Core.denseCoefficient 512 70 Erdos23Certificate89H8Core.vectors1 Erdos23Certificate89H8Core.ranks1))
  · apply orbitGramRoots_tagged_eq (k := 4) 25 A 0xc symmetry ts ok separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0xc) Erdos23Certificate89H8Core.aut89_1 auto, listAveragedTwo_eq]
  · exact (core_orbitGram 25 A (matrix 4 0xc) Erdos23Certificate89H8Core.autos1 auto (Erd23Core.denseCoefficient 512 70 Erdos23Certificate89H8Core.vectors1 Erdos23Certificate89H8Core.ranks1)).symm

private theorem taggedGroup2 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg2 A ts = Erdos23Certificate89H8Core.g2 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x0 (by decide +kernel)
  have auto := checkedAutos 6 0x0 Erdos23Certificate89H8Core.aut89_2 Erdos23Certificate89H8Core.autOK2
  unfold Erdos23Certificate89H8Core.tg2 Erdos23Certificate89H8Core.g2
  exact core_taggedPairScore_eq A ts ok 0x0 Erdos23Certificate89H8Core.aut89_2 auto separate _

theorem taggedGroup3 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg3 A ts = Erdos23Certificate89H8Core.g3 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x4a0 (by decide +kernel)
  have auto := checkedAutos 6 0x4a0 Erdos23Certificate89H8Core.aut89_3 Erdos23Certificate89H8Core.autOK3
  unfold Erdos23Certificate89H8Core.tg3 Erdos23Certificate89H8Core.g3
  exact core_taggedPairScore_eq A ts ok 0x4a0 Erdos23Certificate89H8Core.aut89_3 auto separate _

private theorem taggedGroup4 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 4 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models4 ts = true) :
    Erdos23Certificate89H8Core.tg4 A ts = Erdos23Certificate89H8Core.g4 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models4 Erdos23Certificate89H8Core.modelOK4 ts valid
    0x0 (by decide +kernel)
  have auto := checkedAutos 4 0x0 Erdos23Certificate89H8Core.aut89_4 Erdos23Certificate89H8Core.autOK4
  unfold Erdos23Certificate89H8Core.tg4 Erdos23Certificate89H8Core.g4
  trans fastOrbitBlock 25 A (matrix 4 0x0) (listAveragedTwo (matrix 4 0x0) (Erd23Core.denseCoefficient 512 177 Erdos23Certificate89H8Core.vectors4 Erdos23Certificate89H8Core.ranks4))
  · apply orbitGramRoots_tagged_eq (k := 4) 25 A 0x0 symmetry ts ok separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0x0) Erdos23Certificate89H8Core.aut89_4 auto, listAveragedTwo_eq]
  · exact (core_orbitGram 25 A (matrix 4 0x0) Erdos23Certificate89H8Core.autos4 auto (Erd23Core.denseCoefficient 512 177 Erdos23Certificate89H8Core.vectors4 Erdos23Certificate89H8Core.ranks4)).symm

private theorem taggedGroup5 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg5 A ts = Erdos23Certificate89H8Core.g5 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0xce0 (by decide +kernel)
  have auto := checkedAutos 6 0xce0 Erdos23Certificate89H8Core.aut89_5 Erdos23Certificate89H8Core.autOK5
  unfold Erdos23Certificate89H8Core.tg5 Erdos23Certificate89H8Core.g5
  exact core_taggedPairScore_eq A ts ok 0xce0 Erdos23Certificate89H8Core.aut89_5 auto separate _

private theorem taggedGroup6 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg6 A ts = Erdos23Certificate89H8Core.g6 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0xdf8 (by decide +kernel)
  have auto := checkedAutos 6 0xdf8 Erdos23Certificate89H8Core.aut89_6 Erdos23Certificate89H8Core.autOK6
  unfold Erdos23Certificate89H8Core.tg6 Erdos23Certificate89H8Core.g6
  exact core_taggedPairScore_eq A ts ok 0xdf8 Erdos23Certificate89H8Core.aut89_6 auto separate _

private theorem taggedGroup9 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg9 A ts = Erdos23Certificate89H8Core.g9 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0xde (by decide +kernel)
  have auto := checkedAutos 6 0xde Erdos23Certificate89H8Core.aut89_9 Erdos23Certificate89H8Core.autOK9
  unfold Erdos23Certificate89H8Core.tg9 Erdos23Certificate89H8Core.g9
  exact core_taggedPairScore_eq A ts ok 0xde Erdos23Certificate89H8Core.aut89_9 auto separate _

private theorem taggedGroup10 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg10 A ts = Erdos23Certificate89H8Core.g10 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0xcec (by decide +kernel)
  have auto := checkedAutos 6 0xcec Erdos23Certificate89H8Core.aut89_10 Erdos23Certificate89H8Core.autOK10
  unfold Erdos23Certificate89H8Core.tg10 Erdos23Certificate89H8Core.g10
  exact core_taggedPairScore_eq A ts ok 0xcec Erdos23Certificate89H8Core.aut89_10 auto separate _

private theorem taggedGroup11 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg11 A ts = Erdos23Certificate89H8Core.g11 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0xc (by decide +kernel)
  have auto := checkedAutos 6 0xc Erdos23Certificate89H8Core.aut89_11 Erdos23Certificate89H8Core.autOK11
  unfold Erdos23Certificate89H8Core.tg11 Erdos23Certificate89H8Core.g11
  exact core_taggedPairScore_eq A ts ok 0xc Erdos23Certificate89H8Core.aut89_11 auto separate _

private theorem taggedGroup12 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg12 A ts = Erdos23Certificate89H8Core.g12 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0xd78 (by decide +kernel)
  have auto := checkedAutos 6 0xd78 Erdos23Certificate89H8Core.aut89_12 Erdos23Certificate89H8Core.autOK12
  unfold Erdos23Certificate89H8Core.tg12 Erdos23Certificate89H8Core.g12
  exact core_taggedPairScore_eq A ts ok 0xd78 Erdos23Certificate89H8Core.aut89_12 auto separate _

private theorem taggedGroup13 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg13 A ts = Erdos23Certificate89H8Core.g13 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x3 (by decide +kernel)
  have auto := checkedAutos 6 0x3 Erdos23Certificate89H8Core.aut89_13 Erdos23Certificate89H8Core.autOK13
  unfold Erdos23Certificate89H8Core.tg13 Erdos23Certificate89H8Core.g13
  exact core_taggedPairScore_eq A ts ok 0x3 Erdos23Certificate89H8Core.aut89_13 auto separate _

private theorem taggedGroup14 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg14 A ts = Erdos23Certificate89H8Core.g14 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0xd70 (by decide +kernel)
  have auto := checkedAutos 6 0xd70 Erdos23Certificate89H8Core.aut89_14 Erdos23Certificate89H8Core.autOK14
  unfold Erdos23Certificate89H8Core.tg14 Erdos23Certificate89H8Core.g14
  exact core_taggedPairScore_eq A ts ok 0xd70 Erdos23Certificate89H8Core.aut89_14 auto separate _

private theorem taggedGroup15 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 4 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models4 ts = true) :
    Erdos23Certificate89H8Core.tg15 A ts = Erdos23Certificate89H8Core.g15 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models4 Erdos23Certificate89H8Core.modelOK4 ts valid
    0x1e (by decide +kernel)
  have auto := checkedAutos 4 0x1e Erdos23Certificate89H8Core.aut89_15 Erdos23Certificate89H8Core.autOK15
  unfold Erdos23Certificate89H8Core.tg15 Erdos23Certificate89H8Core.g15
  trans fastOrbitBlock 25 A (matrix 4 0x1e) (listAveragedTwo (matrix 4 0x1e) (Erd23Core.denseCoefficient 512 46 Erdos23Certificate89H8Core.vectors15 Erdos23Certificate89H8Core.ranks15))
  · apply orbitGramRoots_tagged_eq (k := 4) 25 A 0x1e symmetry ts ok separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0x1e) Erdos23Certificate89H8Core.aut89_15 auto, listAveragedTwo_eq]
  · exact (core_orbitGram 25 A (matrix 4 0x1e) Erdos23Certificate89H8Core.autos15 auto (Erd23Core.denseCoefficient 512 46 Erdos23Certificate89H8Core.vectors15 Erdos23Certificate89H8Core.ranks15)).symm

private theorem taggedGroup16 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg16 A ts = Erdos23Certificate89H8Core.g16 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0xd (by decide +kernel)
  have auto := checkedAutos 6 0xd Erdos23Certificate89H8Core.aut89_16 Erdos23Certificate89H8Core.autOK16
  unfold Erdos23Certificate89H8Core.tg16 Erdos23Certificate89H8Core.g16
  exact core_taggedPairScore_eq A ts ok 0xd Erdos23Certificate89H8Core.aut89_16 auto separate _

private theorem taggedGroup17 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg17 A ts = Erdos23Certificate89H8Core.g17 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x56 (by decide +kernel)
  have auto := checkedAutos 6 0x56 Erdos23Certificate89H8Core.aut89_17 Erdos23Certificate89H8Core.autOK17
  unfold Erdos23Certificate89H8Core.tg17 Erdos23Certificate89H8Core.g17
  exact core_taggedPairScore_eq A ts ok 0x56 Erdos23Certificate89H8Core.aut89_17 auto separate _

private theorem taggedGroup18 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg18 A ts = Erdos23Certificate89H8Core.g18 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x455 (by decide +kernel)
  have auto := checkedAutos 6 0x455 Erdos23Certificate89H8Core.aut89_18 Erdos23Certificate89H8Core.autOK18
  unfold Erdos23Certificate89H8Core.tg18 Erdos23Certificate89H8Core.g18
  exact core_taggedPairScore_eq A ts ok 0x455 Erdos23Certificate89H8Core.aut89_18 auto separate _

private theorem taggedGroup19 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg19 A ts = Erdos23Certificate89H8Core.g19 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0xec (by decide +kernel)
  have auto := checkedAutos 6 0xec Erdos23Certificate89H8Core.aut89_19 Erdos23Certificate89H8Core.autOK19
  unfold Erdos23Certificate89H8Core.tg19 Erdos23Certificate89H8Core.g19
  exact core_taggedPairScore_eq A ts ok 0xec Erdos23Certificate89H8Core.aut89_19 auto separate _

private theorem taggedGroup20 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg20 A ts = Erdos23Certificate89H8Core.g20 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x4ad (by decide +kernel)
  have auto := checkedAutos 6 0x4ad Erdos23Certificate89H8Core.aut89_20 Erdos23Certificate89H8Core.autOK20
  unfold Erdos23Certificate89H8Core.tg20 Erdos23Certificate89H8Core.g20
  exact core_taggedPairScore_eq A ts ok 0x4ad Erdos23Certificate89H8Core.aut89_20 auto separate _

private theorem taggedGroup21 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 4 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models4 ts = true) :
    Erdos23Certificate89H8Core.tg21 A ts = Erdos23Certificate89H8Core.g21 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models4 Erdos23Certificate89H8Core.modelOK4 ts valid
    0xd (by decide +kernel)
  have auto := checkedAutos 4 0xd Erdos23Certificate89H8Core.aut89_21 Erdos23Certificate89H8Core.autOK21
  unfold Erdos23Certificate89H8Core.tg21 Erdos23Certificate89H8Core.g21
  trans fastOrbitBlock 25 A (matrix 4 0xd) (listAveragedTwo (matrix 4 0xd) (Erd23Core.denseCoefficient 512 57 Erdos23Certificate89H8Core.vectors21 Erdos23Certificate89H8Core.ranks21))
  · apply orbitGramRoots_tagged_eq (k := 4) 25 A 0xd symmetry ts ok separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0xd) Erdos23Certificate89H8Core.aut89_21 auto, listAveragedTwo_eq]
  · exact (core_orbitGram 25 A (matrix 4 0xd) Erdos23Certificate89H8Core.autos21 auto (Erd23Core.denseCoefficient 512 57 Erdos23Certificate89H8Core.vectors21 Erdos23Certificate89H8Core.ranks21)).symm

private theorem taggedGroup22 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg22 A ts = Erdos23Certificate89H8Core.g22 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0xce2 (by decide +kernel)
  have auto := checkedAutos 6 0xce2 Erdos23Certificate89H8Core.aut89_22 Erdos23Certificate89H8Core.autOK22
  unfold Erdos23Certificate89H8Core.tg22 Erdos23Certificate89H8Core.g22
  exact core_taggedPairScore_eq A ts ok 0xce2 Erdos23Certificate89H8Core.aut89_22 auto separate _

private theorem taggedGroup23 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg23 A ts = Erdos23Certificate89H8Core.g23 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x1 (by decide +kernel)
  have auto := checkedAutos 6 0x1 Erdos23Certificate89H8Core.aut89_23 Erdos23Certificate89H8Core.autOK23
  unfold Erdos23Certificate89H8Core.tg23 Erdos23Certificate89H8Core.g23
  exact core_taggedPairScore_eq A ts ok 0x1 Erdos23Certificate89H8Core.aut89_23 auto separate _

private theorem taggedGroup24 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg24 A ts = Erdos23Certificate89H8Core.g24 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0xb (by decide +kernel)
  have auto := checkedAutos 6 0xb Erdos23Certificate89H8Core.aut89_24 Erdos23Certificate89H8Core.autOK24
  unfold Erdos23Certificate89H8Core.tg24 Erdos23Certificate89H8Core.g24
  exact core_taggedPairScore_eq A ts ok 0xb Erdos23Certificate89H8Core.aut89_24 auto separate _

private theorem taggedGroup25 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg25 A ts = Erdos23Certificate89H8Core.g25 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x454 (by decide +kernel)
  have auto := checkedAutos 6 0x454 Erdos23Certificate89H8Core.aut89_25 Erdos23Certificate89H8Core.autOK25
  unfold Erdos23Certificate89H8Core.tg25 Erdos23Certificate89H8Core.g25
  exact core_taggedPairScore_eq A ts ok 0x454 Erdos23Certificate89H8Core.aut89_25 auto separate _

private theorem taggedGroup26 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg26 A ts = Erdos23Certificate89H8Core.g26 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x4de (by decide +kernel)
  have auto := checkedAutos 6 0x4de Erdos23Certificate89H8Core.aut89_26 Erdos23Certificate89H8Core.autOK26
  unfold Erdos23Certificate89H8Core.tg26 Erdos23Certificate89H8Core.g26
  exact core_taggedPairScore_eq A ts ok 0x4de Erdos23Certificate89H8Core.aut89_26 auto separate _

private theorem taggedGroup27 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg27 A ts = Erdos23Certificate89H8Core.g27 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x4ac (by decide +kernel)
  have auto := checkedAutos 6 0x4ac Erdos23Certificate89H8Core.aut89_27 Erdos23Certificate89H8Core.autOK27
  unfold Erdos23Certificate89H8Core.tg27 Erdos23Certificate89H8Core.g27
  exact core_taggedPairScore_eq A ts ok 0x4ac Erdos23Certificate89H8Core.aut89_27 auto separate _

private theorem taggedGroup28 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg28 A ts = Erdos23Certificate89H8Core.g28 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0xce6 (by decide +kernel)
  have auto := checkedAutos 6 0xce6 Erdos23Certificate89H8Core.aut89_28 Erdos23Certificate89H8Core.autOK28
  unfold Erdos23Certificate89H8Core.tg28 Erdos23Certificate89H8Core.g28
  exact core_taggedPairScore_eq A ts ok 0xce6 Erdos23Certificate89H8Core.aut89_28 auto separate _

private theorem taggedGroup29 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 3 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models3 ts = true) :
    Erdos23Certificate89H8Core.tg29 A ts = Erdos23Certificate89H8Core.g29 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models3 Erdos23Certificate89H8Core.modelOK3 ts valid
    0x3 (by decide +kernel)
  have auto := checkedAutos 3 0x3 Erdos23Certificate89H8Core.aut89_29 Erdos23Certificate89H8Core.autOK29
  unfold Erdos23Certificate89H8Core.tg29 Erdos23Certificate89H8Core.g29
  trans fastOrbitBlock 25 A (matrix 3 0x3) (listAveragedTwo (matrix 3 0x3) (Erd23Core.denseCoefficient 128 12 Erdos23Certificate89H8Core.vectors29 Erdos23Certificate89H8Core.ranks29))
  · apply orbitGramRoots_tagged_eq (k := 3) 25 A 0x3 symmetry ts ok separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 3 0x3) Erdos23Certificate89H8Core.aut89_29 auto, listAveragedTwo_eq]
  · exact (core_orbitGram 25 A (matrix 3 0x3) Erdos23Certificate89H8Core.autos29 auto (Erd23Core.denseCoefficient 128 12 Erdos23Certificate89H8Core.vectors29 Erdos23Certificate89H8Core.ranks29)).symm

private theorem taggedGroup30 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 4 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models4 ts = true) :
    Erdos23Certificate89H8Core.tg30 A ts = Erdos23Certificate89H8Core.g30 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models4 Erdos23Certificate89H8Core.modelOK4 ts valid
    0x1 (by decide +kernel)
  have auto := checkedAutos 4 0x1 Erdos23Certificate89H8Core.aut89_30 Erdos23Certificate89H8Core.autOK30
  unfold Erdos23Certificate89H8Core.tg30 Erdos23Certificate89H8Core.g30
  trans fastOrbitBlock 25 A (matrix 4 0x1) (listAveragedTwo (matrix 4 0x1) (Erd23Core.denseCoefficient 512 110 Erdos23Certificate89H8Core.vectors30 Erdos23Certificate89H8Core.ranks30))
  · apply orbitGramRoots_tagged_eq (k := 4) 25 A 0x1 symmetry ts ok separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0x1) Erdos23Certificate89H8Core.aut89_30 auto, listAveragedTwo_eq]
  · exact (core_orbitGram 25 A (matrix 4 0x1) Erdos23Certificate89H8Core.autos30 auto (Erd23Core.denseCoefficient 512 110 Erdos23Certificate89H8Core.vectors30 Erdos23Certificate89H8Core.ranks30)).symm

private theorem taggedGroup31 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 4 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models4 ts = true) :
    Erdos23Certificate89H8Core.tg31 A ts = Erdos23Certificate89H8Core.g31 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models4 Erdos23Certificate89H8Core.modelOK4 ts valid
    0xb (by decide +kernel)
  have auto := checkedAutos 4 0xb Erdos23Certificate89H8Core.aut89_31 Erdos23Certificate89H8Core.autOK31
  unfold Erdos23Certificate89H8Core.tg31 Erdos23Certificate89H8Core.g31
  trans fastOrbitBlock 25 A (matrix 4 0xb) (listAveragedTwo (matrix 4 0xb) (Erd23Core.denseCoefficient 512 67 Erdos23Certificate89H8Core.vectors31 Erdos23Certificate89H8Core.ranks31))
  · apply orbitGramRoots_tagged_eq (k := 4) 25 A 0xb symmetry ts ok separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0xb) Erdos23Certificate89H8Core.aut89_31 auto, listAveragedTwo_eq]
  · exact (core_orbitGram 25 A (matrix 4 0xb) Erdos23Certificate89H8Core.autos31 auto (Erd23Core.denseCoefficient 512 67 Erdos23Certificate89H8Core.vectors31 Erdos23Certificate89H8Core.ranks31)).symm

private theorem taggedGroup32 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg32 A ts = Erdos23Certificate89H8Core.g32 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x4c (by decide +kernel)
  have auto := checkedAutos 6 0x4c Erdos23Certificate89H8Core.aut89_32 Erdos23Certificate89H8Core.autOK32
  unfold Erdos23Certificate89H8Core.tg32 Erdos23Certificate89H8Core.g32
  exact core_taggedPairScore_eq A ts ok 0x4c Erdos23Certificate89H8Core.aut89_32 auto separate _

private theorem taggedGroup33 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg33 A ts = Erdos23Certificate89H8Core.g33 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x44c (by decide +kernel)
  have auto := checkedAutos 6 0x44c Erdos23Certificate89H8Core.aut89_33 Erdos23Certificate89H8Core.autOK33
  unfold Erdos23Certificate89H8Core.tg33 Erdos23Certificate89H8Core.g33
  exact core_taggedPairScore_eq A ts ok 0x44c Erdos23Certificate89H8Core.aut89_33 auto separate _

private theorem taggedGroup34 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg34 A ts = Erdos23Certificate89H8Core.g34 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x1e (by decide +kernel)
  have auto := checkedAutos 6 0x1e Erdos23Certificate89H8Core.aut89_34 Erdos23Certificate89H8Core.autOK34
  unfold Erdos23Certificate89H8Core.tg34 Erdos23Certificate89H8Core.g34
  exact core_taggedPairScore_eq A ts ok 0x1e Erdos23Certificate89H8Core.aut89_34 auto separate _

private theorem taggedGroup35 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg35 A ts = Erdos23Certificate89H8Core.g35 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x4a1 (by decide +kernel)
  have auto := checkedAutos 6 0x4a1 Erdos23Certificate89H8Core.aut89_35 Erdos23Certificate89H8Core.autOK35
  unfold Erdos23Certificate89H8Core.tg35 Erdos23Certificate89H8Core.g35
  exact core_taggedPairScore_eq A ts ok 0x4a1 Erdos23Certificate89H8Core.aut89_35 auto separate _

private theorem taggedGroup36 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg36 A ts = Erdos23Certificate89H8Core.g36 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x49e (by decide +kernel)
  have auto := checkedAutos 6 0x49e Erdos23Certificate89H8Core.aut89_36 Erdos23Certificate89H8Core.autOK36
  unfold Erdos23Certificate89H8Core.tg36 Erdos23Certificate89H8Core.g36
  exact core_taggedPairScore_eq A ts ok 0x49e Erdos23Certificate89H8Core.aut89_36 auto separate _

private theorem taggedGroup37 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 3 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models3 ts = true) :
    Erdos23Certificate89H8Core.tg37 A ts = Erdos23Certificate89H8Core.g37 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models3 Erdos23Certificate89H8Core.modelOK3 ts valid
    0x1 (by decide +kernel)
  have auto := checkedAutos 3 0x1 Erdos23Certificate89H8Core.aut89_37 Erdos23Certificate89H8Core.autOK37
  unfold Erdos23Certificate89H8Core.tg37 Erdos23Certificate89H8Core.g37
  trans fastOrbitBlock 25 A (matrix 3 0x1) (listAveragedTwo (matrix 3 0x1) (Erd23Core.denseCoefficient 128 32 Erdos23Certificate89H8Core.vectors37 Erdos23Certificate89H8Core.ranks37))
  · apply orbitGramRoots_tagged_eq (k := 3) 25 A 0x1 symmetry ts ok separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 3 0x1) Erdos23Certificate89H8Core.aut89_37 auto, listAveragedTwo_eq]
  · exact (core_orbitGram 25 A (matrix 3 0x1) Erdos23Certificate89H8Core.autos37 auto (Erd23Core.denseCoefficient 128 32 Erdos23Certificate89H8Core.vectors37 Erdos23Certificate89H8Core.ranks37)).symm

private theorem taggedGroup38 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg38 A ts = Erdos23Certificate89H8Core.g38 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x1df8 (by decide +kernel)
  have auto := checkedAutos 6 0x1df8 Erdos23Certificate89H8Core.aut89_38 Erdos23Certificate89H8Core.autOK38
  unfold Erdos23Certificate89H8Core.tg38 Erdos23Certificate89H8Core.g38
  exact core_taggedPairScore_eq A ts ok 0x1df8 Erdos23Certificate89H8Core.aut89_38 auto separate _

private theorem taggedGroup39 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg39 A ts = Erdos23Certificate89H8Core.g39 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x4ec (by decide +kernel)
  have auto := checkedAutos 6 0x4ec Erdos23Certificate89H8Core.aut89_39 Erdos23Certificate89H8Core.autOK39
  unfold Erdos23Certificate89H8Core.tg39 Erdos23Certificate89H8Core.g39
  exact core_taggedPairScore_eq A ts ok 0x4ec Erdos23Certificate89H8Core.aut89_39 auto separate _

private theorem taggedGroup40 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg40 A ts = Erdos23Certificate89H8Core.g40 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x4b (by decide +kernel)
  have auto := checkedAutos 6 0x4b Erdos23Certificate89H8Core.aut89_40 Erdos23Certificate89H8Core.autOK40
  unfold Erdos23Certificate89H8Core.tg40 Erdos23Certificate89H8Core.g40
  exact core_taggedPairScore_eq A ts ok 0x4b Erdos23Certificate89H8Core.aut89_40 auto separate _

private theorem taggedGroup41 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg41 A ts = Erdos23Certificate89H8Core.g41 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x456 (by decide +kernel)
  have auto := checkedAutos 6 0x456 Erdos23Certificate89H8Core.aut89_41 Erdos23Certificate89H8Core.autOK41
  unfold Erdos23Certificate89H8Core.tg41 Erdos23Certificate89H8Core.g41
  exact core_taggedPairScore_eq A ts ok 0x456 Erdos23Certificate89H8Core.aut89_41 auto separate _

private theorem taggedGroup42 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg42 A ts = Erdos23Certificate89H8Core.g42 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x4a3 (by decide +kernel)
  have auto := checkedAutos 6 0x4a3 Erdos23Certificate89H8Core.aut89_42 Erdos23Certificate89H8Core.autOK42
  unfold Erdos23Certificate89H8Core.tg42 Erdos23Certificate89H8Core.g42
  exact core_taggedPairScore_eq A ts ok 0x4a3 Erdos23Certificate89H8Core.aut89_42 auto separate _

private theorem taggedGroup43 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 4 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models4 ts = true) :
    Erdos23Certificate89H8Core.tg43 A ts = Erdos23Certificate89H8Core.g43 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models4 Erdos23Certificate89H8Core.modelOK4 ts valid
    0x3 (by decide +kernel)
  have auto := checkedAutos 4 0x3 Erdos23Certificate89H8Core.aut89_43 Erdos23Certificate89H8Core.autOK43
  unfold Erdos23Certificate89H8Core.tg43 Erdos23Certificate89H8Core.g43
  trans fastOrbitBlock 25 A (matrix 4 0x3) (listAveragedTwo (matrix 4 0x3) (Erd23Core.denseCoefficient 512 81 Erdos23Certificate89H8Core.vectors43 Erdos23Certificate89H8Core.ranks43))
  · apply orbitGramRoots_tagged_eq (k := 4) 25 A 0x3 symmetry ts ok separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0x3) Erdos23Certificate89H8Core.aut89_43 auto, listAveragedTwo_eq]
  · exact (core_orbitGram 25 A (matrix 4 0x3) Erdos23Certificate89H8Core.autos43 auto (Erd23Core.denseCoefficient 512 81 Erdos23Certificate89H8Core.vectors43 Erdos23Certificate89H8Core.ranks43)).symm

private theorem taggedGroup44 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg44 A ts = Erdos23Certificate89H8Core.g44 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x5e (by decide +kernel)
  have auto := checkedAutos 6 0x5e Erdos23Certificate89H8Core.aut89_44 Erdos23Certificate89H8Core.autOK44
  unfold Erdos23Certificate89H8Core.tg44 Erdos23Certificate89H8Core.g44
  exact core_taggedPairScore_eq A ts ok 0x5e Erdos23Certificate89H8Core.aut89_44 auto separate _

private theorem taggedGroup45 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg45 A ts = Erdos23Certificate89H8Core.g45 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x4d (by decide +kernel)
  have auto := checkedAutos 6 0x4d Erdos23Certificate89H8Core.aut89_45 Erdos23Certificate89H8Core.autOK45
  unfold Erdos23Certificate89H8Core.tg45 Erdos23Certificate89H8Core.g45
  exact core_taggedPairScore_eq A ts ok 0x4d Erdos23Certificate89H8Core.aut89_45 auto separate _

private theorem taggedGroup46 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg46 A ts = Erdos23Certificate89H8Core.g46 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x44d (by decide +kernel)
  have auto := checkedAutos 6 0x44d Erdos23Certificate89H8Core.aut89_46 Erdos23Certificate89H8Core.autOK46
  unfold Erdos23Certificate89H8Core.tg46 Erdos23Certificate89H8Core.g46
  exact core_taggedPairScore_eq A ts ok 0x44d Erdos23Certificate89H8Core.aut89_46 auto separate _

private theorem taggedGroup47 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg47 A ts = Erdos23Certificate89H8Core.g47 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0xcde (by decide +kernel)
  have auto := checkedAutos 6 0xcde Erdos23Certificate89H8Core.aut89_47 Erdos23Certificate89H8Core.autOK47
  unfold Erdos23Certificate89H8Core.tg47 Erdos23Certificate89H8Core.g47
  exact core_taggedPairScore_eq A ts ok 0xcde Erdos23Certificate89H8Core.aut89_47 auto separate _

private theorem taggedGroup48 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 3 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models3 ts = true) :
    Erdos23Certificate89H8Core.tg48 A ts = Erdos23Certificate89H8Core.g48 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models3 Erdos23Certificate89H8Core.modelOK3 ts valid
    0x0 (by decide +kernel)
  have auto := checkedAutos 3 0x0 Erdos23Certificate89H8Core.aut89_48 Erdos23Certificate89H8Core.autOK48
  unfold Erdos23Certificate89H8Core.tg48 Erdos23Certificate89H8Core.g48
  trans fastOrbitBlock 25 A (matrix 3 0x0) (listAveragedTwo (matrix 3 0x0) (Erd23Core.denseCoefficient 128 50 Erdos23Certificate89H8Core.vectors48 Erdos23Certificate89H8Core.ranks48))
  · apply orbitGramRoots_tagged_eq (k := 3) 25 A 0x0 symmetry ts ok separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 3 0x0) Erdos23Certificate89H8Core.aut89_48 auto, listAveragedTwo_eq]
  · exact (core_orbitGram 25 A (matrix 3 0x0) Erdos23Certificate89H8Core.autos48 auto (Erd23Core.denseCoefficient 128 50 Erdos23Certificate89H8Core.vectors48 Erdos23Certificate89H8Core.ranks48)).symm

private theorem taggedGroup49 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 2 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models2 ts = true) :
    Erdos23Certificate89H8Core.tg49 A ts = Erdos23Certificate89H8Core.g49 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models2 Erdos23Certificate89H8Core.modelOK2 ts valid
    0x0 (by decide +kernel)
  have auto := checkedAutos 2 0x0 Erdos23Certificate89H8Core.aut89_49 Erdos23Certificate89H8Core.autOK49
  unfold Erdos23Certificate89H8Core.tg49 Erdos23Certificate89H8Core.g49
  trans fastOrbitBlock 25 A (matrix 2 0x0) (listAveragedTwo (matrix 2 0x0) (Erd23Core.denseCoefficient 32 8 Erdos23Certificate89H8Core.vectors49 Erdos23Certificate89H8Core.ranks49))
  · apply orbitGramRoots_tagged_eq (k := 2) 25 A 0x0 symmetry ts ok separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 2 0x0) Erdos23Certificate89H8Core.aut89_49 auto, listAveragedTwo_eq]
  · exact (core_orbitGram 25 A (matrix 2 0x0) Erdos23Certificate89H8Core.autos49 auto (Erd23Core.denseCoefficient 32 8 Erdos23Certificate89H8Core.vectors49 Erdos23Certificate89H8Core.ranks49)).symm

private theorem taggedGroup50 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg50 A ts = Erdos23Certificate89H8Core.g50 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x45e (by decide +kernel)
  have auto := checkedAutos 6 0x45e Erdos23Certificate89H8Core.aut89_50 Erdos23Certificate89H8Core.autOK50
  unfold Erdos23Certificate89H8Core.tg50 Erdos23Certificate89H8Core.g50
  exact core_taggedPairScore_eq A ts ok 0x45e Erdos23Certificate89H8Core.aut89_50 auto separate _

private theorem taggedGroup51 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 2 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models2 ts = true) :
    Erdos23Certificate89H8Core.tg51 A ts = Erdos23Certificate89H8Core.g51 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models2 Erdos23Certificate89H8Core.modelOK2 ts valid
    0x1 (by decide +kernel)
  have auto := checkedAutos 2 0x1 Erdos23Certificate89H8Core.aut89_51 Erdos23Certificate89H8Core.autOK51
  unfold Erdos23Certificate89H8Core.tg51 Erdos23Certificate89H8Core.g51
  trans fastOrbitBlock 25 A (matrix 2 0x1) (listAveragedTwo (matrix 2 0x1) (Erd23Core.denseCoefficient 32 6 Erdos23Certificate89H8Core.vectors51 Erdos23Certificate89H8Core.ranks51))
  · apply orbitGramRoots_tagged_eq (k := 2) 25 A 0x1 symmetry ts ok separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 2 0x1) Erdos23Certificate89H8Core.aut89_51 auto, listAveragedTwo_eq]
  · exact (core_orbitGram 25 A (matrix 2 0x1) Erdos23Certificate89H8Core.autos51 auto (Erd23Core.denseCoefficient 32 6 Erdos23Certificate89H8Core.vectors51 Erdos23Certificate89H8Core.ranks51)).symm

private theorem taggedGroup56 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.tg56 A ts = Erdos23Certificate89H8Core.g56 A := by
  have separate := tag_model_separated Erdos23Certificate89H8Core.models6 Erdos23Certificate89H8Core.modelOK6 ts valid
    0x44b (by decide +kernel)
  have auto := checkedAutos 6 0x44b Erdos23Certificate89H8Core.aut89_56 Erdos23Certificate89H8Core.autOK56
  unfold Erdos23Certificate89H8Core.tg56 Erdos23Certificate89H8Core.g56
  exact core_taggedPairScore_eq A ts ok 0x44b Erdos23Certificate89H8Core.aut89_56 auto separate _

theorem taggedBlock_eq1 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 4 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models4 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock1 A ts = Erdos23Certificate89H8Core.b1 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock1 Erdos23Certificate89H8Core.b1
  rw [taggedGroup1 A symmetry ts ok valid]

theorem taggedBlock_eq2 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock2 A ts = Erdos23Certificate89H8Core.b2 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock2 Erdos23Certificate89H8Core.b2
  rw [taggedGroup2 A ts ok valid, taggedGroup3 A ts ok valid]

theorem taggedBlock_eq3 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 4 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models4 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock3 A ts = Erdos23Certificate89H8Core.b3 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock3 Erdos23Certificate89H8Core.b3
  rw [taggedGroup4 A symmetry ts ok valid]

theorem taggedBlock_eq4 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock4 A ts = Erdos23Certificate89H8Core.b4 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock4 Erdos23Certificate89H8Core.b4
  rw [taggedGroup5 A ts ok valid, taggedGroup6 A ts ok valid]

theorem taggedBlock_eq6 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock6 A ts = Erdos23Certificate89H8Core.b6 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock6 Erdos23Certificate89H8Core.b6
  rw [taggedGroup9 A ts ok valid, taggedGroup10 A ts ok valid, taggedGroup11 A ts ok valid, taggedGroup12 A ts ok valid, taggedGroup13 A ts ok valid]

theorem taggedBlock_eq7 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock7 A ts = Erdos23Certificate89H8Core.b7 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock7 Erdos23Certificate89H8Core.b7
  rw [taggedGroup14 A ts ok valid]

theorem taggedBlock_eq8 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 4 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models4 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock8 A ts = Erdos23Certificate89H8Core.b8 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock8 Erdos23Certificate89H8Core.b8
  rw [taggedGroup15 A symmetry ts ok valid]

theorem taggedBlock_eq9 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock9 A ts = Erdos23Certificate89H8Core.b9 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock9 Erdos23Certificate89H8Core.b9
  rw [taggedGroup16 A ts ok valid, taggedGroup17 A ts ok valid, taggedGroup18 A ts ok valid, taggedGroup19 A ts ok valid, taggedGroup20 A ts ok valid]

theorem taggedBlock_eq10 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 4 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models4 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock10 A ts = Erdos23Certificate89H8Core.b10 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock10 Erdos23Certificate89H8Core.b10
  rw [taggedGroup21 A symmetry ts ok valid]

theorem taggedBlock_eq11 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock11 A ts = Erdos23Certificate89H8Core.b11 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock11 Erdos23Certificate89H8Core.b11
  rw [taggedGroup22 A ts ok valid, taggedGroup23 A ts ok valid, taggedGroup24 A ts ok valid, taggedGroup25 A ts ok valid, taggedGroup26 A ts ok valid]

theorem taggedBlock_eq12 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock12 A ts = Erdos23Certificate89H8Core.b12 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock12 Erdos23Certificate89H8Core.b12
  rw [taggedGroup27 A ts ok valid, taggedGroup28 A ts ok valid]

theorem taggedBlock_eq13 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 3 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models3 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock13 A ts = Erdos23Certificate89H8Core.b13 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock13 Erdos23Certificate89H8Core.b13
  rw [taggedGroup29 A symmetry ts ok valid]

theorem taggedBlock_eq14 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 4 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models4 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock14 A ts = Erdos23Certificate89H8Core.b14 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock14 Erdos23Certificate89H8Core.b14
  rw [taggedGroup30 A symmetry ts ok valid]

theorem taggedBlock_eq15 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 4 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models4 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock15 A ts = Erdos23Certificate89H8Core.b15 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock15 Erdos23Certificate89H8Core.b15
  rw [taggedGroup31 A symmetry ts ok valid]

theorem taggedBlock_eq16 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock16 A ts = Erdos23Certificate89H8Core.b16 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock16 Erdos23Certificate89H8Core.b16
  rw [taggedGroup32 A ts ok valid, taggedGroup33 A ts ok valid, taggedGroup34 A ts ok valid, taggedGroup35 A ts ok valid, taggedGroup36 A ts ok valid]

theorem taggedBlock_eq17 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 3 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models3 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock17 A ts = Erdos23Certificate89H8Core.b17 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock17 Erdos23Certificate89H8Core.b17
  rw [taggedGroup37 A symmetry ts ok valid]

theorem taggedBlock_eq18 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock18 A ts = Erdos23Certificate89H8Core.b18 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock18 Erdos23Certificate89H8Core.b18
  rw [taggedGroup38 A ts ok valid, taggedGroup39 A ts ok valid, taggedGroup40 A ts ok valid, taggedGroup41 A ts ok valid, taggedGroup42 A ts ok valid]

theorem taggedBlock_eq19 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 4 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models4 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock19 A ts = Erdos23Certificate89H8Core.b19 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock19 Erdos23Certificate89H8Core.b19
  rw [taggedGroup43 A symmetry ts ok valid]

theorem taggedBlock_eq20 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock20 A ts = Erdos23Certificate89H8Core.b20 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock20 Erdos23Certificate89H8Core.b20
  rw [taggedGroup44 A ts ok valid, taggedGroup45 A ts ok valid, taggedGroup46 A ts ok valid, taggedGroup47 A ts ok valid]

theorem taggedBlock_eq21 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 3 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models3 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock21 A ts = Erdos23Certificate89H8Core.b21 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock21 Erdos23Certificate89H8Core.b21
  rw [taggedGroup48 A symmetry ts ok valid]

theorem taggedBlock_eq22 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 2 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models2 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock22 A ts = Erdos23Certificate89H8Core.b22 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock22 Erdos23Certificate89H8Core.b22
  rw [taggedGroup49 A symmetry ts ok valid]

theorem taggedBlock_eq23 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock23 A ts = Erdos23Certificate89H8Core.b23 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock23 Erdos23Certificate89H8Core.b23
  rw [taggedGroup50 A ts ok valid]

theorem taggedBlock_eq24 (A : AdjMatrix 8) (symmetry : Symmetric A) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 2 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models2 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock24 A ts = Erdos23Certificate89H8Core.b24 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock24 Erdos23Certificate89H8Core.b24
  rw [taggedGroup51 A symmetry ts ok valid]

theorem taggedBlock_eq26 (A : AdjMatrix 8) (ts : List (Erd23Core.RootTag 8))
    (ok : Erd23Core.checkFootprintTags A 6 ts = true)
    (valid : Erd23Core.checkTagLabels Erdos23Certificate89H8Core.models6 ts = true) :
    Erdos23Certificate89H8Core.taggedBlock26 A ts = Erdos23Certificate89H8Core.b26 A := by
  unfold Erdos23Certificate89H8Core.taggedBlock26 Erdos23Certificate89H8Core.b26
  rw [taggedGroup56 A ts ok valid]

end Erdos23Certificate89H8

