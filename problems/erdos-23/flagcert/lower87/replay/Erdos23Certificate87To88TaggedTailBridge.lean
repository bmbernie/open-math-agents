import Erdos23Certificate87To88TailBridge
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate87To88CoreTaggedTailData
import FlagReplayCoreTagModels

namespace Erdos23Certificate87To88
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem taggedAutos_eq (k w : ℕ) (xs : List (List (Fin k)))
    (checked : xs = Erd23Core.prunedRoots (Erd23Core.matrix k w) (Erd23Core.matrix k w)) :
    xs = compactRootLists (matrix k w) k (matrix k w) := by
  rw [checked, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private theorem gt_eq8 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt8 B tags = Erdos23Certificate87To88Core.g8 B := by
  unfold Erdos23Certificate87To88Core.gt8 Erdos23Certificate87To88Core.g8
  apply core_taggedPairScore_eq B tags verified 0x1 Erdos23Certificate87To88Core.aut8
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK8)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x1 (by decide +kernel)

private theorem gt_eq9 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt9 B tags = Erdos23Certificate87To88Core.g9 B := by
  unfold Erdos23Certificate87To88Core.gt9 Erdos23Certificate87To88Core.g9
  apply core_taggedPairScore_eq B tags verified 0x3 Erdos23Certificate87To88Core.aut9
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK9)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x3 (by decide +kernel)

private theorem gt_eq10 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt10 B tags = Erdos23Certificate87To88Core.g10 B := by
  unfold Erdos23Certificate87To88Core.gt10 Erdos23Certificate87To88Core.g10
  apply core_taggedPairScore_eq B tags verified 0xb Erdos23Certificate87To88Core.aut10
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK10)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0xb (by decide +kernel)

private theorem gt_eq11 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt11 B tags = Erdos23Certificate87To88Core.g11 B := by
  unfold Erdos23Certificate87To88Core.gt11 Erdos23Certificate87To88Core.g11
  apply core_taggedPairScore_eq B tags verified 0xc Erdos23Certificate87To88Core.aut11
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK11)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0xc (by decide +kernel)

private theorem gt_eq12 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt12 B tags = Erdos23Certificate87To88Core.g12 B := by
  unfold Erdos23Certificate87To88Core.gt12 Erdos23Certificate87To88Core.g12
  apply core_taggedPairScore_eq B tags verified 0xd Erdos23Certificate87To88Core.aut12
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK12)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0xd (by decide +kernel)

private theorem gt_eq13 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt13 B tags = Erdos23Certificate87To88Core.g13 B := by
  unfold Erdos23Certificate87To88Core.gt13 Erdos23Certificate87To88Core.g13
  apply core_taggedPairScore_eq B tags verified 0x1e Erdos23Certificate87To88Core.aut13
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK13)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x1e (by decide +kernel)

private theorem gt_eq14 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt14 B tags = Erdos23Certificate87To88Core.g14 B := by
  unfold Erdos23Certificate87To88Core.gt14 Erdos23Certificate87To88Core.g14
  apply core_taggedPairScore_eq B tags verified 0x4b Erdos23Certificate87To88Core.aut14
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK14)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x4b (by decide +kernel)

private theorem gt_eq15 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt15 B tags = Erdos23Certificate87To88Core.g15 B := by
  unfold Erdos23Certificate87To88Core.gt15 Erdos23Certificate87To88Core.g15
  apply core_taggedPairScore_eq B tags verified 0x4c Erdos23Certificate87To88Core.aut15
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK15)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x4c (by decide +kernel)

private theorem gt_eq16 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt16 B tags = Erdos23Certificate87To88Core.g16 B := by
  unfold Erdos23Certificate87To88Core.gt16 Erdos23Certificate87To88Core.g16
  apply core_taggedPairScore_eq B tags verified 0x4d Erdos23Certificate87To88Core.aut16
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK16)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x4d (by decide +kernel)

private theorem gt_eq17 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt17 B tags = Erdos23Certificate87To88Core.g17 B := by
  unfold Erdos23Certificate87To88Core.gt17 Erdos23Certificate87To88Core.g17
  apply core_taggedPairScore_eq B tags verified 0x56 Erdos23Certificate87To88Core.aut17
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK17)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x56 (by decide +kernel)

private theorem gt_eq18 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt18 B tags = Erdos23Certificate87To88Core.g18 B := by
  unfold Erdos23Certificate87To88Core.gt18 Erdos23Certificate87To88Core.g18
  apply core_taggedPairScore_eq B tags verified 0x5e Erdos23Certificate87To88Core.aut18
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK18)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x5e (by decide +kernel)

private theorem gt_eq19 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt19 B tags = Erdos23Certificate87To88Core.g19 B := by
  unfold Erdos23Certificate87To88Core.gt19 Erdos23Certificate87To88Core.g19
  apply core_taggedPairScore_eq B tags verified 0xde Erdos23Certificate87To88Core.aut19
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK19)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0xde (by decide +kernel)

private theorem gt_eq20 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt20 B tags = Erdos23Certificate87To88Core.g20 B := by
  unfold Erdos23Certificate87To88Core.gt20 Erdos23Certificate87To88Core.g20
  apply core_taggedPairScore_eq B tags verified 0xec Erdos23Certificate87To88Core.aut20
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK20)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0xec (by decide +kernel)

private theorem gt_eq21 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt21 B tags = Erdos23Certificate87To88Core.g21 B := by
  unfold Erdos23Certificate87To88Core.gt21 Erdos23Certificate87To88Core.g21
  apply core_taggedPairScore_eq B tags verified 0x44b Erdos23Certificate87To88Core.aut21
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK21)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x44b (by decide +kernel)

private theorem gt_eq22 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt22 B tags = Erdos23Certificate87To88Core.g22 B := by
  unfold Erdos23Certificate87To88Core.gt22 Erdos23Certificate87To88Core.g22
  apply core_taggedPairScore_eq B tags verified 0x44c Erdos23Certificate87To88Core.aut22
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK22)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x44c (by decide +kernel)

private theorem gt_eq23 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt23 B tags = Erdos23Certificate87To88Core.g23 B := by
  unfold Erdos23Certificate87To88Core.gt23 Erdos23Certificate87To88Core.g23
  apply core_taggedPairScore_eq B tags verified 0x44d Erdos23Certificate87To88Core.aut23
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK23)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x44d (by decide +kernel)

private theorem gt_eq24 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt24 B tags = Erdos23Certificate87To88Core.g24 B := by
  unfold Erdos23Certificate87To88Core.gt24 Erdos23Certificate87To88Core.g24
  apply core_taggedPairScore_eq B tags verified 0x454 Erdos23Certificate87To88Core.aut24
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK24)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x454 (by decide +kernel)

private theorem gt_eq25 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt25 B tags = Erdos23Certificate87To88Core.g25 B := by
  unfold Erdos23Certificate87To88Core.gt25 Erdos23Certificate87To88Core.g25
  apply core_taggedPairScore_eq B tags verified 0x455 Erdos23Certificate87To88Core.aut25
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK25)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x455 (by decide +kernel)

private theorem gt_eq26 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt26 B tags = Erdos23Certificate87To88Core.g26 B := by
  unfold Erdos23Certificate87To88Core.gt26 Erdos23Certificate87To88Core.g26
  apply core_taggedPairScore_eq B tags verified 0x456 Erdos23Certificate87To88Core.aut26
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK26)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x456 (by decide +kernel)

private theorem gt_eq27 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt27 B tags = Erdos23Certificate87To88Core.g27 B := by
  unfold Erdos23Certificate87To88Core.gt27 Erdos23Certificate87To88Core.g27
  apply core_taggedPairScore_eq B tags verified 0x45e Erdos23Certificate87To88Core.aut27
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK27)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x45e (by decide +kernel)

private theorem gt_eq28 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt28 B tags = Erdos23Certificate87To88Core.g28 B := by
  unfold Erdos23Certificate87To88Core.gt28 Erdos23Certificate87To88Core.g28
  apply core_taggedPairScore_eq B tags verified 0x49e Erdos23Certificate87To88Core.aut28
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK28)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x49e (by decide +kernel)

private theorem gt_eq29 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt29 B tags = Erdos23Certificate87To88Core.g29 B := by
  unfold Erdos23Certificate87To88Core.gt29 Erdos23Certificate87To88Core.g29
  apply core_taggedPairScore_eq B tags verified 0x4a0 Erdos23Certificate87To88Core.aut29
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK29)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x4a0 (by decide +kernel)

private theorem gt_eq30 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt30 B tags = Erdos23Certificate87To88Core.g30 B := by
  unfold Erdos23Certificate87To88Core.gt30 Erdos23Certificate87To88Core.g30
  apply core_taggedPairScore_eq B tags verified 0x4a1 Erdos23Certificate87To88Core.aut30
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK30)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x4a1 (by decide +kernel)

private theorem gt_eq31 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt31 B tags = Erdos23Certificate87To88Core.g31 B := by
  unfold Erdos23Certificate87To88Core.gt31 Erdos23Certificate87To88Core.g31
  apply core_taggedPairScore_eq B tags verified 0x4a3 Erdos23Certificate87To88Core.aut31
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK31)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x4a3 (by decide +kernel)

private theorem gt_eq32 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt32 B tags = Erdos23Certificate87To88Core.g32 B := by
  unfold Erdos23Certificate87To88Core.gt32 Erdos23Certificate87To88Core.g32
  apply core_taggedPairScore_eq B tags verified 0x4ac Erdos23Certificate87To88Core.aut32
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK32)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x4ac (by decide +kernel)

private theorem gt_eq33 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt33 B tags = Erdos23Certificate87To88Core.g33 B := by
  unfold Erdos23Certificate87To88Core.gt33 Erdos23Certificate87To88Core.g33
  apply core_taggedPairScore_eq B tags verified 0x4ad Erdos23Certificate87To88Core.aut33
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK33)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x4ad (by decide +kernel)

private theorem gt_eq34 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt34 B tags = Erdos23Certificate87To88Core.g34 B := by
  unfold Erdos23Certificate87To88Core.gt34 Erdos23Certificate87To88Core.g34
  apply core_taggedPairScore_eq B tags verified 0x4de Erdos23Certificate87To88Core.aut34
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK34)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x4de (by decide +kernel)

private theorem gt_eq35 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt35 B tags = Erdos23Certificate87To88Core.g35 B := by
  unfold Erdos23Certificate87To88Core.gt35 Erdos23Certificate87To88Core.g35
  apply core_taggedPairScore_eq B tags verified 0x4ec Erdos23Certificate87To88Core.aut35
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK35)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x4ec (by decide +kernel)

private theorem gt_eq36 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt36 B tags = Erdos23Certificate87To88Core.g36 B := by
  unfold Erdos23Certificate87To88Core.gt36 Erdos23Certificate87To88Core.g36
  apply core_taggedPairScore_eq B tags verified 0xcde Erdos23Certificate87To88Core.aut36
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK36)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0xcde (by decide +kernel)

private theorem gt_eq37 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt37 B tags = Erdos23Certificate87To88Core.g37 B := by
  unfold Erdos23Certificate87To88Core.gt37 Erdos23Certificate87To88Core.g37
  apply core_taggedPairScore_eq B tags verified 0xce0 Erdos23Certificate87To88Core.aut37
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK37)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0xce0 (by decide +kernel)

private theorem gt_eq38 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt38 B tags = Erdos23Certificate87To88Core.g38 B := by
  unfold Erdos23Certificate87To88Core.gt38 Erdos23Certificate87To88Core.g38
  apply core_taggedPairScore_eq B tags verified 0xce2 Erdos23Certificate87To88Core.aut38
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK38)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0xce2 (by decide +kernel)

private theorem gt_eq39 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt39 B tags = Erdos23Certificate87To88Core.g39 B := by
  unfold Erdos23Certificate87To88Core.gt39 Erdos23Certificate87To88Core.g39
  apply core_taggedPairScore_eq B tags verified 0xce6 Erdos23Certificate87To88Core.aut39
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK39)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0xce6 (by decide +kernel)

private theorem gt_eq40 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt40 B tags = Erdos23Certificate87To88Core.g40 B := by
  unfold Erdos23Certificate87To88Core.gt40 Erdos23Certificate87To88Core.g40
  apply core_taggedPairScore_eq B tags verified 0xcec Erdos23Certificate87To88Core.aut40
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK40)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0xcec (by decide +kernel)

private theorem gt_eq41 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt41 B tags = Erdos23Certificate87To88Core.g41 B := by
  unfold Erdos23Certificate87To88Core.gt41 Erdos23Certificate87To88Core.g41
  apply core_taggedPairScore_eq B tags verified 0xd70 Erdos23Certificate87To88Core.aut41
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK41)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0xd70 (by decide +kernel)

private theorem gt_eq42 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt42 B tags = Erdos23Certificate87To88Core.g42 B := by
  unfold Erdos23Certificate87To88Core.gt42 Erdos23Certificate87To88Core.g42
  apply core_taggedPairScore_eq B tags verified 0xd78 Erdos23Certificate87To88Core.aut42
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK42)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0xd78 (by decide +kernel)

private theorem gt_eq43 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt43 B tags = Erdos23Certificate87To88Core.g43 B := by
  unfold Erdos23Certificate87To88Core.gt43 Erdos23Certificate87To88Core.g43
  apply core_taggedPairScore_eq B tags verified 0xdf8 Erdos23Certificate87To88Core.aut43
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK43)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0xdf8 (by decide +kernel)

private theorem gt_eq44 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.gt44 B tags = Erdos23Certificate87To88Core.g44 B := by
  unfold Erdos23Certificate87To88Core.gt44 Erdos23Certificate87To88Core.g44
  apply core_taggedPairScore_eq B tags verified 0x1df8 Erdos23Certificate87To88Core.aut44
    (taggedAutos_eq _ _ _ Erdos23Certificate87To88Core.autOK44)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6 tags recognized
    0x1df8 (by decide +kernel)

private theorem taggedTail_eq0 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.taggedTail0 B tags = Erdos23Certificate87To88Core.tail0 B := by
  unfold Erdos23Certificate87To88Core.taggedTail0 Erdos23Certificate87To88Core.tail0
  rw [gt_eq8 B tags verified recognized, gt_eq9 B tags verified recognized, gt_eq10 B tags verified recognized]

private theorem taggedTail_eq1 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.taggedTail1 B tags = Erdos23Certificate87To88Core.tail1 B := by
  unfold Erdos23Certificate87To88Core.taggedTail1 Erdos23Certificate87To88Core.tail1
  rw [gt_eq11 B tags verified recognized, gt_eq12 B tags verified recognized, gt_eq13 B tags verified recognized, gt_eq14 B tags verified recognized, gt_eq15 B tags verified recognized, gt_eq16 B tags verified recognized, gt_eq17 B tags verified recognized, gt_eq18 B tags verified recognized]

private theorem taggedTail_eq2 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.taggedTail2 B tags = Erdos23Certificate87To88Core.tail2 B := by
  unfold Erdos23Certificate87To88Core.taggedTail2 Erdos23Certificate87To88Core.tail2
  rw [gt_eq19 B tags verified recognized, gt_eq20 B tags verified recognized, gt_eq21 B tags verified recognized, gt_eq22 B tags verified recognized, gt_eq23 B tags verified recognized, gt_eq24 B tags verified recognized, gt_eq25 B tags verified recognized, gt_eq26 B tags verified recognized]

private theorem taggedTail_eq3 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.taggedTail3 B tags = Erdos23Certificate87To88Core.tail3 B := by
  unfold Erdos23Certificate87To88Core.taggedTail3 Erdos23Certificate87To88Core.tail3
  rw [gt_eq27 B tags verified recognized, gt_eq28 B tags verified recognized, gt_eq29 B tags verified recognized, gt_eq30 B tags verified recognized, gt_eq31 B tags verified recognized, gt_eq32 B tags verified recognized, gt_eq33 B tags verified recognized, gt_eq34 B tags verified recognized]

private theorem taggedTail_eq4 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.taggedTail4 B tags = Erdos23Certificate87To88Core.tail4 B := by
  unfold Erdos23Certificate87To88Core.taggedTail4 Erdos23Certificate87To88Core.tail4
  rw [gt_eq35 B tags verified recognized, gt_eq36 B tags verified recognized, gt_eq37 B tags verified recognized, gt_eq38 B tags verified recognized, gt_eq39 B tags verified recognized, gt_eq40 B tags verified recognized, gt_eq41 B tags verified recognized, gt_eq42 B tags verified recognized, gt_eq43 B tags verified recognized, gt_eq44 B tags verified recognized]

theorem taggedTail_eq (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 6 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate103R1H8Core.models6 tags = true) :
    Erdos23Certificate87To88Core.taggedTail B tags = Erdos23Certificate87To88Core.tail B := by
  unfold Erdos23Certificate87To88Core.taggedTail Erdos23Certificate87To88Core.tail
  rw [taggedTail_eq0 B tags verified recognized, taggedTail_eq1 B tags verified recognized, taggedTail_eq2 B tags verified recognized, taggedTail_eq3 B tags verified recognized, taggedTail_eq4 B tags verified recognized]

end Erdos23Certificate87To88
