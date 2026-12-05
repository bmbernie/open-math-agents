import Erdos23Certificate100H8SmallCorePilot408Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked408 : score (matrix 8 0x4cce5b3) = (-1345902298076516054344930410191272120320) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B408 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B408 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B408 x y = Erdos23Certificate100H8SmallCore.B408 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B408 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags408_3, Erdos23Certificate100H8SmallCore.tagsOK408_3, Erdos23Certificate100H8SmallCore.valid408_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B408 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags408_4, Erdos23Certificate100H8SmallCore.tagsOK408_4, Erdos23Certificate100H8SmallCore.valid408_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B408 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags408_5, Erdos23Certificate100H8SmallCore.tagsOK408_5, Erdos23Certificate100H8SmallCore.valid408_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B408 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags408_6, Erdos23Certificate100H8SmallCore.tagsOK408_6, Erdos23Certificate100H8SmallCore.valid408_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B408 = (-160246758170924403876769137714769305600) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B408 = matrix 8 0x4cce5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x4cce5b3
      FlagHosts8.deletionWitnesses[408] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B408 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B408 Erdos23Certificate100H8SmallCore.tags408_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B408 Erdos23Certificate100H8SmallCore.tags408_3, Erdos23Certificate100H8SmallCore.number408_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B408 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B408 Erdos23Certificate100H8SmallCore.tags408_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B408 Erdos23Certificate100H8SmallCore.tags408_3, Erdos23Certificate100H8SmallCore.number408_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B408 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B408 Erdos23Certificate100H8SmallCore.tags408_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B408 Erdos23Certificate100H8SmallCore.tags408_3, Erdos23Certificate100H8SmallCore.number408_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B408 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B408 symm Erdos23Certificate100H8SmallCore.tags408_4 Erdos23Certificate100H8SmallCore.tagsOK408_4, Erdos23Certificate100H8SmallCore.number408_4]
  rw [Erdos23Certificate100H8SmallCore.number408_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B408 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B408 Erdos23Certificate100H8SmallCore.tags408_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B408 Erdos23Certificate100H8SmallCore.tags408_4, Erdos23Certificate100H8SmallCore.number408_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B408 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B408 Erdos23Certificate100H8SmallCore.tags408_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B408 Erdos23Certificate100H8SmallCore.tags408_4, Erdos23Certificate100H8SmallCore.number408_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B408 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B408 Erdos23Certificate100H8SmallCore.tags408_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B408 Erdos23Certificate100H8SmallCore.tags408_4, Erdos23Certificate100H8SmallCore.number408_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B408 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B408 Erdos23Certificate100H8SmallCore.tags408_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B408 Erdos23Certificate100H8SmallCore.tags408_4, Erdos23Certificate100H8SmallCore.number408_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B408 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B408 Erdos23Certificate100H8SmallCore.tags408_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B408 Erdos23Certificate100H8SmallCore.tags408_4, Erdos23Certificate100H8SmallCore.number408_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B408 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B408 Erdos23Certificate100H8SmallCore.tags408_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B408 Erdos23Certificate100H8SmallCore.tags408_4, Erdos23Certificate100H8SmallCore.number408_11]
  rw [Erdos23Certificate100H8SmallCore.number408_12]
  rw [Erdos23Certificate100H8SmallCore.number408_13]
  rw [Erdos23Certificate100H8SmallCore.number408_14]
  rw [Erdos23Certificate100H8SmallCore.number408_15]
  rw [Erdos23Certificate100H8SmallCore.number408_16]
  rw [Erdos23Certificate100H8SmallCore.number408_17]
  rw [Erdos23Certificate100H8SmallCore.number408_18]
  rw [Erdos23Certificate100H8SmallCore.number408_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B408 source6, Erdos23Certificate100H8SmallCore.number408_52]
  decide +kernel

end Erdos23Certificate100H8Small
