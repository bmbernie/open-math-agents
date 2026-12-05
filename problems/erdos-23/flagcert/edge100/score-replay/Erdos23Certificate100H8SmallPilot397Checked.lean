import Erdos23Certificate100H8SmallCorePilot397Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked397 : score (matrix 8 0x44365b3) = (-949753628022436004928677138228186173440) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B397 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B397 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B397 x y = Erdos23Certificate100H8SmallCore.B397 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B397 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags397_3, Erdos23Certificate100H8SmallCore.tagsOK397_3, Erdos23Certificate100H8SmallCore.valid397_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B397 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags397_4, Erdos23Certificate100H8SmallCore.tagsOK397_4, Erdos23Certificate100H8SmallCore.valid397_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B397 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags397_5, Erdos23Certificate100H8SmallCore.tagsOK397_5, Erdos23Certificate100H8SmallCore.valid397_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B397 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags397_6, Erdos23Certificate100H8SmallCore.tagsOK397_6, Erdos23Certificate100H8SmallCore.valid397_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B397 = (-87288972578555640462074361840815462400) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B397 = matrix 8 0x44365b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x44365b3
      FlagHosts8.deletionWitnesses[397] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B397 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B397 Erdos23Certificate100H8SmallCore.tags397_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B397 Erdos23Certificate100H8SmallCore.tags397_3, Erdos23Certificate100H8SmallCore.number397_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B397 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B397 Erdos23Certificate100H8SmallCore.tags397_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B397 Erdos23Certificate100H8SmallCore.tags397_3, Erdos23Certificate100H8SmallCore.number397_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B397 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B397 Erdos23Certificate100H8SmallCore.tags397_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B397 Erdos23Certificate100H8SmallCore.tags397_3, Erdos23Certificate100H8SmallCore.number397_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B397 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B397 symm Erdos23Certificate100H8SmallCore.tags397_4 Erdos23Certificate100H8SmallCore.tagsOK397_4, Erdos23Certificate100H8SmallCore.number397_4]
  rw [Erdos23Certificate100H8SmallCore.number397_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B397 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B397 Erdos23Certificate100H8SmallCore.tags397_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B397 Erdos23Certificate100H8SmallCore.tags397_4, Erdos23Certificate100H8SmallCore.number397_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B397 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B397 Erdos23Certificate100H8SmallCore.tags397_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B397 Erdos23Certificate100H8SmallCore.tags397_4, Erdos23Certificate100H8SmallCore.number397_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B397 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B397 Erdos23Certificate100H8SmallCore.tags397_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B397 Erdos23Certificate100H8SmallCore.tags397_4, Erdos23Certificate100H8SmallCore.number397_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B397 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B397 Erdos23Certificate100H8SmallCore.tags397_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B397 Erdos23Certificate100H8SmallCore.tags397_4, Erdos23Certificate100H8SmallCore.number397_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B397 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B397 Erdos23Certificate100H8SmallCore.tags397_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B397 Erdos23Certificate100H8SmallCore.tags397_4, Erdos23Certificate100H8SmallCore.number397_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B397 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B397 Erdos23Certificate100H8SmallCore.tags397_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B397 Erdos23Certificate100H8SmallCore.tags397_4, Erdos23Certificate100H8SmallCore.number397_11]
  rw [Erdos23Certificate100H8SmallCore.number397_12]
  rw [Erdos23Certificate100H8SmallCore.number397_13]
  rw [Erdos23Certificate100H8SmallCore.number397_14]
  rw [Erdos23Certificate100H8SmallCore.number397_15]
  rw [Erdos23Certificate100H8SmallCore.number397_16]
  rw [Erdos23Certificate100H8SmallCore.number397_17]
  rw [Erdos23Certificate100H8SmallCore.number397_18]
  rw [Erdos23Certificate100H8SmallCore.number397_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B397 source6, Erdos23Certificate100H8SmallCore.number397_52]
  decide +kernel

end Erdos23Certificate100H8Small
