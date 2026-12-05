import Erdos23Certificate100H8SmallCorePilot384Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked384 : score (matrix 8 0xe5b3) = (-528688802976229833422345703256361713920) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B384 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B384 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B384 x y = Erdos23Certificate100H8SmallCore.B384 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B384 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags384_3, Erdos23Certificate100H8SmallCore.tagsOK384_3, Erdos23Certificate100H8SmallCore.valid384_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B384 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags384_4, Erdos23Certificate100H8SmallCore.tagsOK384_4, Erdos23Certificate100H8SmallCore.valid384_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B384 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags384_5, Erdos23Certificate100H8SmallCore.tagsOK384_5, Erdos23Certificate100H8SmallCore.valid384_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B384 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags384_6, Erdos23Certificate100H8SmallCore.tagsOK384_6, Erdos23Certificate100H8SmallCore.valid384_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B384 = (117079926375170197465799364810741600000) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B384 = matrix 8 0xe5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0xe5b3
      FlagHosts8.deletionWitnesses[384] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B384 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B384 Erdos23Certificate100H8SmallCore.tags384_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B384 Erdos23Certificate100H8SmallCore.tags384_3, Erdos23Certificate100H8SmallCore.number384_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B384 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B384 Erdos23Certificate100H8SmallCore.tags384_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B384 Erdos23Certificate100H8SmallCore.tags384_3, Erdos23Certificate100H8SmallCore.number384_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B384 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B384 Erdos23Certificate100H8SmallCore.tags384_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B384 Erdos23Certificate100H8SmallCore.tags384_3, Erdos23Certificate100H8SmallCore.number384_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B384 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B384 symm Erdos23Certificate100H8SmallCore.tags384_4 Erdos23Certificate100H8SmallCore.tagsOK384_4, Erdos23Certificate100H8SmallCore.number384_4]
  rw [Erdos23Certificate100H8SmallCore.number384_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B384 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B384 Erdos23Certificate100H8SmallCore.tags384_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B384 Erdos23Certificate100H8SmallCore.tags384_4, Erdos23Certificate100H8SmallCore.number384_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B384 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B384 Erdos23Certificate100H8SmallCore.tags384_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B384 Erdos23Certificate100H8SmallCore.tags384_4, Erdos23Certificate100H8SmallCore.number384_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B384 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B384 Erdos23Certificate100H8SmallCore.tags384_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B384 Erdos23Certificate100H8SmallCore.tags384_4, Erdos23Certificate100H8SmallCore.number384_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B384 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B384 Erdos23Certificate100H8SmallCore.tags384_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B384 Erdos23Certificate100H8SmallCore.tags384_4, Erdos23Certificate100H8SmallCore.number384_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B384 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B384 Erdos23Certificate100H8SmallCore.tags384_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B384 Erdos23Certificate100H8SmallCore.tags384_4, Erdos23Certificate100H8SmallCore.number384_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B384 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B384 Erdos23Certificate100H8SmallCore.tags384_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B384 Erdos23Certificate100H8SmallCore.tags384_4, Erdos23Certificate100H8SmallCore.number384_11]
  rw [Erdos23Certificate100H8SmallCore.number384_12]
  rw [Erdos23Certificate100H8SmallCore.number384_13]
  rw [Erdos23Certificate100H8SmallCore.number384_14]
  rw [Erdos23Certificate100H8SmallCore.number384_15]
  rw [Erdos23Certificate100H8SmallCore.number384_16]
  rw [Erdos23Certificate100H8SmallCore.number384_17]
  rw [Erdos23Certificate100H8SmallCore.number384_18]
  rw [Erdos23Certificate100H8SmallCore.number384_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B384 source6, Erdos23Certificate100H8SmallCore.number384_52]
  decide +kernel

end Erdos23Certificate100H8Small
