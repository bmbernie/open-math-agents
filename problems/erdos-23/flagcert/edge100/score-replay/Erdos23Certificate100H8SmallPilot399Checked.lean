import Erdos23Certificate100H8SmallCorePilot399Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked399 : score (matrix 8 0x82365b3) = (550231767357706152483425315147910574080) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B399 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B399 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B399 x y = Erdos23Certificate100H8SmallCore.B399 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B399 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags399_3, Erdos23Certificate100H8SmallCore.tagsOK399_3, Erdos23Certificate100H8SmallCore.valid399_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B399 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags399_4, Erdos23Certificate100H8SmallCore.tagsOK399_4, Erdos23Certificate100H8SmallCore.valid399_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B399 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags399_5, Erdos23Certificate100H8SmallCore.tagsOK399_5, Erdos23Certificate100H8SmallCore.valid399_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B399 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags399_6, Erdos23Certificate100H8SmallCore.tagsOK399_6, Erdos23Certificate100H8SmallCore.valid399_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B399 = (-374671761957647413723031261422914662400) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B399 = matrix 8 0x82365b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x82365b3
      FlagHosts8.deletionWitnesses[399] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B399 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B399 Erdos23Certificate100H8SmallCore.tags399_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B399 Erdos23Certificate100H8SmallCore.tags399_3, Erdos23Certificate100H8SmallCore.number399_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B399 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B399 Erdos23Certificate100H8SmallCore.tags399_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B399 Erdos23Certificate100H8SmallCore.tags399_3, Erdos23Certificate100H8SmallCore.number399_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B399 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B399 Erdos23Certificate100H8SmallCore.tags399_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B399 Erdos23Certificate100H8SmallCore.tags399_3, Erdos23Certificate100H8SmallCore.number399_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B399 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B399 symm Erdos23Certificate100H8SmallCore.tags399_4 Erdos23Certificate100H8SmallCore.tagsOK399_4, Erdos23Certificate100H8SmallCore.number399_4]
  rw [Erdos23Certificate100H8SmallCore.number399_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B399 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B399 Erdos23Certificate100H8SmallCore.tags399_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B399 Erdos23Certificate100H8SmallCore.tags399_4, Erdos23Certificate100H8SmallCore.number399_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B399 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B399 Erdos23Certificate100H8SmallCore.tags399_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B399 Erdos23Certificate100H8SmallCore.tags399_4, Erdos23Certificate100H8SmallCore.number399_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B399 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B399 Erdos23Certificate100H8SmallCore.tags399_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B399 Erdos23Certificate100H8SmallCore.tags399_4, Erdos23Certificate100H8SmallCore.number399_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B399 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B399 Erdos23Certificate100H8SmallCore.tags399_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B399 Erdos23Certificate100H8SmallCore.tags399_4, Erdos23Certificate100H8SmallCore.number399_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B399 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B399 Erdos23Certificate100H8SmallCore.tags399_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B399 Erdos23Certificate100H8SmallCore.tags399_4, Erdos23Certificate100H8SmallCore.number399_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B399 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B399 Erdos23Certificate100H8SmallCore.tags399_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B399 Erdos23Certificate100H8SmallCore.tags399_4, Erdos23Certificate100H8SmallCore.number399_11]
  rw [Erdos23Certificate100H8SmallCore.number399_12]
  rw [Erdos23Certificate100H8SmallCore.number399_13]
  rw [Erdos23Certificate100H8SmallCore.number399_14]
  rw [Erdos23Certificate100H8SmallCore.number399_15]
  rw [Erdos23Certificate100H8SmallCore.number399_16]
  rw [Erdos23Certificate100H8SmallCore.number399_17]
  rw [Erdos23Certificate100H8SmallCore.number399_18]
  rw [Erdos23Certificate100H8SmallCore.number399_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B399 source6, Erdos23Certificate100H8SmallCore.number399_52]
  decide +kernel

end Erdos23Certificate100H8Small
