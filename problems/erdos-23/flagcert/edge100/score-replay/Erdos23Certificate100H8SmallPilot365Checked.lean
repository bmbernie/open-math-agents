import Erdos23Certificate100H8SmallCorePilot365Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked365 : score (matrix 8 0xc0825b3) = (-845996638535817869970441106464221107200) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B365 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B365 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B365 x y = Erdos23Certificate100H8SmallCore.B365 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B365 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags365_3, Erdos23Certificate100H8SmallCore.tagsOK365_3, Erdos23Certificate100H8SmallCore.valid365_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B365 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags365_4, Erdos23Certificate100H8SmallCore.tagsOK365_4, Erdos23Certificate100H8SmallCore.valid365_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B365 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags365_5, Erdos23Certificate100H8SmallCore.tagsOK365_5, Erdos23Certificate100H8SmallCore.valid365_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B365 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags365_6, Erdos23Certificate100H8SmallCore.tagsOK365_6, Erdos23Certificate100H8SmallCore.valid365_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B365 = (-331085115329287932273774539886661555200) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B365 = matrix 8 0xc0825b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0xc0825b3
      FlagHosts8.deletionWitnesses[365] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B365 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B365 Erdos23Certificate100H8SmallCore.tags365_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B365 Erdos23Certificate100H8SmallCore.tags365_3, Erdos23Certificate100H8SmallCore.number365_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B365 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B365 Erdos23Certificate100H8SmallCore.tags365_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B365 Erdos23Certificate100H8SmallCore.tags365_3, Erdos23Certificate100H8SmallCore.number365_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B365 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B365 Erdos23Certificate100H8SmallCore.tags365_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B365 Erdos23Certificate100H8SmallCore.tags365_3, Erdos23Certificate100H8SmallCore.number365_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B365 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B365 symm Erdos23Certificate100H8SmallCore.tags365_4 Erdos23Certificate100H8SmallCore.tagsOK365_4, Erdos23Certificate100H8SmallCore.number365_4]
  rw [Erdos23Certificate100H8SmallCore.number365_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B365 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B365 Erdos23Certificate100H8SmallCore.tags365_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B365 Erdos23Certificate100H8SmallCore.tags365_4, Erdos23Certificate100H8SmallCore.number365_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B365 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B365 Erdos23Certificate100H8SmallCore.tags365_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B365 Erdos23Certificate100H8SmallCore.tags365_4, Erdos23Certificate100H8SmallCore.number365_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B365 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B365 Erdos23Certificate100H8SmallCore.tags365_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B365 Erdos23Certificate100H8SmallCore.tags365_4, Erdos23Certificate100H8SmallCore.number365_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B365 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B365 Erdos23Certificate100H8SmallCore.tags365_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B365 Erdos23Certificate100H8SmallCore.tags365_4, Erdos23Certificate100H8SmallCore.number365_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B365 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B365 Erdos23Certificate100H8SmallCore.tags365_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B365 Erdos23Certificate100H8SmallCore.tags365_4, Erdos23Certificate100H8SmallCore.number365_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B365 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B365 Erdos23Certificate100H8SmallCore.tags365_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B365 Erdos23Certificate100H8SmallCore.tags365_4, Erdos23Certificate100H8SmallCore.number365_11]
  rw [Erdos23Certificate100H8SmallCore.number365_12]
  rw [Erdos23Certificate100H8SmallCore.number365_13]
  rw [Erdos23Certificate100H8SmallCore.number365_14]
  rw [Erdos23Certificate100H8SmallCore.number365_15]
  rw [Erdos23Certificate100H8SmallCore.number365_16]
  rw [Erdos23Certificate100H8SmallCore.number365_17]
  rw [Erdos23Certificate100H8SmallCore.number365_18]
  rw [Erdos23Certificate100H8SmallCore.number365_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B365 source6, Erdos23Certificate100H8SmallCore.number365_52]
  decide +kernel

end Erdos23Certificate100H8Small
