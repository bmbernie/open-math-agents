import Erdos23Certificate100H8SmallCorePilot407Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked407 : score (matrix 8 0x32ce5b3) = (-4250846906410278711436864484823941299200) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B407 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B407 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B407 x y = Erdos23Certificate100H8SmallCore.B407 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B407 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags407_3, Erdos23Certificate100H8SmallCore.tagsOK407_3, Erdos23Certificate100H8SmallCore.valid407_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B407 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags407_4, Erdos23Certificate100H8SmallCore.tagsOK407_4, Erdos23Certificate100H8SmallCore.valid407_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B407 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags407_5, Erdos23Certificate100H8SmallCore.tagsOK407_5, Erdos23Certificate100H8SmallCore.valid407_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B407 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags407_6, Erdos23Certificate100H8SmallCore.tagsOK407_6, Erdos23Certificate100H8SmallCore.valid407_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B407 = (1910236365935601711082071866812736640000) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B407 = matrix 8 0x32ce5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x32ce5b3
      FlagHosts8.deletionWitnesses[407] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B407 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B407 Erdos23Certificate100H8SmallCore.tags407_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B407 Erdos23Certificate100H8SmallCore.tags407_3, Erdos23Certificate100H8SmallCore.number407_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B407 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B407 Erdos23Certificate100H8SmallCore.tags407_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B407 Erdos23Certificate100H8SmallCore.tags407_3, Erdos23Certificate100H8SmallCore.number407_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B407 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B407 Erdos23Certificate100H8SmallCore.tags407_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B407 Erdos23Certificate100H8SmallCore.tags407_3, Erdos23Certificate100H8SmallCore.number407_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B407 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B407 symm Erdos23Certificate100H8SmallCore.tags407_4 Erdos23Certificate100H8SmallCore.tagsOK407_4, Erdos23Certificate100H8SmallCore.number407_4]
  rw [Erdos23Certificate100H8SmallCore.number407_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B407 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B407 Erdos23Certificate100H8SmallCore.tags407_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B407 Erdos23Certificate100H8SmallCore.tags407_4, Erdos23Certificate100H8SmallCore.number407_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B407 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B407 Erdos23Certificate100H8SmallCore.tags407_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B407 Erdos23Certificate100H8SmallCore.tags407_4, Erdos23Certificate100H8SmallCore.number407_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B407 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B407 Erdos23Certificate100H8SmallCore.tags407_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B407 Erdos23Certificate100H8SmallCore.tags407_4, Erdos23Certificate100H8SmallCore.number407_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B407 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B407 Erdos23Certificate100H8SmallCore.tags407_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B407 Erdos23Certificate100H8SmallCore.tags407_4, Erdos23Certificate100H8SmallCore.number407_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B407 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B407 Erdos23Certificate100H8SmallCore.tags407_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B407 Erdos23Certificate100H8SmallCore.tags407_4, Erdos23Certificate100H8SmallCore.number407_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B407 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B407 Erdos23Certificate100H8SmallCore.tags407_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B407 Erdos23Certificate100H8SmallCore.tags407_4, Erdos23Certificate100H8SmallCore.number407_11]
  rw [Erdos23Certificate100H8SmallCore.number407_12]
  rw [Erdos23Certificate100H8SmallCore.number407_13]
  rw [Erdos23Certificate100H8SmallCore.number407_14]
  rw [Erdos23Certificate100H8SmallCore.number407_15]
  rw [Erdos23Certificate100H8SmallCore.number407_16]
  rw [Erdos23Certificate100H8SmallCore.number407_17]
  rw [Erdos23Certificate100H8SmallCore.number407_18]
  rw [Erdos23Certificate100H8SmallCore.number407_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B407 source6, Erdos23Certificate100H8SmallCore.number407_52]
  decide +kernel

end Erdos23Certificate100H8Small
