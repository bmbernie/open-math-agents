import Erdos23Certificate100H8SmallCorePilot380Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked380 : score (matrix 8 0x81825b3) = (-1904684069395696177431733059251253642240) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B380 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B380 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B380 x y = Erdos23Certificate100H8SmallCore.B380 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B380 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags380_3, Erdos23Certificate100H8SmallCore.tagsOK380_3, Erdos23Certificate100H8SmallCore.valid380_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B380 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags380_4, Erdos23Certificate100H8SmallCore.tagsOK380_4, Erdos23Certificate100H8SmallCore.valid380_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B380 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags380_5, Erdos23Certificate100H8SmallCore.tagsOK380_5, Erdos23Certificate100H8SmallCore.valid380_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B380 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags380_6, Erdos23Certificate100H8SmallCore.tagsOK380_6, Erdos23Certificate100H8SmallCore.valid380_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B380 = (-146993577829600027216719930645424665600) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B380 = matrix 8 0x81825b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x81825b3
      FlagHosts8.deletionWitnesses[380] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B380 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B380 Erdos23Certificate100H8SmallCore.tags380_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B380 Erdos23Certificate100H8SmallCore.tags380_3, Erdos23Certificate100H8SmallCore.number380_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B380 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B380 Erdos23Certificate100H8SmallCore.tags380_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B380 Erdos23Certificate100H8SmallCore.tags380_3, Erdos23Certificate100H8SmallCore.number380_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B380 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B380 Erdos23Certificate100H8SmallCore.tags380_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B380 Erdos23Certificate100H8SmallCore.tags380_3, Erdos23Certificate100H8SmallCore.number380_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B380 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B380 symm Erdos23Certificate100H8SmallCore.tags380_4 Erdos23Certificate100H8SmallCore.tagsOK380_4, Erdos23Certificate100H8SmallCore.number380_4]
  rw [Erdos23Certificate100H8SmallCore.number380_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B380 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B380 Erdos23Certificate100H8SmallCore.tags380_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B380 Erdos23Certificate100H8SmallCore.tags380_4, Erdos23Certificate100H8SmallCore.number380_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B380 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B380 Erdos23Certificate100H8SmallCore.tags380_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B380 Erdos23Certificate100H8SmallCore.tags380_4, Erdos23Certificate100H8SmallCore.number380_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B380 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B380 Erdos23Certificate100H8SmallCore.tags380_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B380 Erdos23Certificate100H8SmallCore.tags380_4, Erdos23Certificate100H8SmallCore.number380_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B380 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B380 Erdos23Certificate100H8SmallCore.tags380_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B380 Erdos23Certificate100H8SmallCore.tags380_4, Erdos23Certificate100H8SmallCore.number380_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B380 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B380 Erdos23Certificate100H8SmallCore.tags380_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B380 Erdos23Certificate100H8SmallCore.tags380_4, Erdos23Certificate100H8SmallCore.number380_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B380 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B380 Erdos23Certificate100H8SmallCore.tags380_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B380 Erdos23Certificate100H8SmallCore.tags380_4, Erdos23Certificate100H8SmallCore.number380_11]
  rw [Erdos23Certificate100H8SmallCore.number380_12]
  rw [Erdos23Certificate100H8SmallCore.number380_13]
  rw [Erdos23Certificate100H8SmallCore.number380_14]
  rw [Erdos23Certificate100H8SmallCore.number380_15]
  rw [Erdos23Certificate100H8SmallCore.number380_16]
  rw [Erdos23Certificate100H8SmallCore.number380_17]
  rw [Erdos23Certificate100H8SmallCore.number380_18]
  rw [Erdos23Certificate100H8SmallCore.number380_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B380 source6, Erdos23Certificate100H8SmallCore.number380_52]
  decide +kernel

end Erdos23Certificate100H8Small
