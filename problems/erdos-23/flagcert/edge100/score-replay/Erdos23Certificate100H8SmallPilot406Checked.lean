import Erdos23Certificate100H8SmallCorePilot406Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked406 : score (matrix 8 0x12ce5b3) = (-124296594144919119591718385606604157440) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B406 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B406 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B406 x y = Erdos23Certificate100H8SmallCore.B406 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B406 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags406_3, Erdos23Certificate100H8SmallCore.tagsOK406_3, Erdos23Certificate100H8SmallCore.valid406_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B406 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags406_4, Erdos23Certificate100H8SmallCore.tagsOK406_4, Erdos23Certificate100H8SmallCore.valid406_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B406 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags406_5, Erdos23Certificate100H8SmallCore.tagsOK406_5, Erdos23Certificate100H8SmallCore.valid406_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B406 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags406_6, Erdos23Certificate100H8SmallCore.tagsOK406_6, Erdos23Certificate100H8SmallCore.valid406_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B406 = (444997707459974476867778549598339264000) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B406 = matrix 8 0x12ce5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x12ce5b3
      FlagHosts8.deletionWitnesses[406] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B406 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B406 Erdos23Certificate100H8SmallCore.tags406_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B406 Erdos23Certificate100H8SmallCore.tags406_3, Erdos23Certificate100H8SmallCore.number406_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B406 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B406 Erdos23Certificate100H8SmallCore.tags406_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B406 Erdos23Certificate100H8SmallCore.tags406_3, Erdos23Certificate100H8SmallCore.number406_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B406 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B406 Erdos23Certificate100H8SmallCore.tags406_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B406 Erdos23Certificate100H8SmallCore.tags406_3, Erdos23Certificate100H8SmallCore.number406_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B406 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B406 symm Erdos23Certificate100H8SmallCore.tags406_4 Erdos23Certificate100H8SmallCore.tagsOK406_4, Erdos23Certificate100H8SmallCore.number406_4]
  rw [Erdos23Certificate100H8SmallCore.number406_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B406 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B406 Erdos23Certificate100H8SmallCore.tags406_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B406 Erdos23Certificate100H8SmallCore.tags406_4, Erdos23Certificate100H8SmallCore.number406_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B406 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B406 Erdos23Certificate100H8SmallCore.tags406_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B406 Erdos23Certificate100H8SmallCore.tags406_4, Erdos23Certificate100H8SmallCore.number406_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B406 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B406 Erdos23Certificate100H8SmallCore.tags406_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B406 Erdos23Certificate100H8SmallCore.tags406_4, Erdos23Certificate100H8SmallCore.number406_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B406 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B406 Erdos23Certificate100H8SmallCore.tags406_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B406 Erdos23Certificate100H8SmallCore.tags406_4, Erdos23Certificate100H8SmallCore.number406_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B406 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B406 Erdos23Certificate100H8SmallCore.tags406_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B406 Erdos23Certificate100H8SmallCore.tags406_4, Erdos23Certificate100H8SmallCore.number406_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B406 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B406 Erdos23Certificate100H8SmallCore.tags406_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B406 Erdos23Certificate100H8SmallCore.tags406_4, Erdos23Certificate100H8SmallCore.number406_11]
  rw [Erdos23Certificate100H8SmallCore.number406_12]
  rw [Erdos23Certificate100H8SmallCore.number406_13]
  rw [Erdos23Certificate100H8SmallCore.number406_14]
  rw [Erdos23Certificate100H8SmallCore.number406_15]
  rw [Erdos23Certificate100H8SmallCore.number406_16]
  rw [Erdos23Certificate100H8SmallCore.number406_17]
  rw [Erdos23Certificate100H8SmallCore.number406_18]
  rw [Erdos23Certificate100H8SmallCore.number406_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B406 source6, Erdos23Certificate100H8SmallCore.number406_52]
  decide +kernel

end Erdos23Certificate100H8Small
