import Erdos23Certificate100H8SmallCorePilot409Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked409 : score (matrix 8 0xccce5b3) = (-13816756913194407062240193576298190929920) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B409 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B409 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B409 x y = Erdos23Certificate100H8SmallCore.B409 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B409 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags409_3, Erdos23Certificate100H8SmallCore.tagsOK409_3, Erdos23Certificate100H8SmallCore.valid409_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B409 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags409_4, Erdos23Certificate100H8SmallCore.tagsOK409_4, Erdos23Certificate100H8SmallCore.valid409_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B409 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags409_5, Erdos23Certificate100H8SmallCore.tagsOK409_5, Erdos23Certificate100H8SmallCore.valid409_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B409 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags409_6, Erdos23Certificate100H8SmallCore.tagsOK409_6, Erdos23Certificate100H8SmallCore.valid409_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B409 = (1328351490217679438821775627693725286400) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B409 = matrix 8 0xccce5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0xccce5b3
      FlagHosts8.deletionWitnesses[409] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B409 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B409 Erdos23Certificate100H8SmallCore.tags409_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B409 Erdos23Certificate100H8SmallCore.tags409_3, Erdos23Certificate100H8SmallCore.number409_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B409 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B409 Erdos23Certificate100H8SmallCore.tags409_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B409 Erdos23Certificate100H8SmallCore.tags409_3, Erdos23Certificate100H8SmallCore.number409_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B409 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B409 Erdos23Certificate100H8SmallCore.tags409_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B409 Erdos23Certificate100H8SmallCore.tags409_3, Erdos23Certificate100H8SmallCore.number409_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B409 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B409 symm Erdos23Certificate100H8SmallCore.tags409_4 Erdos23Certificate100H8SmallCore.tagsOK409_4, Erdos23Certificate100H8SmallCore.number409_4]
  rw [Erdos23Certificate100H8SmallCore.number409_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B409 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B409 Erdos23Certificate100H8SmallCore.tags409_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B409 Erdos23Certificate100H8SmallCore.tags409_4, Erdos23Certificate100H8SmallCore.number409_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B409 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B409 Erdos23Certificate100H8SmallCore.tags409_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B409 Erdos23Certificate100H8SmallCore.tags409_4, Erdos23Certificate100H8SmallCore.number409_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B409 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B409 Erdos23Certificate100H8SmallCore.tags409_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B409 Erdos23Certificate100H8SmallCore.tags409_4, Erdos23Certificate100H8SmallCore.number409_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B409 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B409 Erdos23Certificate100H8SmallCore.tags409_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B409 Erdos23Certificate100H8SmallCore.tags409_4, Erdos23Certificate100H8SmallCore.number409_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B409 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B409 Erdos23Certificate100H8SmallCore.tags409_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B409 Erdos23Certificate100H8SmallCore.tags409_4, Erdos23Certificate100H8SmallCore.number409_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B409 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B409 Erdos23Certificate100H8SmallCore.tags409_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B409 Erdos23Certificate100H8SmallCore.tags409_4, Erdos23Certificate100H8SmallCore.number409_11]
  rw [Erdos23Certificate100H8SmallCore.number409_12]
  rw [Erdos23Certificate100H8SmallCore.number409_13]
  rw [Erdos23Certificate100H8SmallCore.number409_14]
  rw [Erdos23Certificate100H8SmallCore.number409_15]
  rw [Erdos23Certificate100H8SmallCore.number409_16]
  rw [Erdos23Certificate100H8SmallCore.number409_17]
  rw [Erdos23Certificate100H8SmallCore.number409_18]
  rw [Erdos23Certificate100H8SmallCore.number409_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B409 source6, Erdos23Certificate100H8SmallCore.number409_52]
  decide +kernel

end Erdos23Certificate100H8Small
