import Erdos23Certificate100H8SmallCorePilot400Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked400 : score (matrix 8 0x92365b3) = (-134130574756530963007907636901714508800) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B400 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B400 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B400 x y = Erdos23Certificate100H8SmallCore.B400 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B400 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags400_3, Erdos23Certificate100H8SmallCore.tagsOK400_3, Erdos23Certificate100H8SmallCore.valid400_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B400 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags400_4, Erdos23Certificate100H8SmallCore.tagsOK400_4, Erdos23Certificate100H8SmallCore.valid400_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B400 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags400_5, Erdos23Certificate100H8SmallCore.tagsOK400_5, Erdos23Certificate100H8SmallCore.valid400_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B400 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags400_6, Erdos23Certificate100H8SmallCore.tagsOK400_6, Erdos23Certificate100H8SmallCore.valid400_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B400 = (-648634565180583805903989495549118848000) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B400 = matrix 8 0x92365b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x92365b3
      FlagHosts8.deletionWitnesses[400] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B400 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B400 Erdos23Certificate100H8SmallCore.tags400_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B400 Erdos23Certificate100H8SmallCore.tags400_3, Erdos23Certificate100H8SmallCore.number400_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B400 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B400 Erdos23Certificate100H8SmallCore.tags400_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B400 Erdos23Certificate100H8SmallCore.tags400_3, Erdos23Certificate100H8SmallCore.number400_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B400 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B400 Erdos23Certificate100H8SmallCore.tags400_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B400 Erdos23Certificate100H8SmallCore.tags400_3, Erdos23Certificate100H8SmallCore.number400_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B400 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B400 symm Erdos23Certificate100H8SmallCore.tags400_4 Erdos23Certificate100H8SmallCore.tagsOK400_4, Erdos23Certificate100H8SmallCore.number400_4]
  rw [Erdos23Certificate100H8SmallCore.number400_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B400 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B400 Erdos23Certificate100H8SmallCore.tags400_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B400 Erdos23Certificate100H8SmallCore.tags400_4, Erdos23Certificate100H8SmallCore.number400_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B400 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B400 Erdos23Certificate100H8SmallCore.tags400_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B400 Erdos23Certificate100H8SmallCore.tags400_4, Erdos23Certificate100H8SmallCore.number400_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B400 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B400 Erdos23Certificate100H8SmallCore.tags400_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B400 Erdos23Certificate100H8SmallCore.tags400_4, Erdos23Certificate100H8SmallCore.number400_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B400 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B400 Erdos23Certificate100H8SmallCore.tags400_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B400 Erdos23Certificate100H8SmallCore.tags400_4, Erdos23Certificate100H8SmallCore.number400_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B400 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B400 Erdos23Certificate100H8SmallCore.tags400_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B400 Erdos23Certificate100H8SmallCore.tags400_4, Erdos23Certificate100H8SmallCore.number400_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B400 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B400 Erdos23Certificate100H8SmallCore.tags400_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B400 Erdos23Certificate100H8SmallCore.tags400_4, Erdos23Certificate100H8SmallCore.number400_11]
  rw [Erdos23Certificate100H8SmallCore.number400_12]
  rw [Erdos23Certificate100H8SmallCore.number400_13]
  rw [Erdos23Certificate100H8SmallCore.number400_14]
  rw [Erdos23Certificate100H8SmallCore.number400_15]
  rw [Erdos23Certificate100H8SmallCore.number400_16]
  rw [Erdos23Certificate100H8SmallCore.number400_17]
  rw [Erdos23Certificate100H8SmallCore.number400_18]
  rw [Erdos23Certificate100H8SmallCore.number400_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B400 source6, Erdos23Certificate100H8SmallCore.number400_52]
  decide +kernel

end Erdos23Certificate100H8Small
