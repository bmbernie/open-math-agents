import Erdos23Certificate100H8SmallCorePilot382Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked382 : score (matrix 8 0x65b3) = (3197116606532788960015744835945958274560) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B382 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B382 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B382 x y = Erdos23Certificate100H8SmallCore.B382 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B382 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags382_3, Erdos23Certificate100H8SmallCore.tagsOK382_3, Erdos23Certificate100H8SmallCore.valid382_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B382 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags382_4, Erdos23Certificate100H8SmallCore.tagsOK382_4, Erdos23Certificate100H8SmallCore.valid382_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B382 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags382_5, Erdos23Certificate100H8SmallCore.tagsOK382_5, Erdos23Certificate100H8SmallCore.valid382_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B382 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags382_6, Erdos23Certificate100H8SmallCore.tagsOK382_6, Erdos23Certificate100H8SmallCore.valid382_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B382 = (1011873472453150834985361798028689139200) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B382 = matrix 8 0x65b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x65b3
      FlagHosts8.deletionWitnesses[382] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B382 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B382 Erdos23Certificate100H8SmallCore.tags382_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B382 Erdos23Certificate100H8SmallCore.tags382_3, Erdos23Certificate100H8SmallCore.number382_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B382 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B382 Erdos23Certificate100H8SmallCore.tags382_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B382 Erdos23Certificate100H8SmallCore.tags382_3, Erdos23Certificate100H8SmallCore.number382_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B382 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B382 Erdos23Certificate100H8SmallCore.tags382_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B382 Erdos23Certificate100H8SmallCore.tags382_3, Erdos23Certificate100H8SmallCore.number382_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B382 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B382 symm Erdos23Certificate100H8SmallCore.tags382_4 Erdos23Certificate100H8SmallCore.tagsOK382_4, Erdos23Certificate100H8SmallCore.number382_4]
  rw [Erdos23Certificate100H8SmallCore.number382_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B382 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B382 Erdos23Certificate100H8SmallCore.tags382_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B382 Erdos23Certificate100H8SmallCore.tags382_4, Erdos23Certificate100H8SmallCore.number382_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B382 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B382 Erdos23Certificate100H8SmallCore.tags382_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B382 Erdos23Certificate100H8SmallCore.tags382_4, Erdos23Certificate100H8SmallCore.number382_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B382 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B382 Erdos23Certificate100H8SmallCore.tags382_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B382 Erdos23Certificate100H8SmallCore.tags382_4, Erdos23Certificate100H8SmallCore.number382_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B382 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B382 Erdos23Certificate100H8SmallCore.tags382_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B382 Erdos23Certificate100H8SmallCore.tags382_4, Erdos23Certificate100H8SmallCore.number382_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B382 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B382 Erdos23Certificate100H8SmallCore.tags382_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B382 Erdos23Certificate100H8SmallCore.tags382_4, Erdos23Certificate100H8SmallCore.number382_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B382 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B382 Erdos23Certificate100H8SmallCore.tags382_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B382 Erdos23Certificate100H8SmallCore.tags382_4, Erdos23Certificate100H8SmallCore.number382_11]
  rw [Erdos23Certificate100H8SmallCore.number382_12]
  rw [Erdos23Certificate100H8SmallCore.number382_13]
  rw [Erdos23Certificate100H8SmallCore.number382_14]
  rw [Erdos23Certificate100H8SmallCore.number382_15]
  rw [Erdos23Certificate100H8SmallCore.number382_16]
  rw [Erdos23Certificate100H8SmallCore.number382_17]
  rw [Erdos23Certificate100H8SmallCore.number382_18]
  rw [Erdos23Certificate100H8SmallCore.number382_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B382 source6, Erdos23Certificate100H8SmallCore.number382_52]
  decide +kernel

end Erdos23Certificate100H8Small
