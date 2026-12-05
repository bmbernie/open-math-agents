import Erdos23Certificate100H8SmallCorePilot403Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked403 : score (matrix 8 0x2ce5b3) = (975847738118320206993860568683797294080) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B403 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B403 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B403 x y = Erdos23Certificate100H8SmallCore.B403 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B403 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags403_3, Erdos23Certificate100H8SmallCore.tagsOK403_3, Erdos23Certificate100H8SmallCore.valid403_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B403 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags403_4, Erdos23Certificate100H8SmallCore.tagsOK403_4, Erdos23Certificate100H8SmallCore.valid403_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B403 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags403_5, Erdos23Certificate100H8SmallCore.tagsOK403_5, Erdos23Certificate100H8SmallCore.valid403_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B403 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags403_6, Erdos23Certificate100H8SmallCore.tagsOK403_6, Erdos23Certificate100H8SmallCore.valid403_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B403 = (126199981151505211404747329323339852800) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B403 = matrix 8 0x2ce5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x2ce5b3
      FlagHosts8.deletionWitnesses[403] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B403 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B403 Erdos23Certificate100H8SmallCore.tags403_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B403 Erdos23Certificate100H8SmallCore.tags403_3, Erdos23Certificate100H8SmallCore.number403_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B403 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B403 Erdos23Certificate100H8SmallCore.tags403_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B403 Erdos23Certificate100H8SmallCore.tags403_3, Erdos23Certificate100H8SmallCore.number403_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B403 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B403 Erdos23Certificate100H8SmallCore.tags403_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B403 Erdos23Certificate100H8SmallCore.tags403_3, Erdos23Certificate100H8SmallCore.number403_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B403 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B403 symm Erdos23Certificate100H8SmallCore.tags403_4 Erdos23Certificate100H8SmallCore.tagsOK403_4, Erdos23Certificate100H8SmallCore.number403_4]
  rw [Erdos23Certificate100H8SmallCore.number403_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B403 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B403 Erdos23Certificate100H8SmallCore.tags403_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B403 Erdos23Certificate100H8SmallCore.tags403_4, Erdos23Certificate100H8SmallCore.number403_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B403 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B403 Erdos23Certificate100H8SmallCore.tags403_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B403 Erdos23Certificate100H8SmallCore.tags403_4, Erdos23Certificate100H8SmallCore.number403_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B403 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B403 Erdos23Certificate100H8SmallCore.tags403_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B403 Erdos23Certificate100H8SmallCore.tags403_4, Erdos23Certificate100H8SmallCore.number403_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B403 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B403 Erdos23Certificate100H8SmallCore.tags403_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B403 Erdos23Certificate100H8SmallCore.tags403_4, Erdos23Certificate100H8SmallCore.number403_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B403 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B403 Erdos23Certificate100H8SmallCore.tags403_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B403 Erdos23Certificate100H8SmallCore.tags403_4, Erdos23Certificate100H8SmallCore.number403_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B403 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B403 Erdos23Certificate100H8SmallCore.tags403_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B403 Erdos23Certificate100H8SmallCore.tags403_4, Erdos23Certificate100H8SmallCore.number403_11]
  rw [Erdos23Certificate100H8SmallCore.number403_12]
  rw [Erdos23Certificate100H8SmallCore.number403_13]
  rw [Erdos23Certificate100H8SmallCore.number403_14]
  rw [Erdos23Certificate100H8SmallCore.number403_15]
  rw [Erdos23Certificate100H8SmallCore.number403_16]
  rw [Erdos23Certificate100H8SmallCore.number403_17]
  rw [Erdos23Certificate100H8SmallCore.number403_18]
  rw [Erdos23Certificate100H8SmallCore.number403_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B403 source6, Erdos23Certificate100H8SmallCore.number403_52]
  decide +kernel

end Erdos23Certificate100H8Small
