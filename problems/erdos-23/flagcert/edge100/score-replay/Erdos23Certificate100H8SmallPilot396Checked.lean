import Erdos23Certificate100H8SmallCorePilot396Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked396 : score (matrix 8 0x40365b3) = (-763762322851844559179175187637466919680) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B396 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B396 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B396 x y = Erdos23Certificate100H8SmallCore.B396 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B396 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags396_3, Erdos23Certificate100H8SmallCore.tagsOK396_3, Erdos23Certificate100H8SmallCore.valid396_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B396 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags396_4, Erdos23Certificate100H8SmallCore.tagsOK396_4, Erdos23Certificate100H8SmallCore.valid396_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B396 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags396_5, Erdos23Certificate100H8SmallCore.tagsOK396_5, Erdos23Certificate100H8SmallCore.valid396_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B396 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags396_6, Erdos23Certificate100H8SmallCore.tagsOK396_6, Erdos23Certificate100H8SmallCore.valid396_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B396 = (-377677914414505265725254447579409017600) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B396 = matrix 8 0x40365b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x40365b3
      FlagHosts8.deletionWitnesses[396] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B396 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B396 Erdos23Certificate100H8SmallCore.tags396_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B396 Erdos23Certificate100H8SmallCore.tags396_3, Erdos23Certificate100H8SmallCore.number396_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B396 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B396 Erdos23Certificate100H8SmallCore.tags396_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B396 Erdos23Certificate100H8SmallCore.tags396_3, Erdos23Certificate100H8SmallCore.number396_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B396 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B396 Erdos23Certificate100H8SmallCore.tags396_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B396 Erdos23Certificate100H8SmallCore.tags396_3, Erdos23Certificate100H8SmallCore.number396_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B396 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B396 symm Erdos23Certificate100H8SmallCore.tags396_4 Erdos23Certificate100H8SmallCore.tagsOK396_4, Erdos23Certificate100H8SmallCore.number396_4]
  rw [Erdos23Certificate100H8SmallCore.number396_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B396 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B396 Erdos23Certificate100H8SmallCore.tags396_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B396 Erdos23Certificate100H8SmallCore.tags396_4, Erdos23Certificate100H8SmallCore.number396_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B396 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B396 Erdos23Certificate100H8SmallCore.tags396_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B396 Erdos23Certificate100H8SmallCore.tags396_4, Erdos23Certificate100H8SmallCore.number396_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B396 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B396 Erdos23Certificate100H8SmallCore.tags396_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B396 Erdos23Certificate100H8SmallCore.tags396_4, Erdos23Certificate100H8SmallCore.number396_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B396 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B396 Erdos23Certificate100H8SmallCore.tags396_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B396 Erdos23Certificate100H8SmallCore.tags396_4, Erdos23Certificate100H8SmallCore.number396_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B396 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B396 Erdos23Certificate100H8SmallCore.tags396_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B396 Erdos23Certificate100H8SmallCore.tags396_4, Erdos23Certificate100H8SmallCore.number396_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B396 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B396 Erdos23Certificate100H8SmallCore.tags396_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B396 Erdos23Certificate100H8SmallCore.tags396_4, Erdos23Certificate100H8SmallCore.number396_11]
  rw [Erdos23Certificate100H8SmallCore.number396_12]
  rw [Erdos23Certificate100H8SmallCore.number396_13]
  rw [Erdos23Certificate100H8SmallCore.number396_14]
  rw [Erdos23Certificate100H8SmallCore.number396_15]
  rw [Erdos23Certificate100H8SmallCore.number396_16]
  rw [Erdos23Certificate100H8SmallCore.number396_17]
  rw [Erdos23Certificate100H8SmallCore.number396_18]
  rw [Erdos23Certificate100H8SmallCore.number396_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B396 source6, Erdos23Certificate100H8SmallCore.number396_52]
  decide +kernel

end Erdos23Certificate100H8Small
