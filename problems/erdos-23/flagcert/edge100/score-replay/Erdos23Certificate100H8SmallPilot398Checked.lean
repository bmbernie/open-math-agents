import Erdos23Certificate100H8SmallCorePilot398Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked398 : score (matrix 8 0x80365b3) = (1203203751465662863236218245882757080320) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B398 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B398 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B398 x y = Erdos23Certificate100H8SmallCore.B398 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B398 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags398_3, Erdos23Certificate100H8SmallCore.tagsOK398_3, Erdos23Certificate100H8SmallCore.valid398_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B398 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags398_4, Erdos23Certificate100H8SmallCore.tagsOK398_4, Erdos23Certificate100H8SmallCore.valid398_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B398 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags398_5, Erdos23Certificate100H8SmallCore.tagsOK398_5, Erdos23Certificate100H8SmallCore.valid398_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B398 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags398_6, Erdos23Certificate100H8SmallCore.tagsOK398_6, Erdos23Certificate100H8SmallCore.valid398_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B398 = (-207210469978578660032476550648896992000) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B398 = matrix 8 0x80365b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x80365b3
      FlagHosts8.deletionWitnesses[398] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B398 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B398 Erdos23Certificate100H8SmallCore.tags398_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B398 Erdos23Certificate100H8SmallCore.tags398_3, Erdos23Certificate100H8SmallCore.number398_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B398 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B398 Erdos23Certificate100H8SmallCore.tags398_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B398 Erdos23Certificate100H8SmallCore.tags398_3, Erdos23Certificate100H8SmallCore.number398_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B398 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B398 Erdos23Certificate100H8SmallCore.tags398_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B398 Erdos23Certificate100H8SmallCore.tags398_3, Erdos23Certificate100H8SmallCore.number398_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B398 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B398 symm Erdos23Certificate100H8SmallCore.tags398_4 Erdos23Certificate100H8SmallCore.tagsOK398_4, Erdos23Certificate100H8SmallCore.number398_4]
  rw [Erdos23Certificate100H8SmallCore.number398_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B398 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B398 Erdos23Certificate100H8SmallCore.tags398_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B398 Erdos23Certificate100H8SmallCore.tags398_4, Erdos23Certificate100H8SmallCore.number398_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B398 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B398 Erdos23Certificate100H8SmallCore.tags398_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B398 Erdos23Certificate100H8SmallCore.tags398_4, Erdos23Certificate100H8SmallCore.number398_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B398 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B398 Erdos23Certificate100H8SmallCore.tags398_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B398 Erdos23Certificate100H8SmallCore.tags398_4, Erdos23Certificate100H8SmallCore.number398_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B398 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B398 Erdos23Certificate100H8SmallCore.tags398_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B398 Erdos23Certificate100H8SmallCore.tags398_4, Erdos23Certificate100H8SmallCore.number398_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B398 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B398 Erdos23Certificate100H8SmallCore.tags398_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B398 Erdos23Certificate100H8SmallCore.tags398_4, Erdos23Certificate100H8SmallCore.number398_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B398 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B398 Erdos23Certificate100H8SmallCore.tags398_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B398 Erdos23Certificate100H8SmallCore.tags398_4, Erdos23Certificate100H8SmallCore.number398_11]
  rw [Erdos23Certificate100H8SmallCore.number398_12]
  rw [Erdos23Certificate100H8SmallCore.number398_13]
  rw [Erdos23Certificate100H8SmallCore.number398_14]
  rw [Erdos23Certificate100H8SmallCore.number398_15]
  rw [Erdos23Certificate100H8SmallCore.number398_16]
  rw [Erdos23Certificate100H8SmallCore.number398_17]
  rw [Erdos23Certificate100H8SmallCore.number398_18]
  rw [Erdos23Certificate100H8SmallCore.number398_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B398 source6, Erdos23Certificate100H8SmallCore.number398_52]
  decide +kernel

end Erdos23Certificate100H8Small
