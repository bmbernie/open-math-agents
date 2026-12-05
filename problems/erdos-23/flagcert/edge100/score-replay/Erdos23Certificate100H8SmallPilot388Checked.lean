import Erdos23Certificate100H8SmallCorePilot388Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked388 : score (matrix 8 0x800e5b3) = (-84407320297938508079761203524263480320) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B388 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B388 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B388 x y = Erdos23Certificate100H8SmallCore.B388 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B388 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags388_3, Erdos23Certificate100H8SmallCore.tagsOK388_3, Erdos23Certificate100H8SmallCore.valid388_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B388 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags388_4, Erdos23Certificate100H8SmallCore.tagsOK388_4, Erdos23Certificate100H8SmallCore.valid388_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B388 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags388_5, Erdos23Certificate100H8SmallCore.tagsOK388_5, Erdos23Certificate100H8SmallCore.valid388_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B388 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags388_6, Erdos23Certificate100H8SmallCore.tagsOK388_6, Erdos23Certificate100H8SmallCore.valid388_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B388 = (196535566949882195677890513307038796800) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B388 = matrix 8 0x800e5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x800e5b3
      FlagHosts8.deletionWitnesses[388] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B388 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B388 Erdos23Certificate100H8SmallCore.tags388_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B388 Erdos23Certificate100H8SmallCore.tags388_3, Erdos23Certificate100H8SmallCore.number388_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B388 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B388 Erdos23Certificate100H8SmallCore.tags388_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B388 Erdos23Certificate100H8SmallCore.tags388_3, Erdos23Certificate100H8SmallCore.number388_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B388 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B388 Erdos23Certificate100H8SmallCore.tags388_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B388 Erdos23Certificate100H8SmallCore.tags388_3, Erdos23Certificate100H8SmallCore.number388_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B388 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B388 symm Erdos23Certificate100H8SmallCore.tags388_4 Erdos23Certificate100H8SmallCore.tagsOK388_4, Erdos23Certificate100H8SmallCore.number388_4]
  rw [Erdos23Certificate100H8SmallCore.number388_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B388 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B388 Erdos23Certificate100H8SmallCore.tags388_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B388 Erdos23Certificate100H8SmallCore.tags388_4, Erdos23Certificate100H8SmallCore.number388_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B388 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B388 Erdos23Certificate100H8SmallCore.tags388_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B388 Erdos23Certificate100H8SmallCore.tags388_4, Erdos23Certificate100H8SmallCore.number388_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B388 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B388 Erdos23Certificate100H8SmallCore.tags388_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B388 Erdos23Certificate100H8SmallCore.tags388_4, Erdos23Certificate100H8SmallCore.number388_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B388 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B388 Erdos23Certificate100H8SmallCore.tags388_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B388 Erdos23Certificate100H8SmallCore.tags388_4, Erdos23Certificate100H8SmallCore.number388_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B388 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B388 Erdos23Certificate100H8SmallCore.tags388_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B388 Erdos23Certificate100H8SmallCore.tags388_4, Erdos23Certificate100H8SmallCore.number388_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B388 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B388 Erdos23Certificate100H8SmallCore.tags388_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B388 Erdos23Certificate100H8SmallCore.tags388_4, Erdos23Certificate100H8SmallCore.number388_11]
  rw [Erdos23Certificate100H8SmallCore.number388_12]
  rw [Erdos23Certificate100H8SmallCore.number388_13]
  rw [Erdos23Certificate100H8SmallCore.number388_14]
  rw [Erdos23Certificate100H8SmallCore.number388_15]
  rw [Erdos23Certificate100H8SmallCore.number388_16]
  rw [Erdos23Certificate100H8SmallCore.number388_17]
  rw [Erdos23Certificate100H8SmallCore.number388_18]
  rw [Erdos23Certificate100H8SmallCore.number388_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B388 source6, Erdos23Certificate100H8SmallCore.number388_52]
  decide +kernel

end Erdos23Certificate100H8Small
