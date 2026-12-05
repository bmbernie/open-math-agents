import Erdos23Certificate100H8SmallCorePilot395Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked395 : score (matrix 8 0x12365b3) = (155043251879626109895797622252489914880) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B395 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B395 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B395 x y = Erdos23Certificate100H8SmallCore.B395 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B395 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags395_3, Erdos23Certificate100H8SmallCore.tagsOK395_3, Erdos23Certificate100H8SmallCore.valid395_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B395 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags395_4, Erdos23Certificate100H8SmallCore.tagsOK395_4, Erdos23Certificate100H8SmallCore.valid395_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B395 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags395_5, Erdos23Certificate100H8SmallCore.tagsOK395_5, Erdos23Certificate100H8SmallCore.valid395_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B395 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags395_6, Erdos23Certificate100H8SmallCore.tagsOK395_6, Erdos23Certificate100H8SmallCore.valid395_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B395 = (-108735946015965127031148827700104640000) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B395 = matrix 8 0x12365b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x12365b3
      FlagHosts8.deletionWitnesses[395] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B395 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B395 Erdos23Certificate100H8SmallCore.tags395_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B395 Erdos23Certificate100H8SmallCore.tags395_3, Erdos23Certificate100H8SmallCore.number395_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B395 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B395 Erdos23Certificate100H8SmallCore.tags395_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B395 Erdos23Certificate100H8SmallCore.tags395_3, Erdos23Certificate100H8SmallCore.number395_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B395 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B395 Erdos23Certificate100H8SmallCore.tags395_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B395 Erdos23Certificate100H8SmallCore.tags395_3, Erdos23Certificate100H8SmallCore.number395_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B395 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B395 symm Erdos23Certificate100H8SmallCore.tags395_4 Erdos23Certificate100H8SmallCore.tagsOK395_4, Erdos23Certificate100H8SmallCore.number395_4]
  rw [Erdos23Certificate100H8SmallCore.number395_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B395 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B395 Erdos23Certificate100H8SmallCore.tags395_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B395 Erdos23Certificate100H8SmallCore.tags395_4, Erdos23Certificate100H8SmallCore.number395_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B395 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B395 Erdos23Certificate100H8SmallCore.tags395_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B395 Erdos23Certificate100H8SmallCore.tags395_4, Erdos23Certificate100H8SmallCore.number395_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B395 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B395 Erdos23Certificate100H8SmallCore.tags395_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B395 Erdos23Certificate100H8SmallCore.tags395_4, Erdos23Certificate100H8SmallCore.number395_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B395 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B395 Erdos23Certificate100H8SmallCore.tags395_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B395 Erdos23Certificate100H8SmallCore.tags395_4, Erdos23Certificate100H8SmallCore.number395_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B395 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B395 Erdos23Certificate100H8SmallCore.tags395_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B395 Erdos23Certificate100H8SmallCore.tags395_4, Erdos23Certificate100H8SmallCore.number395_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B395 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B395 Erdos23Certificate100H8SmallCore.tags395_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B395 Erdos23Certificate100H8SmallCore.tags395_4, Erdos23Certificate100H8SmallCore.number395_11]
  rw [Erdos23Certificate100H8SmallCore.number395_12]
  rw [Erdos23Certificate100H8SmallCore.number395_13]
  rw [Erdos23Certificate100H8SmallCore.number395_14]
  rw [Erdos23Certificate100H8SmallCore.number395_15]
  rw [Erdos23Certificate100H8SmallCore.number395_16]
  rw [Erdos23Certificate100H8SmallCore.number395_17]
  rw [Erdos23Certificate100H8SmallCore.number395_18]
  rw [Erdos23Certificate100H8SmallCore.number395_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B395 source6, Erdos23Certificate100H8SmallCore.number395_52]
  decide +kernel

end Erdos23Certificate100H8Small
