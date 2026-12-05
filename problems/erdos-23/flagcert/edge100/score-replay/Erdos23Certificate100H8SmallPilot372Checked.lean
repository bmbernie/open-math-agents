import Erdos23Certificate100H8SmallCorePilot372Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked372 : score (matrix 8 0x448a5b3) = (-284150390332881560592799097787616404480) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B372 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B372 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B372 x y = Erdos23Certificate100H8SmallCore.B372 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B372 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags372_3, Erdos23Certificate100H8SmallCore.tagsOK372_3, Erdos23Certificate100H8SmallCore.valid372_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B372 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags372_4, Erdos23Certificate100H8SmallCore.tagsOK372_4, Erdos23Certificate100H8SmallCore.valid372_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B372 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags372_5, Erdos23Certificate100H8SmallCore.tagsOK372_5, Erdos23Certificate100H8SmallCore.valid372_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B372 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags372_6, Erdos23Certificate100H8SmallCore.tagsOK372_6, Erdos23Certificate100H8SmallCore.valid372_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B372 = (-273162603764841328326144330747719654400) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B372 = matrix 8 0x448a5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x448a5b3
      FlagHosts8.deletionWitnesses[372] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B372 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B372 Erdos23Certificate100H8SmallCore.tags372_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B372 Erdos23Certificate100H8SmallCore.tags372_3, Erdos23Certificate100H8SmallCore.number372_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B372 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B372 Erdos23Certificate100H8SmallCore.tags372_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B372 Erdos23Certificate100H8SmallCore.tags372_3, Erdos23Certificate100H8SmallCore.number372_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B372 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B372 Erdos23Certificate100H8SmallCore.tags372_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B372 Erdos23Certificate100H8SmallCore.tags372_3, Erdos23Certificate100H8SmallCore.number372_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B372 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B372 symm Erdos23Certificate100H8SmallCore.tags372_4 Erdos23Certificate100H8SmallCore.tagsOK372_4, Erdos23Certificate100H8SmallCore.number372_4]
  rw [Erdos23Certificate100H8SmallCore.number372_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B372 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B372 Erdos23Certificate100H8SmallCore.tags372_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B372 Erdos23Certificate100H8SmallCore.tags372_4, Erdos23Certificate100H8SmallCore.number372_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B372 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B372 Erdos23Certificate100H8SmallCore.tags372_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B372 Erdos23Certificate100H8SmallCore.tags372_4, Erdos23Certificate100H8SmallCore.number372_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B372 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B372 Erdos23Certificate100H8SmallCore.tags372_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B372 Erdos23Certificate100H8SmallCore.tags372_4, Erdos23Certificate100H8SmallCore.number372_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B372 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B372 Erdos23Certificate100H8SmallCore.tags372_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B372 Erdos23Certificate100H8SmallCore.tags372_4, Erdos23Certificate100H8SmallCore.number372_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B372 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B372 Erdos23Certificate100H8SmallCore.tags372_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B372 Erdos23Certificate100H8SmallCore.tags372_4, Erdos23Certificate100H8SmallCore.number372_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B372 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B372 Erdos23Certificate100H8SmallCore.tags372_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B372 Erdos23Certificate100H8SmallCore.tags372_4, Erdos23Certificate100H8SmallCore.number372_11]
  rw [Erdos23Certificate100H8SmallCore.number372_12]
  rw [Erdos23Certificate100H8SmallCore.number372_13]
  rw [Erdos23Certificate100H8SmallCore.number372_14]
  rw [Erdos23Certificate100H8SmallCore.number372_15]
  rw [Erdos23Certificate100H8SmallCore.number372_16]
  rw [Erdos23Certificate100H8SmallCore.number372_17]
  rw [Erdos23Certificate100H8SmallCore.number372_18]
  rw [Erdos23Certificate100H8SmallCore.number372_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B372 source6, Erdos23Certificate100H8SmallCore.number372_52]
  decide +kernel

end Erdos23Certificate100H8Small
