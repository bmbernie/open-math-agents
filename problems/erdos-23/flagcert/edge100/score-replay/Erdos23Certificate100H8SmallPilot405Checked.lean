import Erdos23Certificate100H8SmallCorePilot405Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked405 : score (matrix 8 0xcce5b3) = (1891295272574730707681072897919102977280) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B405 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B405 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B405 x y = Erdos23Certificate100H8SmallCore.B405 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B405 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags405_3, Erdos23Certificate100H8SmallCore.tagsOK405_3, Erdos23Certificate100H8SmallCore.valid405_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B405 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags405_4, Erdos23Certificate100H8SmallCore.tagsOK405_4, Erdos23Certificate100H8SmallCore.valid405_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B405 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags405_5, Erdos23Certificate100H8SmallCore.tagsOK405_5, Erdos23Certificate100H8SmallCore.valid405_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B405 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags405_6, Erdos23Certificate100H8SmallCore.tagsOK405_6, Erdos23Certificate100H8SmallCore.valid405_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B405 = (-80951825183988674699046746757245664000) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B405 = matrix 8 0xcce5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0xcce5b3
      FlagHosts8.deletionWitnesses[405] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B405 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B405 Erdos23Certificate100H8SmallCore.tags405_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B405 Erdos23Certificate100H8SmallCore.tags405_3, Erdos23Certificate100H8SmallCore.number405_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B405 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B405 Erdos23Certificate100H8SmallCore.tags405_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B405 Erdos23Certificate100H8SmallCore.tags405_3, Erdos23Certificate100H8SmallCore.number405_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B405 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B405 Erdos23Certificate100H8SmallCore.tags405_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B405 Erdos23Certificate100H8SmallCore.tags405_3, Erdos23Certificate100H8SmallCore.number405_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B405 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B405 symm Erdos23Certificate100H8SmallCore.tags405_4 Erdos23Certificate100H8SmallCore.tagsOK405_4, Erdos23Certificate100H8SmallCore.number405_4]
  rw [Erdos23Certificate100H8SmallCore.number405_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B405 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B405 Erdos23Certificate100H8SmallCore.tags405_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B405 Erdos23Certificate100H8SmallCore.tags405_4, Erdos23Certificate100H8SmallCore.number405_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B405 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B405 Erdos23Certificate100H8SmallCore.tags405_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B405 Erdos23Certificate100H8SmallCore.tags405_4, Erdos23Certificate100H8SmallCore.number405_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B405 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B405 Erdos23Certificate100H8SmallCore.tags405_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B405 Erdos23Certificate100H8SmallCore.tags405_4, Erdos23Certificate100H8SmallCore.number405_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B405 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B405 Erdos23Certificate100H8SmallCore.tags405_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B405 Erdos23Certificate100H8SmallCore.tags405_4, Erdos23Certificate100H8SmallCore.number405_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B405 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B405 Erdos23Certificate100H8SmallCore.tags405_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B405 Erdos23Certificate100H8SmallCore.tags405_4, Erdos23Certificate100H8SmallCore.number405_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B405 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B405 Erdos23Certificate100H8SmallCore.tags405_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B405 Erdos23Certificate100H8SmallCore.tags405_4, Erdos23Certificate100H8SmallCore.number405_11]
  rw [Erdos23Certificate100H8SmallCore.number405_12]
  rw [Erdos23Certificate100H8SmallCore.number405_13]
  rw [Erdos23Certificate100H8SmallCore.number405_14]
  rw [Erdos23Certificate100H8SmallCore.number405_15]
  rw [Erdos23Certificate100H8SmallCore.number405_16]
  rw [Erdos23Certificate100H8SmallCore.number405_17]
  rw [Erdos23Certificate100H8SmallCore.number405_18]
  rw [Erdos23Certificate100H8SmallCore.number405_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B405 source6, Erdos23Certificate100H8SmallCore.number405_52]
  decide +kernel

end Erdos23Certificate100H8Small
