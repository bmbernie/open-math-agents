import Erdos23Certificate100H8SmallCorePilot370Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked370 : score (matrix 8 0x308a5b3) = (-51290321010430932798992065761146150400) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B370 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B370 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B370 x y = Erdos23Certificate100H8SmallCore.B370 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B370 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags370_3, Erdos23Certificate100H8SmallCore.tagsOK370_3, Erdos23Certificate100H8SmallCore.valid370_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B370 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags370_4, Erdos23Certificate100H8SmallCore.tagsOK370_4, Erdos23Certificate100H8SmallCore.valid370_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B370 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags370_5, Erdos23Certificate100H8SmallCore.tagsOK370_5, Erdos23Certificate100H8SmallCore.valid370_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B370 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags370_6, Erdos23Certificate100H8SmallCore.tagsOK370_6, Erdos23Certificate100H8SmallCore.valid370_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B370 = (-270374597069466894869755837661858035200) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B370 = matrix 8 0x308a5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x308a5b3
      FlagHosts8.deletionWitnesses[370] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B370 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B370 Erdos23Certificate100H8SmallCore.tags370_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B370 Erdos23Certificate100H8SmallCore.tags370_3, Erdos23Certificate100H8SmallCore.number370_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B370 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B370 Erdos23Certificate100H8SmallCore.tags370_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B370 Erdos23Certificate100H8SmallCore.tags370_3, Erdos23Certificate100H8SmallCore.number370_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B370 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B370 Erdos23Certificate100H8SmallCore.tags370_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B370 Erdos23Certificate100H8SmallCore.tags370_3, Erdos23Certificate100H8SmallCore.number370_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B370 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B370 symm Erdos23Certificate100H8SmallCore.tags370_4 Erdos23Certificate100H8SmallCore.tagsOK370_4, Erdos23Certificate100H8SmallCore.number370_4]
  rw [Erdos23Certificate100H8SmallCore.number370_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B370 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B370 Erdos23Certificate100H8SmallCore.tags370_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B370 Erdos23Certificate100H8SmallCore.tags370_4, Erdos23Certificate100H8SmallCore.number370_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B370 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B370 Erdos23Certificate100H8SmallCore.tags370_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B370 Erdos23Certificate100H8SmallCore.tags370_4, Erdos23Certificate100H8SmallCore.number370_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B370 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B370 Erdos23Certificate100H8SmallCore.tags370_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B370 Erdos23Certificate100H8SmallCore.tags370_4, Erdos23Certificate100H8SmallCore.number370_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B370 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B370 Erdos23Certificate100H8SmallCore.tags370_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B370 Erdos23Certificate100H8SmallCore.tags370_4, Erdos23Certificate100H8SmallCore.number370_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B370 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B370 Erdos23Certificate100H8SmallCore.tags370_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B370 Erdos23Certificate100H8SmallCore.tags370_4, Erdos23Certificate100H8SmallCore.number370_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B370 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B370 Erdos23Certificate100H8SmallCore.tags370_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B370 Erdos23Certificate100H8SmallCore.tags370_4, Erdos23Certificate100H8SmallCore.number370_11]
  rw [Erdos23Certificate100H8SmallCore.number370_12]
  rw [Erdos23Certificate100H8SmallCore.number370_13]
  rw [Erdos23Certificate100H8SmallCore.number370_14]
  rw [Erdos23Certificate100H8SmallCore.number370_15]
  rw [Erdos23Certificate100H8SmallCore.number370_16]
  rw [Erdos23Certificate100H8SmallCore.number370_17]
  rw [Erdos23Certificate100H8SmallCore.number370_18]
  rw [Erdos23Certificate100H8SmallCore.number370_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B370 source6, Erdos23Certificate100H8SmallCore.number370_52]
  decide +kernel

end Erdos23Certificate100H8Small
