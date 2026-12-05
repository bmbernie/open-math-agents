import Erdos23Certificate100H8SmallCorePilot371Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked371 : score (matrix 8 0x408a5b3) = (-648692790330521445895126742979567744000) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B371 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B371 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B371 x y = Erdos23Certificate100H8SmallCore.B371 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B371 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags371_3, Erdos23Certificate100H8SmallCore.tagsOK371_3, Erdos23Certificate100H8SmallCore.valid371_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B371 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags371_4, Erdos23Certificate100H8SmallCore.tagsOK371_4, Erdos23Certificate100H8SmallCore.valid371_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B371 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags371_5, Erdos23Certificate100H8SmallCore.tagsOK371_5, Erdos23Certificate100H8SmallCore.valid371_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B371 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags371_6, Erdos23Certificate100H8SmallCore.tagsOK371_6, Erdos23Certificate100H8SmallCore.valid371_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B371 = (-399099340219518923530483997790954854400) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B371 = matrix 8 0x408a5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x408a5b3
      FlagHosts8.deletionWitnesses[371] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B371 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B371 Erdos23Certificate100H8SmallCore.tags371_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B371 Erdos23Certificate100H8SmallCore.tags371_3, Erdos23Certificate100H8SmallCore.number371_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B371 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B371 Erdos23Certificate100H8SmallCore.tags371_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B371 Erdos23Certificate100H8SmallCore.tags371_3, Erdos23Certificate100H8SmallCore.number371_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B371 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B371 Erdos23Certificate100H8SmallCore.tags371_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B371 Erdos23Certificate100H8SmallCore.tags371_3, Erdos23Certificate100H8SmallCore.number371_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B371 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B371 symm Erdos23Certificate100H8SmallCore.tags371_4 Erdos23Certificate100H8SmallCore.tagsOK371_4, Erdos23Certificate100H8SmallCore.number371_4]
  rw [Erdos23Certificate100H8SmallCore.number371_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B371 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B371 Erdos23Certificate100H8SmallCore.tags371_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B371 Erdos23Certificate100H8SmallCore.tags371_4, Erdos23Certificate100H8SmallCore.number371_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B371 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B371 Erdos23Certificate100H8SmallCore.tags371_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B371 Erdos23Certificate100H8SmallCore.tags371_4, Erdos23Certificate100H8SmallCore.number371_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B371 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B371 Erdos23Certificate100H8SmallCore.tags371_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B371 Erdos23Certificate100H8SmallCore.tags371_4, Erdos23Certificate100H8SmallCore.number371_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B371 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B371 Erdos23Certificate100H8SmallCore.tags371_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B371 Erdos23Certificate100H8SmallCore.tags371_4, Erdos23Certificate100H8SmallCore.number371_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B371 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B371 Erdos23Certificate100H8SmallCore.tags371_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B371 Erdos23Certificate100H8SmallCore.tags371_4, Erdos23Certificate100H8SmallCore.number371_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B371 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B371 Erdos23Certificate100H8SmallCore.tags371_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B371 Erdos23Certificate100H8SmallCore.tags371_4, Erdos23Certificate100H8SmallCore.number371_11]
  rw [Erdos23Certificate100H8SmallCore.number371_12]
  rw [Erdos23Certificate100H8SmallCore.number371_13]
  rw [Erdos23Certificate100H8SmallCore.number371_14]
  rw [Erdos23Certificate100H8SmallCore.number371_15]
  rw [Erdos23Certificate100H8SmallCore.number371_16]
  rw [Erdos23Certificate100H8SmallCore.number371_17]
  rw [Erdos23Certificate100H8SmallCore.number371_18]
  rw [Erdos23Certificate100H8SmallCore.number371_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B371 source6, Erdos23Certificate100H8SmallCore.number371_52]
  decide +kernel

end Erdos23Certificate100H8Small
