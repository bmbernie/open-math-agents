import Erdos23Certificate100H8SmallCorePilot385Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked385 : score (matrix 8 0x20e5b3) = (-190975948090383971398958827317512640000) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B385 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B385 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B385 x y = Erdos23Certificate100H8SmallCore.B385 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B385 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags385_3, Erdos23Certificate100H8SmallCore.tagsOK385_3, Erdos23Certificate100H8SmallCore.valid385_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B385 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags385_4, Erdos23Certificate100H8SmallCore.tagsOK385_4, Erdos23Certificate100H8SmallCore.valid385_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B385 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags385_5, Erdos23Certificate100H8SmallCore.tagsOK385_5, Erdos23Certificate100H8SmallCore.valid385_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B385 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags385_6, Erdos23Certificate100H8SmallCore.tagsOK385_6, Erdos23Certificate100H8SmallCore.valid385_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B385 = (-220182567791167606128564301948240934400) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B385 = matrix 8 0x20e5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x20e5b3
      FlagHosts8.deletionWitnesses[385] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B385 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B385 Erdos23Certificate100H8SmallCore.tags385_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B385 Erdos23Certificate100H8SmallCore.tags385_3, Erdos23Certificate100H8SmallCore.number385_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B385 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B385 Erdos23Certificate100H8SmallCore.tags385_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B385 Erdos23Certificate100H8SmallCore.tags385_3, Erdos23Certificate100H8SmallCore.number385_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B385 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B385 Erdos23Certificate100H8SmallCore.tags385_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B385 Erdos23Certificate100H8SmallCore.tags385_3, Erdos23Certificate100H8SmallCore.number385_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B385 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B385 symm Erdos23Certificate100H8SmallCore.tags385_4 Erdos23Certificate100H8SmallCore.tagsOK385_4, Erdos23Certificate100H8SmallCore.number385_4]
  rw [Erdos23Certificate100H8SmallCore.number385_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B385 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B385 Erdos23Certificate100H8SmallCore.tags385_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B385 Erdos23Certificate100H8SmallCore.tags385_4, Erdos23Certificate100H8SmallCore.number385_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B385 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B385 Erdos23Certificate100H8SmallCore.tags385_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B385 Erdos23Certificate100H8SmallCore.tags385_4, Erdos23Certificate100H8SmallCore.number385_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B385 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B385 Erdos23Certificate100H8SmallCore.tags385_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B385 Erdos23Certificate100H8SmallCore.tags385_4, Erdos23Certificate100H8SmallCore.number385_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B385 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B385 Erdos23Certificate100H8SmallCore.tags385_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B385 Erdos23Certificate100H8SmallCore.tags385_4, Erdos23Certificate100H8SmallCore.number385_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B385 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B385 Erdos23Certificate100H8SmallCore.tags385_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B385 Erdos23Certificate100H8SmallCore.tags385_4, Erdos23Certificate100H8SmallCore.number385_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B385 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B385 Erdos23Certificate100H8SmallCore.tags385_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B385 Erdos23Certificate100H8SmallCore.tags385_4, Erdos23Certificate100H8SmallCore.number385_11]
  rw [Erdos23Certificate100H8SmallCore.number385_12]
  rw [Erdos23Certificate100H8SmallCore.number385_13]
  rw [Erdos23Certificate100H8SmallCore.number385_14]
  rw [Erdos23Certificate100H8SmallCore.number385_15]
  rw [Erdos23Certificate100H8SmallCore.number385_16]
  rw [Erdos23Certificate100H8SmallCore.number385_17]
  rw [Erdos23Certificate100H8SmallCore.number385_18]
  rw [Erdos23Certificate100H8SmallCore.number385_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B385 source6, Erdos23Certificate100H8SmallCore.number385_52]
  decide +kernel

end Erdos23Certificate100H8Small
