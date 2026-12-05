import Erdos23Certificate100H8SmallCorePilot361Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked361 : score (matrix 8 0x825b3) = (348891077290193242606175991547189754880) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B361 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B361 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B361 x y = Erdos23Certificate100H8SmallCore.B361 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B361 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags361_3, Erdos23Certificate100H8SmallCore.tagsOK361_3, Erdos23Certificate100H8SmallCore.valid361_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B361 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags361_4, Erdos23Certificate100H8SmallCore.tagsOK361_4, Erdos23Certificate100H8SmallCore.valid361_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B361 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags361_5, Erdos23Certificate100H8SmallCore.tagsOK361_5, Erdos23Certificate100H8SmallCore.valid361_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B361 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags361_6, Erdos23Certificate100H8SmallCore.tagsOK361_6, Erdos23Certificate100H8SmallCore.valid361_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B361 = (132824587316190619063888472611388083200) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B361 = matrix 8 0x825b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x825b3
      FlagHosts8.deletionWitnesses[361] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B361 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B361 Erdos23Certificate100H8SmallCore.tags361_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B361 Erdos23Certificate100H8SmallCore.tags361_3, Erdos23Certificate100H8SmallCore.number361_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B361 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B361 Erdos23Certificate100H8SmallCore.tags361_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B361 Erdos23Certificate100H8SmallCore.tags361_3, Erdos23Certificate100H8SmallCore.number361_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B361 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B361 Erdos23Certificate100H8SmallCore.tags361_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B361 Erdos23Certificate100H8SmallCore.tags361_3, Erdos23Certificate100H8SmallCore.number361_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B361 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B361 symm Erdos23Certificate100H8SmallCore.tags361_4 Erdos23Certificate100H8SmallCore.tagsOK361_4, Erdos23Certificate100H8SmallCore.number361_4]
  rw [Erdos23Certificate100H8SmallCore.number361_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B361 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B361 Erdos23Certificate100H8SmallCore.tags361_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B361 Erdos23Certificate100H8SmallCore.tags361_4, Erdos23Certificate100H8SmallCore.number361_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B361 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B361 Erdos23Certificate100H8SmallCore.tags361_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B361 Erdos23Certificate100H8SmallCore.tags361_4, Erdos23Certificate100H8SmallCore.number361_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B361 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B361 Erdos23Certificate100H8SmallCore.tags361_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B361 Erdos23Certificate100H8SmallCore.tags361_4, Erdos23Certificate100H8SmallCore.number361_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B361 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B361 Erdos23Certificate100H8SmallCore.tags361_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B361 Erdos23Certificate100H8SmallCore.tags361_4, Erdos23Certificate100H8SmallCore.number361_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B361 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B361 Erdos23Certificate100H8SmallCore.tags361_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B361 Erdos23Certificate100H8SmallCore.tags361_4, Erdos23Certificate100H8SmallCore.number361_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B361 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B361 Erdos23Certificate100H8SmallCore.tags361_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B361 Erdos23Certificate100H8SmallCore.tags361_4, Erdos23Certificate100H8SmallCore.number361_11]
  rw [Erdos23Certificate100H8SmallCore.number361_12]
  rw [Erdos23Certificate100H8SmallCore.number361_13]
  rw [Erdos23Certificate100H8SmallCore.number361_14]
  rw [Erdos23Certificate100H8SmallCore.number361_15]
  rw [Erdos23Certificate100H8SmallCore.number361_16]
  rw [Erdos23Certificate100H8SmallCore.number361_17]
  rw [Erdos23Certificate100H8SmallCore.number361_18]
  rw [Erdos23Certificate100H8SmallCore.number361_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B361 source6, Erdos23Certificate100H8SmallCore.number361_52]
  decide +kernel

end Erdos23Certificate100H8Small
