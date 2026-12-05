import Erdos23Certificate100H8SmallCorePilot362Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked362 : score (matrix 8 0x20825b3) = (228748183652874595509323520587011491840) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B362 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B362 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B362 x y = Erdos23Certificate100H8SmallCore.B362 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B362 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags362_3, Erdos23Certificate100H8SmallCore.tagsOK362_3, Erdos23Certificate100H8SmallCore.valid362_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B362 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags362_4, Erdos23Certificate100H8SmallCore.tagsOK362_4, Erdos23Certificate100H8SmallCore.valid362_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B362 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags362_5, Erdos23Certificate100H8SmallCore.tagsOK362_5, Erdos23Certificate100H8SmallCore.valid362_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B362 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags362_6, Erdos23Certificate100H8SmallCore.tagsOK362_6, Erdos23Certificate100H8SmallCore.valid362_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B362 = (-246369053104954689333795671699704166400) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B362 = matrix 8 0x20825b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x20825b3
      FlagHosts8.deletionWitnesses[362] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B362 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B362 Erdos23Certificate100H8SmallCore.tags362_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B362 Erdos23Certificate100H8SmallCore.tags362_3, Erdos23Certificate100H8SmallCore.number362_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B362 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B362 Erdos23Certificate100H8SmallCore.tags362_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B362 Erdos23Certificate100H8SmallCore.tags362_3, Erdos23Certificate100H8SmallCore.number362_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B362 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B362 Erdos23Certificate100H8SmallCore.tags362_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B362 Erdos23Certificate100H8SmallCore.tags362_3, Erdos23Certificate100H8SmallCore.number362_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B362 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B362 symm Erdos23Certificate100H8SmallCore.tags362_4 Erdos23Certificate100H8SmallCore.tagsOK362_4, Erdos23Certificate100H8SmallCore.number362_4]
  rw [Erdos23Certificate100H8SmallCore.number362_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B362 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B362 Erdos23Certificate100H8SmallCore.tags362_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B362 Erdos23Certificate100H8SmallCore.tags362_4, Erdos23Certificate100H8SmallCore.number362_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B362 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B362 Erdos23Certificate100H8SmallCore.tags362_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B362 Erdos23Certificate100H8SmallCore.tags362_4, Erdos23Certificate100H8SmallCore.number362_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B362 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B362 Erdos23Certificate100H8SmallCore.tags362_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B362 Erdos23Certificate100H8SmallCore.tags362_4, Erdos23Certificate100H8SmallCore.number362_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B362 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B362 Erdos23Certificate100H8SmallCore.tags362_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B362 Erdos23Certificate100H8SmallCore.tags362_4, Erdos23Certificate100H8SmallCore.number362_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B362 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B362 Erdos23Certificate100H8SmallCore.tags362_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B362 Erdos23Certificate100H8SmallCore.tags362_4, Erdos23Certificate100H8SmallCore.number362_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B362 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B362 Erdos23Certificate100H8SmallCore.tags362_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B362 Erdos23Certificate100H8SmallCore.tags362_4, Erdos23Certificate100H8SmallCore.number362_11]
  rw [Erdos23Certificate100H8SmallCore.number362_12]
  rw [Erdos23Certificate100H8SmallCore.number362_13]
  rw [Erdos23Certificate100H8SmallCore.number362_14]
  rw [Erdos23Certificate100H8SmallCore.number362_15]
  rw [Erdos23Certificate100H8SmallCore.number362_16]
  rw [Erdos23Certificate100H8SmallCore.number362_17]
  rw [Erdos23Certificate100H8SmallCore.number362_18]
  rw [Erdos23Certificate100H8SmallCore.number362_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B362 source6, Erdos23Certificate100H8SmallCore.number362_52]
  decide +kernel

end Erdos23Certificate100H8Small
