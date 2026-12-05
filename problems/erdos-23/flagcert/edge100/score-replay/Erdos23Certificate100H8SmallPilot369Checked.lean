import Erdos23Certificate100H8SmallCorePilot369Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked369 : score (matrix 8 0x108a5b3) = (5361215266839470176577621027534895360) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B369 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B369 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B369 x y = Erdos23Certificate100H8SmallCore.B369 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B369 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags369_3, Erdos23Certificate100H8SmallCore.tagsOK369_3, Erdos23Certificate100H8SmallCore.valid369_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B369 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags369_4, Erdos23Certificate100H8SmallCore.tagsOK369_4, Erdos23Certificate100H8SmallCore.valid369_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B369 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags369_5, Erdos23Certificate100H8SmallCore.tagsOK369_5, Erdos23Certificate100H8SmallCore.valid369_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B369 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags369_6, Erdos23Certificate100H8SmallCore.tagsOK369_6, Erdos23Certificate100H8SmallCore.valid369_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B369 = (-153623276309276344223027431651820332800) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B369 = matrix 8 0x108a5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x108a5b3
      FlagHosts8.deletionWitnesses[369] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B369 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B369 Erdos23Certificate100H8SmallCore.tags369_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B369 Erdos23Certificate100H8SmallCore.tags369_3, Erdos23Certificate100H8SmallCore.number369_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B369 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B369 Erdos23Certificate100H8SmallCore.tags369_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B369 Erdos23Certificate100H8SmallCore.tags369_3, Erdos23Certificate100H8SmallCore.number369_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B369 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B369 Erdos23Certificate100H8SmallCore.tags369_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B369 Erdos23Certificate100H8SmallCore.tags369_3, Erdos23Certificate100H8SmallCore.number369_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B369 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B369 symm Erdos23Certificate100H8SmallCore.tags369_4 Erdos23Certificate100H8SmallCore.tagsOK369_4, Erdos23Certificate100H8SmallCore.number369_4]
  rw [Erdos23Certificate100H8SmallCore.number369_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B369 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B369 Erdos23Certificate100H8SmallCore.tags369_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B369 Erdos23Certificate100H8SmallCore.tags369_4, Erdos23Certificate100H8SmallCore.number369_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B369 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B369 Erdos23Certificate100H8SmallCore.tags369_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B369 Erdos23Certificate100H8SmallCore.tags369_4, Erdos23Certificate100H8SmallCore.number369_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B369 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B369 Erdos23Certificate100H8SmallCore.tags369_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B369 Erdos23Certificate100H8SmallCore.tags369_4, Erdos23Certificate100H8SmallCore.number369_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B369 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B369 Erdos23Certificate100H8SmallCore.tags369_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B369 Erdos23Certificate100H8SmallCore.tags369_4, Erdos23Certificate100H8SmallCore.number369_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B369 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B369 Erdos23Certificate100H8SmallCore.tags369_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B369 Erdos23Certificate100H8SmallCore.tags369_4, Erdos23Certificate100H8SmallCore.number369_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B369 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B369 Erdos23Certificate100H8SmallCore.tags369_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B369 Erdos23Certificate100H8SmallCore.tags369_4, Erdos23Certificate100H8SmallCore.number369_11]
  rw [Erdos23Certificate100H8SmallCore.number369_12]
  rw [Erdos23Certificate100H8SmallCore.number369_13]
  rw [Erdos23Certificate100H8SmallCore.number369_14]
  rw [Erdos23Certificate100H8SmallCore.number369_15]
  rw [Erdos23Certificate100H8SmallCore.number369_16]
  rw [Erdos23Certificate100H8SmallCore.number369_17]
  rw [Erdos23Certificate100H8SmallCore.number369_18]
  rw [Erdos23Certificate100H8SmallCore.number369_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B369 source6, Erdos23Certificate100H8SmallCore.number369_52]
  decide +kernel

end Erdos23Certificate100H8Small
