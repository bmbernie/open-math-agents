import Erdos23Certificate100H8SmallCorePilot378Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked378 : score (matrix 8 0x21825b3) = (-279975878753637373982328039932706209280) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B378 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B378 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B378 x y = Erdos23Certificate100H8SmallCore.B378 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B378 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags378_3, Erdos23Certificate100H8SmallCore.tagsOK378_3, Erdos23Certificate100H8SmallCore.valid378_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B378 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags378_4, Erdos23Certificate100H8SmallCore.tagsOK378_4, Erdos23Certificate100H8SmallCore.valid378_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B378 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags378_5, Erdos23Certificate100H8SmallCore.tagsOK378_5, Erdos23Certificate100H8SmallCore.valid378_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B378 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags378_6, Erdos23Certificate100H8SmallCore.tagsOK378_6, Erdos23Certificate100H8SmallCore.valid378_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B378 = (-218544384669476617366914791077096896000) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B378 = matrix 8 0x21825b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x21825b3
      FlagHosts8.deletionWitnesses[378] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B378 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B378 Erdos23Certificate100H8SmallCore.tags378_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B378 Erdos23Certificate100H8SmallCore.tags378_3, Erdos23Certificate100H8SmallCore.number378_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B378 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B378 Erdos23Certificate100H8SmallCore.tags378_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B378 Erdos23Certificate100H8SmallCore.tags378_3, Erdos23Certificate100H8SmallCore.number378_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B378 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B378 Erdos23Certificate100H8SmallCore.tags378_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B378 Erdos23Certificate100H8SmallCore.tags378_3, Erdos23Certificate100H8SmallCore.number378_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B378 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B378 symm Erdos23Certificate100H8SmallCore.tags378_4 Erdos23Certificate100H8SmallCore.tagsOK378_4, Erdos23Certificate100H8SmallCore.number378_4]
  rw [Erdos23Certificate100H8SmallCore.number378_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B378 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B378 Erdos23Certificate100H8SmallCore.tags378_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B378 Erdos23Certificate100H8SmallCore.tags378_4, Erdos23Certificate100H8SmallCore.number378_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B378 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B378 Erdos23Certificate100H8SmallCore.tags378_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B378 Erdos23Certificate100H8SmallCore.tags378_4, Erdos23Certificate100H8SmallCore.number378_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B378 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B378 Erdos23Certificate100H8SmallCore.tags378_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B378 Erdos23Certificate100H8SmallCore.tags378_4, Erdos23Certificate100H8SmallCore.number378_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B378 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B378 Erdos23Certificate100H8SmallCore.tags378_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B378 Erdos23Certificate100H8SmallCore.tags378_4, Erdos23Certificate100H8SmallCore.number378_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B378 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B378 Erdos23Certificate100H8SmallCore.tags378_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B378 Erdos23Certificate100H8SmallCore.tags378_4, Erdos23Certificate100H8SmallCore.number378_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B378 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B378 Erdos23Certificate100H8SmallCore.tags378_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B378 Erdos23Certificate100H8SmallCore.tags378_4, Erdos23Certificate100H8SmallCore.number378_11]
  rw [Erdos23Certificate100H8SmallCore.number378_12]
  rw [Erdos23Certificate100H8SmallCore.number378_13]
  rw [Erdos23Certificate100H8SmallCore.number378_14]
  rw [Erdos23Certificate100H8SmallCore.number378_15]
  rw [Erdos23Certificate100H8SmallCore.number378_16]
  rw [Erdos23Certificate100H8SmallCore.number378_17]
  rw [Erdos23Certificate100H8SmallCore.number378_18]
  rw [Erdos23Certificate100H8SmallCore.number378_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B378 source6, Erdos23Certificate100H8SmallCore.number378_52]
  decide +kernel

end Erdos23Certificate100H8Small
