import Erdos23Certificate100H8SmallCorePilot381Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked381 : score (matrix 8 0x83825b3) = (356194344276082060992991483541212619520) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B381 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B381 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B381 x y = Erdos23Certificate100H8SmallCore.B381 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B381 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags381_3, Erdos23Certificate100H8SmallCore.tagsOK381_3, Erdos23Certificate100H8SmallCore.valid381_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B381 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags381_4, Erdos23Certificate100H8SmallCore.tagsOK381_4, Erdos23Certificate100H8SmallCore.valid381_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B381 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags381_5, Erdos23Certificate100H8SmallCore.tagsOK381_5, Erdos23Certificate100H8SmallCore.valid381_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B381 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags381_6, Erdos23Certificate100H8SmallCore.tagsOK381_6, Erdos23Certificate100H8SmallCore.valid381_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B381 = (329414156915086961433953794408886496000) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B381 = matrix 8 0x83825b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x83825b3
      FlagHosts8.deletionWitnesses[381] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B381 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B381 Erdos23Certificate100H8SmallCore.tags381_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B381 Erdos23Certificate100H8SmallCore.tags381_3, Erdos23Certificate100H8SmallCore.number381_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B381 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B381 Erdos23Certificate100H8SmallCore.tags381_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B381 Erdos23Certificate100H8SmallCore.tags381_3, Erdos23Certificate100H8SmallCore.number381_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B381 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B381 Erdos23Certificate100H8SmallCore.tags381_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B381 Erdos23Certificate100H8SmallCore.tags381_3, Erdos23Certificate100H8SmallCore.number381_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B381 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B381 symm Erdos23Certificate100H8SmallCore.tags381_4 Erdos23Certificate100H8SmallCore.tagsOK381_4, Erdos23Certificate100H8SmallCore.number381_4]
  rw [Erdos23Certificate100H8SmallCore.number381_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B381 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B381 Erdos23Certificate100H8SmallCore.tags381_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B381 Erdos23Certificate100H8SmallCore.tags381_4, Erdos23Certificate100H8SmallCore.number381_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B381 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B381 Erdos23Certificate100H8SmallCore.tags381_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B381 Erdos23Certificate100H8SmallCore.tags381_4, Erdos23Certificate100H8SmallCore.number381_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B381 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B381 Erdos23Certificate100H8SmallCore.tags381_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B381 Erdos23Certificate100H8SmallCore.tags381_4, Erdos23Certificate100H8SmallCore.number381_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B381 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B381 Erdos23Certificate100H8SmallCore.tags381_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B381 Erdos23Certificate100H8SmallCore.tags381_4, Erdos23Certificate100H8SmallCore.number381_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B381 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B381 Erdos23Certificate100H8SmallCore.tags381_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B381 Erdos23Certificate100H8SmallCore.tags381_4, Erdos23Certificate100H8SmallCore.number381_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B381 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B381 Erdos23Certificate100H8SmallCore.tags381_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B381 Erdos23Certificate100H8SmallCore.tags381_4, Erdos23Certificate100H8SmallCore.number381_11]
  rw [Erdos23Certificate100H8SmallCore.number381_12]
  rw [Erdos23Certificate100H8SmallCore.number381_13]
  rw [Erdos23Certificate100H8SmallCore.number381_14]
  rw [Erdos23Certificate100H8SmallCore.number381_15]
  rw [Erdos23Certificate100H8SmallCore.number381_16]
  rw [Erdos23Certificate100H8SmallCore.number381_17]
  rw [Erdos23Certificate100H8SmallCore.number381_18]
  rw [Erdos23Certificate100H8SmallCore.number381_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B381 source6, Erdos23Certificate100H8SmallCore.number381_52]
  decide +kernel

end Erdos23Certificate100H8Small
