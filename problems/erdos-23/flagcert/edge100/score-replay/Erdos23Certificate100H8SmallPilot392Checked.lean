import Erdos23Certificate100H8SmallCorePilot392Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked392 : score (matrix 8 0x2365b3) = (509768349975245504779609045175497658880) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B392 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B392 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B392 x y = Erdos23Certificate100H8SmallCore.B392 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B392 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags392_3, Erdos23Certificate100H8SmallCore.tagsOK392_3, Erdos23Certificate100H8SmallCore.valid392_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B392 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags392_4, Erdos23Certificate100H8SmallCore.tagsOK392_4, Erdos23Certificate100H8SmallCore.valid392_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B392 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags392_5, Erdos23Certificate100H8SmallCore.tagsOK392_5, Erdos23Certificate100H8SmallCore.valid392_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B392 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags392_6, Erdos23Certificate100H8SmallCore.tagsOK392_6, Erdos23Certificate100H8SmallCore.valid392_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B392 = (-336001096251085265188707215097177638400) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B392 = matrix 8 0x2365b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x2365b3
      FlagHosts8.deletionWitnesses[392] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B392 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B392 Erdos23Certificate100H8SmallCore.tags392_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B392 Erdos23Certificate100H8SmallCore.tags392_3, Erdos23Certificate100H8SmallCore.number392_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B392 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B392 Erdos23Certificate100H8SmallCore.tags392_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B392 Erdos23Certificate100H8SmallCore.tags392_3, Erdos23Certificate100H8SmallCore.number392_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B392 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B392 Erdos23Certificate100H8SmallCore.tags392_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B392 Erdos23Certificate100H8SmallCore.tags392_3, Erdos23Certificate100H8SmallCore.number392_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B392 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B392 symm Erdos23Certificate100H8SmallCore.tags392_4 Erdos23Certificate100H8SmallCore.tagsOK392_4, Erdos23Certificate100H8SmallCore.number392_4]
  rw [Erdos23Certificate100H8SmallCore.number392_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B392 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B392 Erdos23Certificate100H8SmallCore.tags392_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B392 Erdos23Certificate100H8SmallCore.tags392_4, Erdos23Certificate100H8SmallCore.number392_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B392 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B392 Erdos23Certificate100H8SmallCore.tags392_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B392 Erdos23Certificate100H8SmallCore.tags392_4, Erdos23Certificate100H8SmallCore.number392_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B392 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B392 Erdos23Certificate100H8SmallCore.tags392_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B392 Erdos23Certificate100H8SmallCore.tags392_4, Erdos23Certificate100H8SmallCore.number392_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B392 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B392 Erdos23Certificate100H8SmallCore.tags392_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B392 Erdos23Certificate100H8SmallCore.tags392_4, Erdos23Certificate100H8SmallCore.number392_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B392 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B392 Erdos23Certificate100H8SmallCore.tags392_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B392 Erdos23Certificate100H8SmallCore.tags392_4, Erdos23Certificate100H8SmallCore.number392_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B392 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B392 Erdos23Certificate100H8SmallCore.tags392_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B392 Erdos23Certificate100H8SmallCore.tags392_4, Erdos23Certificate100H8SmallCore.number392_11]
  rw [Erdos23Certificate100H8SmallCore.number392_12]
  rw [Erdos23Certificate100H8SmallCore.number392_13]
  rw [Erdos23Certificate100H8SmallCore.number392_14]
  rw [Erdos23Certificate100H8SmallCore.number392_15]
  rw [Erdos23Certificate100H8SmallCore.number392_16]
  rw [Erdos23Certificate100H8SmallCore.number392_17]
  rw [Erdos23Certificate100H8SmallCore.number392_18]
  rw [Erdos23Certificate100H8SmallCore.number392_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B392 source6, Erdos23Certificate100H8SmallCore.number392_52]
  decide +kernel

end Erdos23Certificate100H8Small
