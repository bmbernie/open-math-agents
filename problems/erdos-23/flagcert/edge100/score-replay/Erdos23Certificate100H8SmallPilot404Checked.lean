import Erdos23Certificate100H8SmallCorePilot404Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked404 : score (matrix 8 0x4ce5b3) = (592877549279837359235416460123800535040) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B404 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B404 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B404 x y = Erdos23Certificate100H8SmallCore.B404 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B404 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags404_3, Erdos23Certificate100H8SmallCore.tagsOK404_3, Erdos23Certificate100H8SmallCore.valid404_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B404 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags404_4, Erdos23Certificate100H8SmallCore.tagsOK404_4, Erdos23Certificate100H8SmallCore.valid404_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B404 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags404_5, Erdos23Certificate100H8SmallCore.tagsOK404_5, Erdos23Certificate100H8SmallCore.valid404_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B404 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags404_6, Erdos23Certificate100H8SmallCore.tagsOK404_6, Erdos23Certificate100H8SmallCore.valid404_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B404 = (-62828520966054736433616012694428672000) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B404 = matrix 8 0x4ce5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x4ce5b3
      FlagHosts8.deletionWitnesses[404] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B404 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B404 Erdos23Certificate100H8SmallCore.tags404_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B404 Erdos23Certificate100H8SmallCore.tags404_3, Erdos23Certificate100H8SmallCore.number404_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B404 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B404 Erdos23Certificate100H8SmallCore.tags404_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B404 Erdos23Certificate100H8SmallCore.tags404_3, Erdos23Certificate100H8SmallCore.number404_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B404 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B404 Erdos23Certificate100H8SmallCore.tags404_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B404 Erdos23Certificate100H8SmallCore.tags404_3, Erdos23Certificate100H8SmallCore.number404_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B404 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B404 symm Erdos23Certificate100H8SmallCore.tags404_4 Erdos23Certificate100H8SmallCore.tagsOK404_4, Erdos23Certificate100H8SmallCore.number404_4]
  rw [Erdos23Certificate100H8SmallCore.number404_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B404 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B404 Erdos23Certificate100H8SmallCore.tags404_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B404 Erdos23Certificate100H8SmallCore.tags404_4, Erdos23Certificate100H8SmallCore.number404_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B404 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B404 Erdos23Certificate100H8SmallCore.tags404_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B404 Erdos23Certificate100H8SmallCore.tags404_4, Erdos23Certificate100H8SmallCore.number404_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B404 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B404 Erdos23Certificate100H8SmallCore.tags404_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B404 Erdos23Certificate100H8SmallCore.tags404_4, Erdos23Certificate100H8SmallCore.number404_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B404 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B404 Erdos23Certificate100H8SmallCore.tags404_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B404 Erdos23Certificate100H8SmallCore.tags404_4, Erdos23Certificate100H8SmallCore.number404_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B404 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B404 Erdos23Certificate100H8SmallCore.tags404_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B404 Erdos23Certificate100H8SmallCore.tags404_4, Erdos23Certificate100H8SmallCore.number404_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B404 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B404 Erdos23Certificate100H8SmallCore.tags404_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B404 Erdos23Certificate100H8SmallCore.tags404_4, Erdos23Certificate100H8SmallCore.number404_11]
  rw [Erdos23Certificate100H8SmallCore.number404_12]
  rw [Erdos23Certificate100H8SmallCore.number404_13]
  rw [Erdos23Certificate100H8SmallCore.number404_14]
  rw [Erdos23Certificate100H8SmallCore.number404_15]
  rw [Erdos23Certificate100H8SmallCore.number404_16]
  rw [Erdos23Certificate100H8SmallCore.number404_17]
  rw [Erdos23Certificate100H8SmallCore.number404_18]
  rw [Erdos23Certificate100H8SmallCore.number404_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B404 source6, Erdos23Certificate100H8SmallCore.number404_52]
  decide +kernel

end Erdos23Certificate100H8Small
