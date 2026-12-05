import Erdos23Certificate100H8SmallCorePilot360Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked360 : score (matrix 8 0x800a5b3) = (-626171332957026464113906315924470147840) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B360 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B360 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B360 x y = Erdos23Certificate100H8SmallCore.B360 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B360 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags360_3, Erdos23Certificate100H8SmallCore.tagsOK360_3, Erdos23Certificate100H8SmallCore.valid360_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B360 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags360_4, Erdos23Certificate100H8SmallCore.tagsOK360_4, Erdos23Certificate100H8SmallCore.valid360_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B360 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags360_5, Erdos23Certificate100H8SmallCore.tagsOK360_5, Erdos23Certificate100H8SmallCore.valid360_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B360 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags360_6, Erdos23Certificate100H8SmallCore.tagsOK360_6, Erdos23Certificate100H8SmallCore.valid360_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B360 = (-165376835208133142051190969613198483200) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B360 = matrix 8 0x800a5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x800a5b3
      FlagHosts8.deletionWitnesses[360] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B360 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B360 Erdos23Certificate100H8SmallCore.tags360_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B360 Erdos23Certificate100H8SmallCore.tags360_3, Erdos23Certificate100H8SmallCore.number360_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B360 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B360 Erdos23Certificate100H8SmallCore.tags360_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B360 Erdos23Certificate100H8SmallCore.tags360_3, Erdos23Certificate100H8SmallCore.number360_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B360 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B360 Erdos23Certificate100H8SmallCore.tags360_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B360 Erdos23Certificate100H8SmallCore.tags360_3, Erdos23Certificate100H8SmallCore.number360_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B360 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B360 symm Erdos23Certificate100H8SmallCore.tags360_4 Erdos23Certificate100H8SmallCore.tagsOK360_4, Erdos23Certificate100H8SmallCore.number360_4]
  rw [Erdos23Certificate100H8SmallCore.number360_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B360 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B360 Erdos23Certificate100H8SmallCore.tags360_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B360 Erdos23Certificate100H8SmallCore.tags360_4, Erdos23Certificate100H8SmallCore.number360_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B360 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B360 Erdos23Certificate100H8SmallCore.tags360_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B360 Erdos23Certificate100H8SmallCore.tags360_4, Erdos23Certificate100H8SmallCore.number360_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B360 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B360 Erdos23Certificate100H8SmallCore.tags360_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B360 Erdos23Certificate100H8SmallCore.tags360_4, Erdos23Certificate100H8SmallCore.number360_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B360 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B360 Erdos23Certificate100H8SmallCore.tags360_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B360 Erdos23Certificate100H8SmallCore.tags360_4, Erdos23Certificate100H8SmallCore.number360_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B360 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B360 Erdos23Certificate100H8SmallCore.tags360_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B360 Erdos23Certificate100H8SmallCore.tags360_4, Erdos23Certificate100H8SmallCore.number360_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B360 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B360 Erdos23Certificate100H8SmallCore.tags360_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B360 Erdos23Certificate100H8SmallCore.tags360_4, Erdos23Certificate100H8SmallCore.number360_11]
  rw [Erdos23Certificate100H8SmallCore.number360_12]
  rw [Erdos23Certificate100H8SmallCore.number360_13]
  rw [Erdos23Certificate100H8SmallCore.number360_14]
  rw [Erdos23Certificate100H8SmallCore.number360_15]
  rw [Erdos23Certificate100H8SmallCore.number360_16]
  rw [Erdos23Certificate100H8SmallCore.number360_17]
  rw [Erdos23Certificate100H8SmallCore.number360_18]
  rw [Erdos23Certificate100H8SmallCore.number360_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B360 source6, Erdos23Certificate100H8SmallCore.number360_52]
  decide +kernel

end Erdos23Certificate100H8Small
