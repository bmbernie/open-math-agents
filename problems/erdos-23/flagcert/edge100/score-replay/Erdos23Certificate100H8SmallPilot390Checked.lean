import Erdos23Certificate100H8SmallCorePilot390Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked390 : score (matrix 8 0x900e5b3) = (-1009841543336927652490505109684867252480) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B390 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B390 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B390 x y = Erdos23Certificate100H8SmallCore.B390 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B390 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags390_3, Erdos23Certificate100H8SmallCore.tagsOK390_3, Erdos23Certificate100H8SmallCore.valid390_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B390 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags390_4, Erdos23Certificate100H8SmallCore.tagsOK390_4, Erdos23Certificate100H8SmallCore.valid390_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B390 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags390_5, Erdos23Certificate100H8SmallCore.tagsOK390_5, Erdos23Certificate100H8SmallCore.valid390_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B390 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags390_6, Erdos23Certificate100H8SmallCore.tagsOK390_6, Erdos23Certificate100H8SmallCore.valid390_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B390 = (288603752341948131511432939255155244800) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B390 = matrix 8 0x900e5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x900e5b3
      FlagHosts8.deletionWitnesses[390] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B390 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B390 Erdos23Certificate100H8SmallCore.tags390_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B390 Erdos23Certificate100H8SmallCore.tags390_3, Erdos23Certificate100H8SmallCore.number390_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B390 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B390 Erdos23Certificate100H8SmallCore.tags390_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B390 Erdos23Certificate100H8SmallCore.tags390_3, Erdos23Certificate100H8SmallCore.number390_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B390 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B390 Erdos23Certificate100H8SmallCore.tags390_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B390 Erdos23Certificate100H8SmallCore.tags390_3, Erdos23Certificate100H8SmallCore.number390_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B390 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B390 symm Erdos23Certificate100H8SmallCore.tags390_4 Erdos23Certificate100H8SmallCore.tagsOK390_4, Erdos23Certificate100H8SmallCore.number390_4]
  rw [Erdos23Certificate100H8SmallCore.number390_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B390 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B390 Erdos23Certificate100H8SmallCore.tags390_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B390 Erdos23Certificate100H8SmallCore.tags390_4, Erdos23Certificate100H8SmallCore.number390_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B390 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B390 Erdos23Certificate100H8SmallCore.tags390_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B390 Erdos23Certificate100H8SmallCore.tags390_4, Erdos23Certificate100H8SmallCore.number390_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B390 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B390 Erdos23Certificate100H8SmallCore.tags390_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B390 Erdos23Certificate100H8SmallCore.tags390_4, Erdos23Certificate100H8SmallCore.number390_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B390 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B390 Erdos23Certificate100H8SmallCore.tags390_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B390 Erdos23Certificate100H8SmallCore.tags390_4, Erdos23Certificate100H8SmallCore.number390_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B390 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B390 Erdos23Certificate100H8SmallCore.tags390_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B390 Erdos23Certificate100H8SmallCore.tags390_4, Erdos23Certificate100H8SmallCore.number390_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B390 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B390 Erdos23Certificate100H8SmallCore.tags390_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B390 Erdos23Certificate100H8SmallCore.tags390_4, Erdos23Certificate100H8SmallCore.number390_11]
  rw [Erdos23Certificate100H8SmallCore.number390_12]
  rw [Erdos23Certificate100H8SmallCore.number390_13]
  rw [Erdos23Certificate100H8SmallCore.number390_14]
  rw [Erdos23Certificate100H8SmallCore.number390_15]
  rw [Erdos23Certificate100H8SmallCore.number390_16]
  rw [Erdos23Certificate100H8SmallCore.number390_17]
  rw [Erdos23Certificate100H8SmallCore.number390_18]
  rw [Erdos23Certificate100H8SmallCore.number390_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B390 source6, Erdos23Certificate100H8SmallCore.number390_52]
  decide +kernel

end Erdos23Certificate100H8Small
