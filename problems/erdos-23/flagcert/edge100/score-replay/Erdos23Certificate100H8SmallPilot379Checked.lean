import Erdos23Certificate100H8SmallCorePilot379Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked379 : score (matrix 8 0x61825b3) = (-3944547443511974808338685808751229150720) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B379 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B379 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B379 x y = Erdos23Certificate100H8SmallCore.B379 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B379 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags379_3, Erdos23Certificate100H8SmallCore.tagsOK379_3, Erdos23Certificate100H8SmallCore.valid379_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B379 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags379_4, Erdos23Certificate100H8SmallCore.tagsOK379_4, Erdos23Certificate100H8SmallCore.valid379_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B379 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags379_5, Erdos23Certificate100H8SmallCore.tagsOK379_5, Erdos23Certificate100H8SmallCore.valid379_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B379 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags379_6, Erdos23Certificate100H8SmallCore.tagsOK379_6, Erdos23Certificate100H8SmallCore.valid379_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B379 = (-101403680234527363287690908818639603200) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B379 = matrix 8 0x61825b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x61825b3
      FlagHosts8.deletionWitnesses[379] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B379 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B379 Erdos23Certificate100H8SmallCore.tags379_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B379 Erdos23Certificate100H8SmallCore.tags379_3, Erdos23Certificate100H8SmallCore.number379_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B379 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B379 Erdos23Certificate100H8SmallCore.tags379_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B379 Erdos23Certificate100H8SmallCore.tags379_3, Erdos23Certificate100H8SmallCore.number379_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B379 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B379 Erdos23Certificate100H8SmallCore.tags379_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B379 Erdos23Certificate100H8SmallCore.tags379_3, Erdos23Certificate100H8SmallCore.number379_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B379 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B379 symm Erdos23Certificate100H8SmallCore.tags379_4 Erdos23Certificate100H8SmallCore.tagsOK379_4, Erdos23Certificate100H8SmallCore.number379_4]
  rw [Erdos23Certificate100H8SmallCore.number379_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B379 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B379 Erdos23Certificate100H8SmallCore.tags379_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B379 Erdos23Certificate100H8SmallCore.tags379_4, Erdos23Certificate100H8SmallCore.number379_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B379 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B379 Erdos23Certificate100H8SmallCore.tags379_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B379 Erdos23Certificate100H8SmallCore.tags379_4, Erdos23Certificate100H8SmallCore.number379_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B379 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B379 Erdos23Certificate100H8SmallCore.tags379_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B379 Erdos23Certificate100H8SmallCore.tags379_4, Erdos23Certificate100H8SmallCore.number379_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B379 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B379 Erdos23Certificate100H8SmallCore.tags379_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B379 Erdos23Certificate100H8SmallCore.tags379_4, Erdos23Certificate100H8SmallCore.number379_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B379 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B379 Erdos23Certificate100H8SmallCore.tags379_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B379 Erdos23Certificate100H8SmallCore.tags379_4, Erdos23Certificate100H8SmallCore.number379_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B379 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B379 Erdos23Certificate100H8SmallCore.tags379_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B379 Erdos23Certificate100H8SmallCore.tags379_4, Erdos23Certificate100H8SmallCore.number379_11]
  rw [Erdos23Certificate100H8SmallCore.number379_12]
  rw [Erdos23Certificate100H8SmallCore.number379_13]
  rw [Erdos23Certificate100H8SmallCore.number379_14]
  rw [Erdos23Certificate100H8SmallCore.number379_15]
  rw [Erdos23Certificate100H8SmallCore.number379_16]
  rw [Erdos23Certificate100H8SmallCore.number379_17]
  rw [Erdos23Certificate100H8SmallCore.number379_18]
  rw [Erdos23Certificate100H8SmallCore.number379_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B379 source6, Erdos23Certificate100H8SmallCore.number379_52]
  decide +kernel

end Erdos23Certificate100H8Small
