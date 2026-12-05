import Erdos23Certificate100H8SmallCorePilot402Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked402 : score (matrix 8 0xce5b3) = (1795577122235585675178726884035933040640) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B402 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B402 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B402 x y = Erdos23Certificate100H8SmallCore.B402 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B402 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags402_3, Erdos23Certificate100H8SmallCore.tagsOK402_3, Erdos23Certificate100H8SmallCore.valid402_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B402 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags402_4, Erdos23Certificate100H8SmallCore.tagsOK402_4, Erdos23Certificate100H8SmallCore.valid402_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B402 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags402_5, Erdos23Certificate100H8SmallCore.tagsOK402_5, Erdos23Certificate100H8SmallCore.valid402_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B402 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags402_6, Erdos23Certificate100H8SmallCore.tagsOK402_6, Erdos23Certificate100H8SmallCore.valid402_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B402 = (923899049820615062844769854032402227200) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B402 = matrix 8 0xce5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0xce5b3
      FlagHosts8.deletionWitnesses[402] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B402 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B402 Erdos23Certificate100H8SmallCore.tags402_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B402 Erdos23Certificate100H8SmallCore.tags402_3, Erdos23Certificate100H8SmallCore.number402_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B402 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B402 Erdos23Certificate100H8SmallCore.tags402_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B402 Erdos23Certificate100H8SmallCore.tags402_3, Erdos23Certificate100H8SmallCore.number402_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B402 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B402 Erdos23Certificate100H8SmallCore.tags402_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B402 Erdos23Certificate100H8SmallCore.tags402_3, Erdos23Certificate100H8SmallCore.number402_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B402 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B402 symm Erdos23Certificate100H8SmallCore.tags402_4 Erdos23Certificate100H8SmallCore.tagsOK402_4, Erdos23Certificate100H8SmallCore.number402_4]
  rw [Erdos23Certificate100H8SmallCore.number402_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B402 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B402 Erdos23Certificate100H8SmallCore.tags402_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B402 Erdos23Certificate100H8SmallCore.tags402_4, Erdos23Certificate100H8SmallCore.number402_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B402 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B402 Erdos23Certificate100H8SmallCore.tags402_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B402 Erdos23Certificate100H8SmallCore.tags402_4, Erdos23Certificate100H8SmallCore.number402_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B402 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B402 Erdos23Certificate100H8SmallCore.tags402_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B402 Erdos23Certificate100H8SmallCore.tags402_4, Erdos23Certificate100H8SmallCore.number402_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B402 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B402 Erdos23Certificate100H8SmallCore.tags402_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B402 Erdos23Certificate100H8SmallCore.tags402_4, Erdos23Certificate100H8SmallCore.number402_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B402 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B402 Erdos23Certificate100H8SmallCore.tags402_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B402 Erdos23Certificate100H8SmallCore.tags402_4, Erdos23Certificate100H8SmallCore.number402_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B402 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B402 Erdos23Certificate100H8SmallCore.tags402_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B402 Erdos23Certificate100H8SmallCore.tags402_4, Erdos23Certificate100H8SmallCore.number402_11]
  rw [Erdos23Certificate100H8SmallCore.number402_12]
  rw [Erdos23Certificate100H8SmallCore.number402_13]
  rw [Erdos23Certificate100H8SmallCore.number402_14]
  rw [Erdos23Certificate100H8SmallCore.number402_15]
  rw [Erdos23Certificate100H8SmallCore.number402_16]
  rw [Erdos23Certificate100H8SmallCore.number402_17]
  rw [Erdos23Certificate100H8SmallCore.number402_18]
  rw [Erdos23Certificate100H8SmallCore.number402_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B402 source6, Erdos23Certificate100H8SmallCore.number402_52]
  decide +kernel

end Erdos23Certificate100H8Small
