import Erdos23Certificate100H8SmallCorePilot363Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked363 : score (matrix 8 0x40825b3) = (-2407376976463399383277628402450989002240) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B363 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B363 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B363 x y = Erdos23Certificate100H8SmallCore.B363 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B363 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags363_3, Erdos23Certificate100H8SmallCore.tagsOK363_3, Erdos23Certificate100H8SmallCore.valid363_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B363 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags363_4, Erdos23Certificate100H8SmallCore.tagsOK363_4, Erdos23Certificate100H8SmallCore.valid363_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B363 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags363_5, Erdos23Certificate100H8SmallCore.tagsOK363_5, Erdos23Certificate100H8SmallCore.valid363_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B363 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags363_6, Erdos23Certificate100H8SmallCore.tagsOK363_6, Erdos23Certificate100H8SmallCore.valid363_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B363 = (-527690906502464550247537291984920153600) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B363 = matrix 8 0x40825b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x40825b3
      FlagHosts8.deletionWitnesses[363] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B363 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B363 Erdos23Certificate100H8SmallCore.tags363_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B363 Erdos23Certificate100H8SmallCore.tags363_3, Erdos23Certificate100H8SmallCore.number363_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B363 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B363 Erdos23Certificate100H8SmallCore.tags363_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B363 Erdos23Certificate100H8SmallCore.tags363_3, Erdos23Certificate100H8SmallCore.number363_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B363 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B363 Erdos23Certificate100H8SmallCore.tags363_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B363 Erdos23Certificate100H8SmallCore.tags363_3, Erdos23Certificate100H8SmallCore.number363_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B363 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B363 symm Erdos23Certificate100H8SmallCore.tags363_4 Erdos23Certificate100H8SmallCore.tagsOK363_4, Erdos23Certificate100H8SmallCore.number363_4]
  rw [Erdos23Certificate100H8SmallCore.number363_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B363 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B363 Erdos23Certificate100H8SmallCore.tags363_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B363 Erdos23Certificate100H8SmallCore.tags363_4, Erdos23Certificate100H8SmallCore.number363_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B363 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B363 Erdos23Certificate100H8SmallCore.tags363_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B363 Erdos23Certificate100H8SmallCore.tags363_4, Erdos23Certificate100H8SmallCore.number363_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B363 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B363 Erdos23Certificate100H8SmallCore.tags363_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B363 Erdos23Certificate100H8SmallCore.tags363_4, Erdos23Certificate100H8SmallCore.number363_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B363 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B363 Erdos23Certificate100H8SmallCore.tags363_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B363 Erdos23Certificate100H8SmallCore.tags363_4, Erdos23Certificate100H8SmallCore.number363_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B363 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B363 Erdos23Certificate100H8SmallCore.tags363_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B363 Erdos23Certificate100H8SmallCore.tags363_4, Erdos23Certificate100H8SmallCore.number363_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B363 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B363 Erdos23Certificate100H8SmallCore.tags363_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B363 Erdos23Certificate100H8SmallCore.tags363_4, Erdos23Certificate100H8SmallCore.number363_11]
  rw [Erdos23Certificate100H8SmallCore.number363_12]
  rw [Erdos23Certificate100H8SmallCore.number363_13]
  rw [Erdos23Certificate100H8SmallCore.number363_14]
  rw [Erdos23Certificate100H8SmallCore.number363_15]
  rw [Erdos23Certificate100H8SmallCore.number363_16]
  rw [Erdos23Certificate100H8SmallCore.number363_17]
  rw [Erdos23Certificate100H8SmallCore.number363_18]
  rw [Erdos23Certificate100H8SmallCore.number363_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B363 source6, Erdos23Certificate100H8SmallCore.number363_52]
  decide +kernel

end Erdos23Certificate100H8Small
