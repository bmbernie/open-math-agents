import Erdos23Certificate100H8SmallCorePilot367Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked367 : score (matrix 8 0x28a5b3) = (226897829371404838352511557239028808960) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B367 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B367 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B367 x y = Erdos23Certificate100H8SmallCore.B367 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B367 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags367_3, Erdos23Certificate100H8SmallCore.tagsOK367_3, Erdos23Certificate100H8SmallCore.valid367_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B367 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags367_4, Erdos23Certificate100H8SmallCore.tagsOK367_4, Erdos23Certificate100H8SmallCore.valid367_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B367 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags367_5, Erdos23Certificate100H8SmallCore.tagsOK367_5, Erdos23Certificate100H8SmallCore.valid367_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B367 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags367_6, Erdos23Certificate100H8SmallCore.tagsOK367_6, Erdos23Certificate100H8SmallCore.valid367_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B367 = (277329922008828747839731800862791609600) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B367 = matrix 8 0x28a5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x28a5b3
      FlagHosts8.deletionWitnesses[367] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B367 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B367 Erdos23Certificate100H8SmallCore.tags367_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B367 Erdos23Certificate100H8SmallCore.tags367_3, Erdos23Certificate100H8SmallCore.number367_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B367 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B367 Erdos23Certificate100H8SmallCore.tags367_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B367 Erdos23Certificate100H8SmallCore.tags367_3, Erdos23Certificate100H8SmallCore.number367_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B367 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B367 Erdos23Certificate100H8SmallCore.tags367_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B367 Erdos23Certificate100H8SmallCore.tags367_3, Erdos23Certificate100H8SmallCore.number367_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B367 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B367 symm Erdos23Certificate100H8SmallCore.tags367_4 Erdos23Certificate100H8SmallCore.tagsOK367_4, Erdos23Certificate100H8SmallCore.number367_4]
  rw [Erdos23Certificate100H8SmallCore.number367_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B367 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B367 Erdos23Certificate100H8SmallCore.tags367_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B367 Erdos23Certificate100H8SmallCore.tags367_4, Erdos23Certificate100H8SmallCore.number367_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B367 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B367 Erdos23Certificate100H8SmallCore.tags367_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B367 Erdos23Certificate100H8SmallCore.tags367_4, Erdos23Certificate100H8SmallCore.number367_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B367 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B367 Erdos23Certificate100H8SmallCore.tags367_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B367 Erdos23Certificate100H8SmallCore.tags367_4, Erdos23Certificate100H8SmallCore.number367_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B367 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B367 Erdos23Certificate100H8SmallCore.tags367_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B367 Erdos23Certificate100H8SmallCore.tags367_4, Erdos23Certificate100H8SmallCore.number367_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B367 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B367 Erdos23Certificate100H8SmallCore.tags367_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B367 Erdos23Certificate100H8SmallCore.tags367_4, Erdos23Certificate100H8SmallCore.number367_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B367 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B367 Erdos23Certificate100H8SmallCore.tags367_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B367 Erdos23Certificate100H8SmallCore.tags367_4, Erdos23Certificate100H8SmallCore.number367_11]
  rw [Erdos23Certificate100H8SmallCore.number367_12]
  rw [Erdos23Certificate100H8SmallCore.number367_13]
  rw [Erdos23Certificate100H8SmallCore.number367_14]
  rw [Erdos23Certificate100H8SmallCore.number367_15]
  rw [Erdos23Certificate100H8SmallCore.number367_16]
  rw [Erdos23Certificate100H8SmallCore.number367_17]
  rw [Erdos23Certificate100H8SmallCore.number367_18]
  rw [Erdos23Certificate100H8SmallCore.number367_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B367 source6, Erdos23Certificate100H8SmallCore.number367_52]
  decide +kernel

end Erdos23Certificate100H8Small
