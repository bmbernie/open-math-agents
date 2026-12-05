import Erdos23Certificate100H8SmallCorePilot383Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked383 : score (matrix 8 0x80065b3) = (1730590477350258823816814486842847040000) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B383 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B383 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B383 x y = Erdos23Certificate100H8SmallCore.B383 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B383 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags383_3, Erdos23Certificate100H8SmallCore.tagsOK383_3, Erdos23Certificate100H8SmallCore.valid383_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B383 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags383_4, Erdos23Certificate100H8SmallCore.tagsOK383_4, Erdos23Certificate100H8SmallCore.valid383_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B383 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags383_5, Erdos23Certificate100H8SmallCore.tagsOK383_5, Erdos23Certificate100H8SmallCore.valid383_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B383 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags383_6, Erdos23Certificate100H8SmallCore.tagsOK383_6, Erdos23Certificate100H8SmallCore.valid383_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B383 = (1166119612105147718420483784468527731200) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B383 = matrix 8 0x80065b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x80065b3
      FlagHosts8.deletionWitnesses[383] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B383 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B383 Erdos23Certificate100H8SmallCore.tags383_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B383 Erdos23Certificate100H8SmallCore.tags383_3, Erdos23Certificate100H8SmallCore.number383_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B383 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B383 Erdos23Certificate100H8SmallCore.tags383_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B383 Erdos23Certificate100H8SmallCore.tags383_3, Erdos23Certificate100H8SmallCore.number383_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B383 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B383 Erdos23Certificate100H8SmallCore.tags383_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B383 Erdos23Certificate100H8SmallCore.tags383_3, Erdos23Certificate100H8SmallCore.number383_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B383 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B383 symm Erdos23Certificate100H8SmallCore.tags383_4 Erdos23Certificate100H8SmallCore.tagsOK383_4, Erdos23Certificate100H8SmallCore.number383_4]
  rw [Erdos23Certificate100H8SmallCore.number383_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B383 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B383 Erdos23Certificate100H8SmallCore.tags383_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B383 Erdos23Certificate100H8SmallCore.tags383_4, Erdos23Certificate100H8SmallCore.number383_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B383 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B383 Erdos23Certificate100H8SmallCore.tags383_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B383 Erdos23Certificate100H8SmallCore.tags383_4, Erdos23Certificate100H8SmallCore.number383_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B383 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B383 Erdos23Certificate100H8SmallCore.tags383_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B383 Erdos23Certificate100H8SmallCore.tags383_4, Erdos23Certificate100H8SmallCore.number383_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B383 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B383 Erdos23Certificate100H8SmallCore.tags383_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B383 Erdos23Certificate100H8SmallCore.tags383_4, Erdos23Certificate100H8SmallCore.number383_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B383 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B383 Erdos23Certificate100H8SmallCore.tags383_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B383 Erdos23Certificate100H8SmallCore.tags383_4, Erdos23Certificate100H8SmallCore.number383_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B383 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B383 Erdos23Certificate100H8SmallCore.tags383_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B383 Erdos23Certificate100H8SmallCore.tags383_4, Erdos23Certificate100H8SmallCore.number383_11]
  rw [Erdos23Certificate100H8SmallCore.number383_12]
  rw [Erdos23Certificate100H8SmallCore.number383_13]
  rw [Erdos23Certificate100H8SmallCore.number383_14]
  rw [Erdos23Certificate100H8SmallCore.number383_15]
  rw [Erdos23Certificate100H8SmallCore.number383_16]
  rw [Erdos23Certificate100H8SmallCore.number383_17]
  rw [Erdos23Certificate100H8SmallCore.number383_18]
  rw [Erdos23Certificate100H8SmallCore.number383_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B383 source6, Erdos23Certificate100H8SmallCore.number383_52]
  decide +kernel

end Erdos23Certificate100H8Small
