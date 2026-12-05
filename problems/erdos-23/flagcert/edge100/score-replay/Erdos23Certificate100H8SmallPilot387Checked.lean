import Erdos23Certificate100H8SmallCorePilot387Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked387 : score (matrix 8 0x100e5b3) = (153068312927294564103844377169525079040) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B387 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B387 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B387 x y = Erdos23Certificate100H8SmallCore.B387 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B387 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags387_3, Erdos23Certificate100H8SmallCore.tagsOK387_3, Erdos23Certificate100H8SmallCore.valid387_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B387 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags387_4, Erdos23Certificate100H8SmallCore.tagsOK387_4, Erdos23Certificate100H8SmallCore.valid387_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B387 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags387_5, Erdos23Certificate100H8SmallCore.tagsOK387_5, Erdos23Certificate100H8SmallCore.valid387_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B387 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags387_6, Erdos23Certificate100H8SmallCore.tagsOK387_6, Erdos23Certificate100H8SmallCore.valid387_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B387 = (-136599967082762960853548150915854464000) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B387 = matrix 8 0x100e5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x100e5b3
      FlagHosts8.deletionWitnesses[387] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B387 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B387 Erdos23Certificate100H8SmallCore.tags387_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B387 Erdos23Certificate100H8SmallCore.tags387_3, Erdos23Certificate100H8SmallCore.number387_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B387 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B387 Erdos23Certificate100H8SmallCore.tags387_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B387 Erdos23Certificate100H8SmallCore.tags387_3, Erdos23Certificate100H8SmallCore.number387_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B387 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B387 Erdos23Certificate100H8SmallCore.tags387_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B387 Erdos23Certificate100H8SmallCore.tags387_3, Erdos23Certificate100H8SmallCore.number387_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B387 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B387 symm Erdos23Certificate100H8SmallCore.tags387_4 Erdos23Certificate100H8SmallCore.tagsOK387_4, Erdos23Certificate100H8SmallCore.number387_4]
  rw [Erdos23Certificate100H8SmallCore.number387_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B387 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B387 Erdos23Certificate100H8SmallCore.tags387_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B387 Erdos23Certificate100H8SmallCore.tags387_4, Erdos23Certificate100H8SmallCore.number387_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B387 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B387 Erdos23Certificate100H8SmallCore.tags387_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B387 Erdos23Certificate100H8SmallCore.tags387_4, Erdos23Certificate100H8SmallCore.number387_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B387 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B387 Erdos23Certificate100H8SmallCore.tags387_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B387 Erdos23Certificate100H8SmallCore.tags387_4, Erdos23Certificate100H8SmallCore.number387_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B387 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B387 Erdos23Certificate100H8SmallCore.tags387_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B387 Erdos23Certificate100H8SmallCore.tags387_4, Erdos23Certificate100H8SmallCore.number387_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B387 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B387 Erdos23Certificate100H8SmallCore.tags387_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B387 Erdos23Certificate100H8SmallCore.tags387_4, Erdos23Certificate100H8SmallCore.number387_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B387 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B387 Erdos23Certificate100H8SmallCore.tags387_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B387 Erdos23Certificate100H8SmallCore.tags387_4, Erdos23Certificate100H8SmallCore.number387_11]
  rw [Erdos23Certificate100H8SmallCore.number387_12]
  rw [Erdos23Certificate100H8SmallCore.number387_13]
  rw [Erdos23Certificate100H8SmallCore.number387_14]
  rw [Erdos23Certificate100H8SmallCore.number387_15]
  rw [Erdos23Certificate100H8SmallCore.number387_16]
  rw [Erdos23Certificate100H8SmallCore.number387_17]
  rw [Erdos23Certificate100H8SmallCore.number387_18]
  rw [Erdos23Certificate100H8SmallCore.number387_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B387 source6, Erdos23Certificate100H8SmallCore.number387_52]
  decide +kernel

end Erdos23Certificate100H8Small
