import Erdos23Certificate100H8SmallCorePilot364Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked364 : score (matrix 8 0x80825b3) = (117576466915296374323136215502260412160) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B364 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B364 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B364 x y = Erdos23Certificate100H8SmallCore.B364 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B364 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags364_3, Erdos23Certificate100H8SmallCore.tagsOK364_3, Erdos23Certificate100H8SmallCore.valid364_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B364 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags364_4, Erdos23Certificate100H8SmallCore.tagsOK364_4, Erdos23Certificate100H8SmallCore.valid364_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B364 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags364_5, Erdos23Certificate100H8SmallCore.tagsOK364_5, Erdos23Certificate100H8SmallCore.valid364_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B364 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags364_6, Erdos23Certificate100H8SmallCore.tagsOK364_6, Erdos23Certificate100H8SmallCore.valid364_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B364 = (-198384180285574721923785995189721811200) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B364 = matrix 8 0x80825b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x80825b3
      FlagHosts8.deletionWitnesses[364] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B364 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B364 Erdos23Certificate100H8SmallCore.tags364_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B364 Erdos23Certificate100H8SmallCore.tags364_3, Erdos23Certificate100H8SmallCore.number364_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B364 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B364 Erdos23Certificate100H8SmallCore.tags364_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B364 Erdos23Certificate100H8SmallCore.tags364_3, Erdos23Certificate100H8SmallCore.number364_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B364 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B364 Erdos23Certificate100H8SmallCore.tags364_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B364 Erdos23Certificate100H8SmallCore.tags364_3, Erdos23Certificate100H8SmallCore.number364_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B364 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B364 symm Erdos23Certificate100H8SmallCore.tags364_4 Erdos23Certificate100H8SmallCore.tagsOK364_4, Erdos23Certificate100H8SmallCore.number364_4]
  rw [Erdos23Certificate100H8SmallCore.number364_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B364 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B364 Erdos23Certificate100H8SmallCore.tags364_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B364 Erdos23Certificate100H8SmallCore.tags364_4, Erdos23Certificate100H8SmallCore.number364_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B364 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B364 Erdos23Certificate100H8SmallCore.tags364_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B364 Erdos23Certificate100H8SmallCore.tags364_4, Erdos23Certificate100H8SmallCore.number364_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B364 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B364 Erdos23Certificate100H8SmallCore.tags364_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B364 Erdos23Certificate100H8SmallCore.tags364_4, Erdos23Certificate100H8SmallCore.number364_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B364 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B364 Erdos23Certificate100H8SmallCore.tags364_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B364 Erdos23Certificate100H8SmallCore.tags364_4, Erdos23Certificate100H8SmallCore.number364_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B364 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B364 Erdos23Certificate100H8SmallCore.tags364_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B364 Erdos23Certificate100H8SmallCore.tags364_4, Erdos23Certificate100H8SmallCore.number364_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B364 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B364 Erdos23Certificate100H8SmallCore.tags364_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B364 Erdos23Certificate100H8SmallCore.tags364_4, Erdos23Certificate100H8SmallCore.number364_11]
  rw [Erdos23Certificate100H8SmallCore.number364_12]
  rw [Erdos23Certificate100H8SmallCore.number364_13]
  rw [Erdos23Certificate100H8SmallCore.number364_14]
  rw [Erdos23Certificate100H8SmallCore.number364_15]
  rw [Erdos23Certificate100H8SmallCore.number364_16]
  rw [Erdos23Certificate100H8SmallCore.number364_17]
  rw [Erdos23Certificate100H8SmallCore.number364_18]
  rw [Erdos23Certificate100H8SmallCore.number364_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B364 source6, Erdos23Certificate100H8SmallCore.number364_52]
  decide +kernel

end Erdos23Certificate100H8Small
