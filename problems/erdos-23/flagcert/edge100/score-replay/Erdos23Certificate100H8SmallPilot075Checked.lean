import Erdos23Certificate100H8SmallCorePilot075Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked75 : score (matrix 8 0x4082113) = (-1980764687070632659589823685724173393920) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B75 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B75 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B75 x y = Erdos23Certificate100H8SmallCore.B75 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B75 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags75_3, Erdos23Certificate100H8SmallCore.tagsOK75_3, Erdos23Certificate100H8SmallCore.valid75_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B75 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags75_4, Erdos23Certificate100H8SmallCore.tagsOK75_4, Erdos23Certificate100H8SmallCore.valid75_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B75 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags75_5, Erdos23Certificate100H8SmallCore.tagsOK75_5, Erdos23Certificate100H8SmallCore.valid75_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B75 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags75_6, Erdos23Certificate100H8SmallCore.tagsOK75_6, Erdos23Certificate100H8SmallCore.valid75_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B75 = (460346048582575802438944145297490278400) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B75 = matrix 8 0x4082113 := by rw [← packedMatrix_eq]; rfl
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x4082113
      FlagHosts8.deletionWitnesses[75] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B75 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B75 Erdos23Certificate100H8SmallCore.tags75_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B75 Erdos23Certificate100H8SmallCore.tags75_3, Erdos23Certificate100H8SmallCore.number75_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B75 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B75 Erdos23Certificate100H8SmallCore.tags75_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B75 Erdos23Certificate100H8SmallCore.tags75_3, Erdos23Certificate100H8SmallCore.number75_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B75 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B75 Erdos23Certificate100H8SmallCore.tags75_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B75 Erdos23Certificate100H8SmallCore.tags75_3, Erdos23Certificate100H8SmallCore.number75_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B75 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B75 symm Erdos23Certificate100H8SmallCore.tags75_4 Erdos23Certificate100H8SmallCore.tagsOK75_4, Erdos23Certificate100H8SmallCore.number75_4]
  rw [Erdos23Certificate100H8SmallCore.number75_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B75 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B75 Erdos23Certificate100H8SmallCore.tags75_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B75 Erdos23Certificate100H8SmallCore.tags75_4, Erdos23Certificate100H8SmallCore.number75_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B75 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B75 Erdos23Certificate100H8SmallCore.tags75_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B75 Erdos23Certificate100H8SmallCore.tags75_4, Erdos23Certificate100H8SmallCore.number75_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B75 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B75 Erdos23Certificate100H8SmallCore.tags75_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B75 Erdos23Certificate100H8SmallCore.tags75_4, Erdos23Certificate100H8SmallCore.number75_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B75 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B75 Erdos23Certificate100H8SmallCore.tags75_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B75 Erdos23Certificate100H8SmallCore.tags75_4, Erdos23Certificate100H8SmallCore.number75_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B75 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B75 Erdos23Certificate100H8SmallCore.tags75_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B75 Erdos23Certificate100H8SmallCore.tags75_4, Erdos23Certificate100H8SmallCore.number75_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B75 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B75 Erdos23Certificate100H8SmallCore.tags75_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B75 Erdos23Certificate100H8SmallCore.tags75_4, Erdos23Certificate100H8SmallCore.number75_11]
  rw [Erdos23Certificate100H8SmallCore.number75_12]
  rw [Erdos23Certificate100H8SmallCore.number75_13]
  rw [Erdos23Certificate100H8SmallCore.number75_14]
  rw [Erdos23Certificate100H8SmallCore.number75_15]
  rw [Erdos23Certificate100H8SmallCore.number75_16]
  rw [Erdos23Certificate100H8SmallCore.number75_17]
  rw [Erdos23Certificate100H8SmallCore.number75_18]
  rw [Erdos23Certificate100H8SmallCore.number75_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B75 source6, Erdos23Certificate100H8SmallCore.number75_52]
  decide +kernel

end Erdos23Certificate100H8Small

