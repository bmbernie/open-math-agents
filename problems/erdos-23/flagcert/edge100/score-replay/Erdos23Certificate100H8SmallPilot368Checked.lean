import Erdos23Certificate100H8SmallCorePilot368Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked368 : score (matrix 8 0x48a5b3) = (-29516644940917633511543408726971879680) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B368 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B368 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B368 x y = Erdos23Certificate100H8SmallCore.B368 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B368 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags368_3, Erdos23Certificate100H8SmallCore.tagsOK368_3, Erdos23Certificate100H8SmallCore.valid368_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B368 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags368_4, Erdos23Certificate100H8SmallCore.tagsOK368_4, Erdos23Certificate100H8SmallCore.valid368_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B368 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags368_5, Erdos23Certificate100H8SmallCore.tagsOK368_5, Erdos23Certificate100H8SmallCore.valid368_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B368 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags368_6, Erdos23Certificate100H8SmallCore.tagsOK368_6, Erdos23Certificate100H8SmallCore.valid368_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B368 = (-311630438114872347522290441357733177600) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B368 = matrix 8 0x48a5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x48a5b3
      FlagHosts8.deletionWitnesses[368] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B368 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B368 Erdos23Certificate100H8SmallCore.tags368_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B368 Erdos23Certificate100H8SmallCore.tags368_3, Erdos23Certificate100H8SmallCore.number368_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B368 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B368 Erdos23Certificate100H8SmallCore.tags368_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B368 Erdos23Certificate100H8SmallCore.tags368_3, Erdos23Certificate100H8SmallCore.number368_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B368 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B368 Erdos23Certificate100H8SmallCore.tags368_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B368 Erdos23Certificate100H8SmallCore.tags368_3, Erdos23Certificate100H8SmallCore.number368_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B368 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B368 symm Erdos23Certificate100H8SmallCore.tags368_4 Erdos23Certificate100H8SmallCore.tagsOK368_4, Erdos23Certificate100H8SmallCore.number368_4]
  rw [Erdos23Certificate100H8SmallCore.number368_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B368 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B368 Erdos23Certificate100H8SmallCore.tags368_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B368 Erdos23Certificate100H8SmallCore.tags368_4, Erdos23Certificate100H8SmallCore.number368_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B368 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B368 Erdos23Certificate100H8SmallCore.tags368_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B368 Erdos23Certificate100H8SmallCore.tags368_4, Erdos23Certificate100H8SmallCore.number368_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B368 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B368 Erdos23Certificate100H8SmallCore.tags368_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B368 Erdos23Certificate100H8SmallCore.tags368_4, Erdos23Certificate100H8SmallCore.number368_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B368 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B368 Erdos23Certificate100H8SmallCore.tags368_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B368 Erdos23Certificate100H8SmallCore.tags368_4, Erdos23Certificate100H8SmallCore.number368_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B368 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B368 Erdos23Certificate100H8SmallCore.tags368_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B368 Erdos23Certificate100H8SmallCore.tags368_4, Erdos23Certificate100H8SmallCore.number368_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B368 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B368 Erdos23Certificate100H8SmallCore.tags368_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B368 Erdos23Certificate100H8SmallCore.tags368_4, Erdos23Certificate100H8SmallCore.number368_11]
  rw [Erdos23Certificate100H8SmallCore.number368_12]
  rw [Erdos23Certificate100H8SmallCore.number368_13]
  rw [Erdos23Certificate100H8SmallCore.number368_14]
  rw [Erdos23Certificate100H8SmallCore.number368_15]
  rw [Erdos23Certificate100H8SmallCore.number368_16]
  rw [Erdos23Certificate100H8SmallCore.number368_17]
  rw [Erdos23Certificate100H8SmallCore.number368_18]
  rw [Erdos23Certificate100H8SmallCore.number368_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B368 source6, Erdos23Certificate100H8SmallCore.number368_52]
  decide +kernel

end Erdos23Certificate100H8Small
