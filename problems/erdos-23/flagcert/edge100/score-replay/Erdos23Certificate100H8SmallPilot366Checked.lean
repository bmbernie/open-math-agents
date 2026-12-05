import Erdos23Certificate100H8SmallCorePilot366Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked366 : score (matrix 8 0x8a5b3) = (-219914736085082873600533739246896938240) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B366 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B366 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B366 x y = Erdos23Certificate100H8SmallCore.B366 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B366 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags366_3, Erdos23Certificate100H8SmallCore.tagsOK366_3, Erdos23Certificate100H8SmallCore.valid366_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B366 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags366_4, Erdos23Certificate100H8SmallCore.tagsOK366_4, Erdos23Certificate100H8SmallCore.valid366_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B366 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags366_5, Erdos23Certificate100H8SmallCore.tagsOK366_5, Erdos23Certificate100H8SmallCore.valid366_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B366 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags366_6, Erdos23Certificate100H8SmallCore.tagsOK366_6, Erdos23Certificate100H8SmallCore.valid366_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B366 = (57473328983051007255280070587656211200) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B366 = matrix 8 0x8a5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x8a5b3
      FlagHosts8.deletionWitnesses[366] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B366 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B366 Erdos23Certificate100H8SmallCore.tags366_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B366 Erdos23Certificate100H8SmallCore.tags366_3, Erdos23Certificate100H8SmallCore.number366_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B366 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B366 Erdos23Certificate100H8SmallCore.tags366_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B366 Erdos23Certificate100H8SmallCore.tags366_3, Erdos23Certificate100H8SmallCore.number366_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B366 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B366 Erdos23Certificate100H8SmallCore.tags366_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B366 Erdos23Certificate100H8SmallCore.tags366_3, Erdos23Certificate100H8SmallCore.number366_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B366 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B366 symm Erdos23Certificate100H8SmallCore.tags366_4 Erdos23Certificate100H8SmallCore.tagsOK366_4, Erdos23Certificate100H8SmallCore.number366_4]
  rw [Erdos23Certificate100H8SmallCore.number366_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B366 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B366 Erdos23Certificate100H8SmallCore.tags366_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B366 Erdos23Certificate100H8SmallCore.tags366_4, Erdos23Certificate100H8SmallCore.number366_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B366 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B366 Erdos23Certificate100H8SmallCore.tags366_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B366 Erdos23Certificate100H8SmallCore.tags366_4, Erdos23Certificate100H8SmallCore.number366_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B366 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B366 Erdos23Certificate100H8SmallCore.tags366_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B366 Erdos23Certificate100H8SmallCore.tags366_4, Erdos23Certificate100H8SmallCore.number366_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B366 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B366 Erdos23Certificate100H8SmallCore.tags366_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B366 Erdos23Certificate100H8SmallCore.tags366_4, Erdos23Certificate100H8SmallCore.number366_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B366 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B366 Erdos23Certificate100H8SmallCore.tags366_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B366 Erdos23Certificate100H8SmallCore.tags366_4, Erdos23Certificate100H8SmallCore.number366_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B366 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B366 Erdos23Certificate100H8SmallCore.tags366_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B366 Erdos23Certificate100H8SmallCore.tags366_4, Erdos23Certificate100H8SmallCore.number366_11]
  rw [Erdos23Certificate100H8SmallCore.number366_12]
  rw [Erdos23Certificate100H8SmallCore.number366_13]
  rw [Erdos23Certificate100H8SmallCore.number366_14]
  rw [Erdos23Certificate100H8SmallCore.number366_15]
  rw [Erdos23Certificate100H8SmallCore.number366_16]
  rw [Erdos23Certificate100H8SmallCore.number366_17]
  rw [Erdos23Certificate100H8SmallCore.number366_18]
  rw [Erdos23Certificate100H8SmallCore.number366_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B366 source6, Erdos23Certificate100H8SmallCore.number366_52]
  decide +kernel

end Erdos23Certificate100H8Small
