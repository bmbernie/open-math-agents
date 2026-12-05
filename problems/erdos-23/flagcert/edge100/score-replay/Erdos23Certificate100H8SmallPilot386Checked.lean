import Erdos23Certificate100H8SmallCorePilot386Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked386 : score (matrix 8 0x40e5b3) = (-1282703668536761707482064681019555650560) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B386 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B386 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B386 x y = Erdos23Certificate100H8SmallCore.B386 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B386 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags386_3, Erdos23Certificate100H8SmallCore.tagsOK386_3, Erdos23Certificate100H8SmallCore.valid386_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B386 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags386_4, Erdos23Certificate100H8SmallCore.tagsOK386_4, Erdos23Certificate100H8SmallCore.valid386_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B386 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags386_5, Erdos23Certificate100H8SmallCore.tagsOK386_5, Erdos23Certificate100H8SmallCore.valid386_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B386 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags386_6, Erdos23Certificate100H8SmallCore.tagsOK386_6, Erdos23Certificate100H8SmallCore.valid386_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B386 = (-535276519564307015189415548480881536000) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B386 = matrix 8 0x40e5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x40e5b3
      FlagHosts8.deletionWitnesses[386] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B386 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B386 Erdos23Certificate100H8SmallCore.tags386_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B386 Erdos23Certificate100H8SmallCore.tags386_3, Erdos23Certificate100H8SmallCore.number386_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B386 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B386 Erdos23Certificate100H8SmallCore.tags386_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B386 Erdos23Certificate100H8SmallCore.tags386_3, Erdos23Certificate100H8SmallCore.number386_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B386 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B386 Erdos23Certificate100H8SmallCore.tags386_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B386 Erdos23Certificate100H8SmallCore.tags386_3, Erdos23Certificate100H8SmallCore.number386_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B386 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B386 symm Erdos23Certificate100H8SmallCore.tags386_4 Erdos23Certificate100H8SmallCore.tagsOK386_4, Erdos23Certificate100H8SmallCore.number386_4]
  rw [Erdos23Certificate100H8SmallCore.number386_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B386 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B386 Erdos23Certificate100H8SmallCore.tags386_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B386 Erdos23Certificate100H8SmallCore.tags386_4, Erdos23Certificate100H8SmallCore.number386_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B386 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B386 Erdos23Certificate100H8SmallCore.tags386_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B386 Erdos23Certificate100H8SmallCore.tags386_4, Erdos23Certificate100H8SmallCore.number386_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B386 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B386 Erdos23Certificate100H8SmallCore.tags386_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B386 Erdos23Certificate100H8SmallCore.tags386_4, Erdos23Certificate100H8SmallCore.number386_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B386 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B386 Erdos23Certificate100H8SmallCore.tags386_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B386 Erdos23Certificate100H8SmallCore.tags386_4, Erdos23Certificate100H8SmallCore.number386_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B386 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B386 Erdos23Certificate100H8SmallCore.tags386_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B386 Erdos23Certificate100H8SmallCore.tags386_4, Erdos23Certificate100H8SmallCore.number386_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B386 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B386 Erdos23Certificate100H8SmallCore.tags386_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B386 Erdos23Certificate100H8SmallCore.tags386_4, Erdos23Certificate100H8SmallCore.number386_11]
  rw [Erdos23Certificate100H8SmallCore.number386_12]
  rw [Erdos23Certificate100H8SmallCore.number386_13]
  rw [Erdos23Certificate100H8SmallCore.number386_14]
  rw [Erdos23Certificate100H8SmallCore.number386_15]
  rw [Erdos23Certificate100H8SmallCore.number386_16]
  rw [Erdos23Certificate100H8SmallCore.number386_17]
  rw [Erdos23Certificate100H8SmallCore.number386_18]
  rw [Erdos23Certificate100H8SmallCore.number386_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B386 source6, Erdos23Certificate100H8SmallCore.number386_52]
  decide +kernel

end Erdos23Certificate100H8Small
