import Erdos23Certificate100H8SmallCorePilot394Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked394 : score (matrix 8 0xc365b3) = (1585390500224596292358455714434828734720) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B394 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B394 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B394 x y = Erdos23Certificate100H8SmallCore.B394 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B394 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags394_3, Erdos23Certificate100H8SmallCore.tagsOK394_3, Erdos23Certificate100H8SmallCore.valid394_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B394 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags394_4, Erdos23Certificate100H8SmallCore.tagsOK394_4, Erdos23Certificate100H8SmallCore.valid394_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B394 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags394_5, Erdos23Certificate100H8SmallCore.tagsOK394_5, Erdos23Certificate100H8SmallCore.valid394_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B394 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags394_6, Erdos23Certificate100H8SmallCore.tagsOK394_6, Erdos23Certificate100H8SmallCore.valid394_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B394 = (475268581076599643398846668315431942400) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B394 = matrix 8 0xc365b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0xc365b3
      FlagHosts8.deletionWitnesses[394] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B394 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B394 Erdos23Certificate100H8SmallCore.tags394_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B394 Erdos23Certificate100H8SmallCore.tags394_3, Erdos23Certificate100H8SmallCore.number394_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B394 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B394 Erdos23Certificate100H8SmallCore.tags394_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B394 Erdos23Certificate100H8SmallCore.tags394_3, Erdos23Certificate100H8SmallCore.number394_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B394 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B394 Erdos23Certificate100H8SmallCore.tags394_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B394 Erdos23Certificate100H8SmallCore.tags394_3, Erdos23Certificate100H8SmallCore.number394_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B394 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B394 symm Erdos23Certificate100H8SmallCore.tags394_4 Erdos23Certificate100H8SmallCore.tagsOK394_4, Erdos23Certificate100H8SmallCore.number394_4]
  rw [Erdos23Certificate100H8SmallCore.number394_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B394 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B394 Erdos23Certificate100H8SmallCore.tags394_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B394 Erdos23Certificate100H8SmallCore.tags394_4, Erdos23Certificate100H8SmallCore.number394_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B394 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B394 Erdos23Certificate100H8SmallCore.tags394_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B394 Erdos23Certificate100H8SmallCore.tags394_4, Erdos23Certificate100H8SmallCore.number394_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B394 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B394 Erdos23Certificate100H8SmallCore.tags394_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B394 Erdos23Certificate100H8SmallCore.tags394_4, Erdos23Certificate100H8SmallCore.number394_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B394 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B394 Erdos23Certificate100H8SmallCore.tags394_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B394 Erdos23Certificate100H8SmallCore.tags394_4, Erdos23Certificate100H8SmallCore.number394_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B394 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B394 Erdos23Certificate100H8SmallCore.tags394_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B394 Erdos23Certificate100H8SmallCore.tags394_4, Erdos23Certificate100H8SmallCore.number394_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B394 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B394 Erdos23Certificate100H8SmallCore.tags394_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B394 Erdos23Certificate100H8SmallCore.tags394_4, Erdos23Certificate100H8SmallCore.number394_11]
  rw [Erdos23Certificate100H8SmallCore.number394_12]
  rw [Erdos23Certificate100H8SmallCore.number394_13]
  rw [Erdos23Certificate100H8SmallCore.number394_14]
  rw [Erdos23Certificate100H8SmallCore.number394_15]
  rw [Erdos23Certificate100H8SmallCore.number394_16]
  rw [Erdos23Certificate100H8SmallCore.number394_17]
  rw [Erdos23Certificate100H8SmallCore.number394_18]
  rw [Erdos23Certificate100H8SmallCore.number394_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B394 source6, Erdos23Certificate100H8SmallCore.number394_52]
  decide +kernel

end Erdos23Certificate100H8Small
