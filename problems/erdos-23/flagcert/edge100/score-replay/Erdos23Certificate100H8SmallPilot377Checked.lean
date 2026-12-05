import Erdos23Certificate100H8SmallCorePilot377Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked377 : score (matrix 8 0x3825b3) = (65480061697672811671171979897203411200) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B377 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B377 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B377 x y = Erdos23Certificate100H8SmallCore.B377 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B377 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags377_3, Erdos23Certificate100H8SmallCore.tagsOK377_3, Erdos23Certificate100H8SmallCore.valid377_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B377 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags377_4, Erdos23Certificate100H8SmallCore.tagsOK377_4, Erdos23Certificate100H8SmallCore.valid377_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B377 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags377_5, Erdos23Certificate100H8SmallCore.tagsOK377_5, Erdos23Certificate100H8SmallCore.valid377_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B377 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags377_6, Erdos23Certificate100H8SmallCore.tagsOK377_6, Erdos23Certificate100H8SmallCore.valid377_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B377 = (91224687554885090078439333090282604800) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B377 = matrix 8 0x3825b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x3825b3
      FlagHosts8.deletionWitnesses[377] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B377 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B377 Erdos23Certificate100H8SmallCore.tags377_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B377 Erdos23Certificate100H8SmallCore.tags377_3, Erdos23Certificate100H8SmallCore.number377_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B377 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B377 Erdos23Certificate100H8SmallCore.tags377_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B377 Erdos23Certificate100H8SmallCore.tags377_3, Erdos23Certificate100H8SmallCore.number377_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B377 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B377 Erdos23Certificate100H8SmallCore.tags377_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B377 Erdos23Certificate100H8SmallCore.tags377_3, Erdos23Certificate100H8SmallCore.number377_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B377 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B377 symm Erdos23Certificate100H8SmallCore.tags377_4 Erdos23Certificate100H8SmallCore.tagsOK377_4, Erdos23Certificate100H8SmallCore.number377_4]
  rw [Erdos23Certificate100H8SmallCore.number377_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B377 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B377 Erdos23Certificate100H8SmallCore.tags377_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B377 Erdos23Certificate100H8SmallCore.tags377_4, Erdos23Certificate100H8SmallCore.number377_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B377 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B377 Erdos23Certificate100H8SmallCore.tags377_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B377 Erdos23Certificate100H8SmallCore.tags377_4, Erdos23Certificate100H8SmallCore.number377_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B377 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B377 Erdos23Certificate100H8SmallCore.tags377_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B377 Erdos23Certificate100H8SmallCore.tags377_4, Erdos23Certificate100H8SmallCore.number377_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B377 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B377 Erdos23Certificate100H8SmallCore.tags377_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B377 Erdos23Certificate100H8SmallCore.tags377_4, Erdos23Certificate100H8SmallCore.number377_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B377 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B377 Erdos23Certificate100H8SmallCore.tags377_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B377 Erdos23Certificate100H8SmallCore.tags377_4, Erdos23Certificate100H8SmallCore.number377_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B377 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B377 Erdos23Certificate100H8SmallCore.tags377_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B377 Erdos23Certificate100H8SmallCore.tags377_4, Erdos23Certificate100H8SmallCore.number377_11]
  rw [Erdos23Certificate100H8SmallCore.number377_12]
  rw [Erdos23Certificate100H8SmallCore.number377_13]
  rw [Erdos23Certificate100H8SmallCore.number377_14]
  rw [Erdos23Certificate100H8SmallCore.number377_15]
  rw [Erdos23Certificate100H8SmallCore.number377_16]
  rw [Erdos23Certificate100H8SmallCore.number377_17]
  rw [Erdos23Certificate100H8SmallCore.number377_18]
  rw [Erdos23Certificate100H8SmallCore.number377_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B377 source6, Erdos23Certificate100H8SmallCore.number377_52]
  decide +kernel

end Erdos23Certificate100H8Small
