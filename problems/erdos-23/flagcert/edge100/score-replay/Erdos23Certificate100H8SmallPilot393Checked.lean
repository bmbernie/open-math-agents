import Erdos23Certificate100H8SmallCorePilot393Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked393 : score (matrix 8 0x4365b3) = (320265881177649445691563797679428599040) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B393 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B393 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B393 x y = Erdos23Certificate100H8SmallCore.B393 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B393 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags393_3, Erdos23Certificate100H8SmallCore.tagsOK393_3, Erdos23Certificate100H8SmallCore.valid393_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B393 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags393_4, Erdos23Certificate100H8SmallCore.tagsOK393_4, Erdos23Certificate100H8SmallCore.valid393_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B393 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags393_5, Erdos23Certificate100H8SmallCore.tagsOK393_5, Erdos23Certificate100H8SmallCore.valid393_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B393 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags393_6, Erdos23Certificate100H8SmallCore.tagsOK393_6, Erdos23Certificate100H8SmallCore.valid393_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B393 = (122540632944919325951994956467209657600) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B393 = matrix 8 0x4365b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x4365b3
      FlagHosts8.deletionWitnesses[393] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B393 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B393 Erdos23Certificate100H8SmallCore.tags393_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B393 Erdos23Certificate100H8SmallCore.tags393_3, Erdos23Certificate100H8SmallCore.number393_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B393 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B393 Erdos23Certificate100H8SmallCore.tags393_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B393 Erdos23Certificate100H8SmallCore.tags393_3, Erdos23Certificate100H8SmallCore.number393_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B393 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B393 Erdos23Certificate100H8SmallCore.tags393_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B393 Erdos23Certificate100H8SmallCore.tags393_3, Erdos23Certificate100H8SmallCore.number393_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B393 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B393 symm Erdos23Certificate100H8SmallCore.tags393_4 Erdos23Certificate100H8SmallCore.tagsOK393_4, Erdos23Certificate100H8SmallCore.number393_4]
  rw [Erdos23Certificate100H8SmallCore.number393_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B393 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B393 Erdos23Certificate100H8SmallCore.tags393_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B393 Erdos23Certificate100H8SmallCore.tags393_4, Erdos23Certificate100H8SmallCore.number393_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B393 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B393 Erdos23Certificate100H8SmallCore.tags393_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B393 Erdos23Certificate100H8SmallCore.tags393_4, Erdos23Certificate100H8SmallCore.number393_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B393 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B393 Erdos23Certificate100H8SmallCore.tags393_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B393 Erdos23Certificate100H8SmallCore.tags393_4, Erdos23Certificate100H8SmallCore.number393_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B393 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B393 Erdos23Certificate100H8SmallCore.tags393_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B393 Erdos23Certificate100H8SmallCore.tags393_4, Erdos23Certificate100H8SmallCore.number393_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B393 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B393 Erdos23Certificate100H8SmallCore.tags393_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B393 Erdos23Certificate100H8SmallCore.tags393_4, Erdos23Certificate100H8SmallCore.number393_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B393 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B393 Erdos23Certificate100H8SmallCore.tags393_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B393 Erdos23Certificate100H8SmallCore.tags393_4, Erdos23Certificate100H8SmallCore.number393_11]
  rw [Erdos23Certificate100H8SmallCore.number393_12]
  rw [Erdos23Certificate100H8SmallCore.number393_13]
  rw [Erdos23Certificate100H8SmallCore.number393_14]
  rw [Erdos23Certificate100H8SmallCore.number393_15]
  rw [Erdos23Certificate100H8SmallCore.number393_16]
  rw [Erdos23Certificate100H8SmallCore.number393_17]
  rw [Erdos23Certificate100H8SmallCore.number393_18]
  rw [Erdos23Certificate100H8SmallCore.number393_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B393 source6, Erdos23Certificate100H8SmallCore.number393_52]
  decide +kernel

end Erdos23Certificate100H8Small
