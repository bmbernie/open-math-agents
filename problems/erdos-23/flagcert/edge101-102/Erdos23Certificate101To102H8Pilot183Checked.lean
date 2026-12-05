import Erdos23Certificate101To102H8CorePilot183Arithmetic

namespace Erdos23Certificate101To102H8
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem checked183 : score (matrix 8 0xe049b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate101To102H8Core.B183 < 0
  have symm : Symmetric Erdos23Certificate101To102H8Core.B183 := by
    change ∀ x y : Fin 8, Erdos23Certificate101To102H8Core.B183 x y = Erdos23Certificate101To102H8Core.B183 y x
    decide +kernel
  let source2 : RootTagSource Erdos23Certificate101To102H8Core.B183 2 Erdos23Certificate101To102H8Tags.models2 :=
    ⟨Erdos23Certificate101To102H8Core.tags183_2, Erdos23Certificate101To102H8Core.tagsOK183_2, Erdos23Certificate101To102H8Core.valid183_2⟩
  let source3 : RootTagSource Erdos23Certificate101To102H8Core.B183 3 Erdos23Certificate101To102H8Tags.models3 :=
    ⟨Erdos23Certificate101To102H8Core.tags183_3, Erdos23Certificate101To102H8Core.tagsOK183_3, Erdos23Certificate101To102H8Core.valid183_3⟩
  let source4 : RootTagSource Erdos23Certificate101To102H8Core.B183 4 Erdos23Certificate101To102H8Tags.models4 :=
    ⟨Erdos23Certificate101To102H8Core.tags183_4, Erdos23Certificate101To102H8Core.tagsOK183_4, Erdos23Certificate101To102H8Core.valid183_4⟩
  let source5 : RootTagSource Erdos23Certificate101To102H8Core.B183 5 Erdos23Certificate101To102H8Tags.models5 :=
    ⟨Erdos23Certificate101To102H8Core.tags183_5, Erdos23Certificate101To102H8Core.tagsOK183_5, Erdos23Certificate101To102H8Core.valid183_5⟩
  let source6 : RootTagSource Erdos23Certificate101To102H8Core.B183 6 Erdos23Certificate101To102H8Tags.models6 :=
    ⟨Erdos23Certificate101To102H8Core.tags183_6, Erdos23Certificate101To102H8Core.tagsOK183_6, Erdos23Certificate101To102H8Core.valid183_6⟩
  have wide : rawGroup32 Erdos23Certificate101To102H8Core.B183 = (43864340131323094655829670264166400) := by
    have B_eq : Erdos23Certificate101To102H8Core.B183 = matrix 8 0xe049b13 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup32, Erdos23Certificate101To102H8Wide7.score8_eq_lookup 0xe049b13
      FlagHosts8.deletionWitnesses[183] (by decide +kernel) Erdos23Certificate101To102H8Wide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [Erdos23Certificate101To102H8Core.number183_0]
  rw [coreGroup1 Erdos23Certificate101To102H8Core.B183, Erdos23Certificate101To102H8Core.number183_1]
  rw [tagGroup2 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_2]
  rw [tagGroup3 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_3]
  rw [tagGroup4 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_4]
  rw [tagGroup5 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_5]
  rw [tagGroup6 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_6]
  rw [tagGroup7 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_7]
  rw [tagGroup8 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_8]
  rw [tagGroup9 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_9]
  rw [tagGroup10 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_10]
  rw [tagGroup11 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_11]
  rw [tagGroup12 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_12]
  rw [tagGroup13 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_13]
  rw [tagGroup14 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_14]
  rw [tagGroup15 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_15]
  rw [tagGroup16 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_16]
  rw [tagGroup17 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_17]
  rw [tagGroup18 Erdos23Certificate101To102H8Core.B183 symm source3, Erdos23Certificate101To102H8Core.number183_18]
  rw [tagGroup19 Erdos23Certificate101To102H8Core.B183 symm source4, Erdos23Certificate101To102H8Core.number183_19]
  rw [tagGroup20 Erdos23Certificate101To102H8Core.B183 symm source4, Erdos23Certificate101To102H8Core.number183_20]
  rw [tagGroup21 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_21]
  rw [tagGroup22 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_22]
  rw [tagGroup23 Erdos23Certificate101To102H8Core.B183 symm source2, Erdos23Certificate101To102H8Core.number183_23]
  rw [tagGroup24 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_24]
  rw [tagGroup25 Erdos23Certificate101To102H8Core.B183 symm source4, Erdos23Certificate101To102H8Core.number183_25]
  rw [tagGroup26 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_26]
  rw [tagGroup27 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_27]
  rw [tagGroup28 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_28]
  rw [tagGroup29 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_29]
  rw [tagGroup30 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_30]
  rw [tagGroup31 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_31]
  rw [tagGroup33 Erdos23Certificate101To102H8Core.B183 symm source4, ← Erdos23Certificate101To102H8Core.quadFast_eq33 Erdos23Certificate101To102H8Core.B183 symm Erdos23Certificate101To102H8Core.tags183_4 Erdos23Certificate101To102H8Core.tagsOK183_4, Erdos23Certificate101To102H8Core.number183_33]
  rw [tagGroup34 Erdos23Certificate101To102H8Core.B183 symm source3, Erdos23Certificate101To102H8Core.number183_34]
  rw [tagGroup35 Erdos23Certificate101To102H8Core.B183 symm source3, ← Erdos23Certificate101To102H8Core.fastOK35 Erdos23Certificate101To102H8Core.B183 Erdos23Certificate101To102H8Core.tags183_3, ← Erdos23Certificate101To102H8Core.treeFastOK35 Erdos23Certificate101To102H8Core.B183 Erdos23Certificate101To102H8Core.tags183_3, Erdos23Certificate101To102H8Core.number183_35]
  rw [tagGroup36 Erdos23Certificate101To102H8Core.B183 symm source4, Erdos23Certificate101To102H8Core.number183_36]
  rw [tagGroup37 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_37]
  rw [tagGroup38 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_38]
  rw [tagGroup39 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_39]
  rw [tagGroup40 Erdos23Certificate101To102H8Core.B183 symm source4, Erdos23Certificate101To102H8Core.number183_40]
  rw [tagGroup41 Erdos23Certificate101To102H8Core.B183 symm source4, Erdos23Certificate101To102H8Core.number183_41]
  rw [tagGroup42 Erdos23Certificate101To102H8Core.B183 source6, Erdos23Certificate101To102H8Core.number183_42]
  decide +kernel

end Erdos23Certificate101To102H8

