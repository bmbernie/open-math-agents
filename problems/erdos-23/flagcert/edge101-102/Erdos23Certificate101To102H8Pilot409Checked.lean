import Erdos23Certificate101To102H8CorePilot409Arithmetic

namespace Erdos23Certificate101To102H8
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem checked409 : score (matrix 8 0xccce5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate101To102H8Core.B409 < 0
  have symm : Symmetric Erdos23Certificate101To102H8Core.B409 := by
    change ∀ x y : Fin 8, Erdos23Certificate101To102H8Core.B409 x y = Erdos23Certificate101To102H8Core.B409 y x
    decide +kernel
  let source2 : RootTagSource Erdos23Certificate101To102H8Core.B409 2 Erdos23Certificate101To102H8Tags.models2 :=
    ⟨Erdos23Certificate101To102H8Core.tags409_2, Erdos23Certificate101To102H8Core.tagsOK409_2, Erdos23Certificate101To102H8Core.valid409_2⟩
  let source3 : RootTagSource Erdos23Certificate101To102H8Core.B409 3 Erdos23Certificate101To102H8Tags.models3 :=
    ⟨Erdos23Certificate101To102H8Core.tags409_3, Erdos23Certificate101To102H8Core.tagsOK409_3, Erdos23Certificate101To102H8Core.valid409_3⟩
  let source4 : RootTagSource Erdos23Certificate101To102H8Core.B409 4 Erdos23Certificate101To102H8Tags.models4 :=
    ⟨Erdos23Certificate101To102H8Core.tags409_4, Erdos23Certificate101To102H8Core.tagsOK409_4, Erdos23Certificate101To102H8Core.valid409_4⟩
  let source5 : RootTagSource Erdos23Certificate101To102H8Core.B409 5 Erdos23Certificate101To102H8Tags.models5 :=
    ⟨Erdos23Certificate101To102H8Core.tags409_5, Erdos23Certificate101To102H8Core.tagsOK409_5, Erdos23Certificate101To102H8Core.valid409_5⟩
  let source6 : RootTagSource Erdos23Certificate101To102H8Core.B409 6 Erdos23Certificate101To102H8Tags.models6 :=
    ⟨Erdos23Certificate101To102H8Core.tags409_6, Erdos23Certificate101To102H8Core.tagsOK409_6, Erdos23Certificate101To102H8Core.valid409_6⟩
  have wide : rawGroup32 Erdos23Certificate101To102H8Core.B409 = (91116913817428223049445492824883200) := by
    have B_eq : Erdos23Certificate101To102H8Core.B409 = matrix 8 0xccce5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup32, Erdos23Certificate101To102H8Wide7.score8_eq_lookup 0xccce5b3
      FlagHosts8.deletionWitnesses[409] (by decide +kernel) Erdos23Certificate101To102H8Wide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [Erdos23Certificate101To102H8Core.number409_0]
  rw [coreGroup1 Erdos23Certificate101To102H8Core.B409, Erdos23Certificate101To102H8Core.number409_1]
  rw [tagGroup2 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_2]
  rw [tagGroup3 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_3]
  rw [tagGroup4 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_4]
  rw [tagGroup5 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_5]
  rw [tagGroup6 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_6]
  rw [tagGroup7 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_7]
  rw [tagGroup8 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_8]
  rw [tagGroup9 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_9]
  rw [tagGroup10 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_10]
  rw [tagGroup11 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_11]
  rw [tagGroup12 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_12]
  rw [tagGroup13 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_13]
  rw [tagGroup14 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_14]
  rw [tagGroup15 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_15]
  rw [tagGroup16 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_16]
  rw [tagGroup17 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_17]
  rw [tagGroup18 Erdos23Certificate101To102H8Core.B409 symm source3, Erdos23Certificate101To102H8Core.number409_18]
  rw [tagGroup19 Erdos23Certificate101To102H8Core.B409 symm source4, Erdos23Certificate101To102H8Core.number409_19]
  rw [tagGroup20 Erdos23Certificate101To102H8Core.B409 symm source4, Erdos23Certificate101To102H8Core.number409_20]
  rw [tagGroup21 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_21]
  rw [tagGroup22 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_22]
  rw [tagGroup23 Erdos23Certificate101To102H8Core.B409 symm source2, Erdos23Certificate101To102H8Core.number409_23]
  rw [tagGroup24 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_24]
  rw [tagGroup25 Erdos23Certificate101To102H8Core.B409 symm source4, Erdos23Certificate101To102H8Core.number409_25]
  rw [tagGroup26 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_26]
  rw [tagGroup27 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_27]
  rw [tagGroup28 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_28]
  rw [tagGroup29 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_29]
  rw [tagGroup30 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_30]
  rw [tagGroup31 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_31]
  rw [tagGroup33 Erdos23Certificate101To102H8Core.B409 symm source4, Erdos23Certificate101To102H8Core.number409_33]
  rw [tagGroup34 Erdos23Certificate101To102H8Core.B409 symm source3, ← Erdos23Certificate101To102H8Core.fastOK34 Erdos23Certificate101To102H8Core.B409 Erdos23Certificate101To102H8Core.tags409_3, ← Erdos23Certificate101To102H8Core.treeFastOK34 Erdos23Certificate101To102H8Core.B409 Erdos23Certificate101To102H8Core.tags409_3, Erdos23Certificate101To102H8Core.number409_34]
  rw [tagGroup35 Erdos23Certificate101To102H8Core.B409 symm source3, ← Erdos23Certificate101To102H8Core.fastOK35 Erdos23Certificate101To102H8Core.B409 Erdos23Certificate101To102H8Core.tags409_3, ← Erdos23Certificate101To102H8Core.treeFastOK35 Erdos23Certificate101To102H8Core.B409 Erdos23Certificate101To102H8Core.tags409_3, Erdos23Certificate101To102H8Core.number409_35]
  rw [tagGroup36 Erdos23Certificate101To102H8Core.B409 symm source4, ← Erdos23Certificate101To102H8Core.fastOK36 Erdos23Certificate101To102H8Core.B409 Erdos23Certificate101To102H8Core.tags409_4, ← Erdos23Certificate101To102H8Core.treeFastOK36 Erdos23Certificate101To102H8Core.B409 Erdos23Certificate101To102H8Core.tags409_4, Erdos23Certificate101To102H8Core.number409_36]
  rw [tagGroup37 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_37]
  rw [tagGroup38 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_38]
  rw [tagGroup39 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_39]
  rw [tagGroup40 Erdos23Certificate101To102H8Core.B409 symm source4, Erdos23Certificate101To102H8Core.number409_40]
  rw [tagGroup41 Erdos23Certificate101To102H8Core.B409 symm source4, Erdos23Certificate101To102H8Core.number409_41]
  rw [tagGroup42 Erdos23Certificate101To102H8Core.B409 source6, Erdos23Certificate101To102H8Core.number409_42]
  decide +kernel

end Erdos23Certificate101To102H8


