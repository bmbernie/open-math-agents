import Erdos23Certificate100H8SmallCorePilot373Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked373 : score (matrix 8 0x608a5b3) = (170078554955525025730309911479834553600) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B373 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B373 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B373 x y = Erdos23Certificate100H8SmallCore.B373 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B373 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags373_3, Erdos23Certificate100H8SmallCore.tagsOK373_3, Erdos23Certificate100H8SmallCore.valid373_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B373 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags373_4, Erdos23Certificate100H8SmallCore.tagsOK373_4, Erdos23Certificate100H8SmallCore.valid373_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B373 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags373_5, Erdos23Certificate100H8SmallCore.tagsOK373_5, Erdos23Certificate100H8SmallCore.valid373_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B373 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags373_6, Erdos23Certificate100H8SmallCore.tagsOK373_6, Erdos23Certificate100H8SmallCore.valid373_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B373 = (63617827336089836811242195616223161600) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B373 = matrix 8 0x608a5b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x608a5b3
      FlagHosts8.deletionWitnesses[373] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B373 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B373 Erdos23Certificate100H8SmallCore.tags373_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B373 Erdos23Certificate100H8SmallCore.tags373_3, Erdos23Certificate100H8SmallCore.number373_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B373 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B373 Erdos23Certificate100H8SmallCore.tags373_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B373 Erdos23Certificate100H8SmallCore.tags373_3, Erdos23Certificate100H8SmallCore.number373_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B373 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B373 Erdos23Certificate100H8SmallCore.tags373_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B373 Erdos23Certificate100H8SmallCore.tags373_3, Erdos23Certificate100H8SmallCore.number373_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B373 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B373 symm Erdos23Certificate100H8SmallCore.tags373_4 Erdos23Certificate100H8SmallCore.tagsOK373_4, Erdos23Certificate100H8SmallCore.number373_4]
  rw [Erdos23Certificate100H8SmallCore.number373_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B373 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B373 Erdos23Certificate100H8SmallCore.tags373_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B373 Erdos23Certificate100H8SmallCore.tags373_4, Erdos23Certificate100H8SmallCore.number373_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B373 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B373 Erdos23Certificate100H8SmallCore.tags373_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B373 Erdos23Certificate100H8SmallCore.tags373_4, Erdos23Certificate100H8SmallCore.number373_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B373 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B373 Erdos23Certificate100H8SmallCore.tags373_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B373 Erdos23Certificate100H8SmallCore.tags373_4, Erdos23Certificate100H8SmallCore.number373_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B373 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B373 Erdos23Certificate100H8SmallCore.tags373_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B373 Erdos23Certificate100H8SmallCore.tags373_4, Erdos23Certificate100H8SmallCore.number373_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B373 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B373 Erdos23Certificate100H8SmallCore.tags373_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B373 Erdos23Certificate100H8SmallCore.tags373_4, Erdos23Certificate100H8SmallCore.number373_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B373 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B373 Erdos23Certificate100H8SmallCore.tags373_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B373 Erdos23Certificate100H8SmallCore.tags373_4, Erdos23Certificate100H8SmallCore.number373_11]
  rw [Erdos23Certificate100H8SmallCore.number373_12]
  rw [Erdos23Certificate100H8SmallCore.number373_13]
  rw [Erdos23Certificate100H8SmallCore.number373_14]
  rw [Erdos23Certificate100H8SmallCore.number373_15]
  rw [Erdos23Certificate100H8SmallCore.number373_16]
  rw [Erdos23Certificate100H8SmallCore.number373_17]
  rw [Erdos23Certificate100H8SmallCore.number373_18]
  rw [Erdos23Certificate100H8SmallCore.number373_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B373 source6, Erdos23Certificate100H8SmallCore.number373_52]
  decide +kernel

end Erdos23Certificate100H8Small
