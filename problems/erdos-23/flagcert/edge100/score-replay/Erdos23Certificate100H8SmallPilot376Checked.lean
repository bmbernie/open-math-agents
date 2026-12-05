import Erdos23Certificate100H8SmallCorePilot376Arithmetic

namespace Erdos23Certificate100H8Small
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration

theorem smallChecked376 : score (matrix 8 0x1825b3) = (-647900973338065732811558040765191930880) := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate100H8SmallCore.B376 = _
  have symm : Symmetric Erdos23Certificate100H8SmallCore.B376 := by
    change ∀ x y : Fin 8, Erdos23Certificate100H8SmallCore.B376 x y = Erdos23Certificate100H8SmallCore.B376 y x
    decide +kernel
  let source3 : RootTagSource Erdos23Certificate100H8SmallCore.B376 3 Erdos23Certificate100H8SmallTags.models3 :=
    ⟨Erdos23Certificate100H8SmallCore.tags376_3, Erdos23Certificate100H8SmallCore.tagsOK376_3, Erdos23Certificate100H8SmallCore.valid376_3⟩
  let source4 : RootTagSource Erdos23Certificate100H8SmallCore.B376 4 Erdos23Certificate100H8SmallTags.models4 :=
    ⟨Erdos23Certificate100H8SmallCore.tags376_4, Erdos23Certificate100H8SmallCore.tagsOK376_4, Erdos23Certificate100H8SmallCore.valid376_4⟩
  let source5 : RootTagSource Erdos23Certificate100H8SmallCore.B376 5 Erdos23Certificate100H8SmallTags.models5 :=
    ⟨Erdos23Certificate100H8SmallCore.tags376_5, Erdos23Certificate100H8SmallCore.tagsOK376_5, Erdos23Certificate100H8SmallCore.valid376_5⟩
  let source6 : RootTagSource Erdos23Certificate100H8SmallCore.B376 6 Erdos23Certificate100H8SmallTags.models6 :=
    ⟨Erdos23Certificate100H8SmallCore.tags376_6, Erdos23Certificate100H8SmallCore.tagsOK376_6, Erdos23Certificate100H8SmallCore.valid376_6⟩
  have wide : rawGroup0 Erdos23Certificate100H8SmallCore.B376 = (314169066846526413047074737665142758400) := by
    have B_eq : Erdos23Certificate100H8SmallCore.B376 = matrix 8 0x1825b3 := by
      rw [← packedMatrix_eq]
      funext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    rw [B_eq, rawGroup0, Erdos23Certificate100H8SmallWide7.score8_eq_lookup 0x1825b3
      FlagHosts8.deletionWitnesses[376] (by decide +kernel) Erdos23Certificate100H8SmallWide7.valuesChecked]
    decide +kernel
  rw [score_eq_groups, wide]
  rw [tagGroup1 Erdos23Certificate100H8SmallCore.B376 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK1 Erdos23Certificate100H8SmallCore.B376 Erdos23Certificate100H8SmallCore.tags376_3, ← Erdos23Certificate100H8SmallCore.treeFastOK1 Erdos23Certificate100H8SmallCore.B376 Erdos23Certificate100H8SmallCore.tags376_3, Erdos23Certificate100H8SmallCore.number376_1]
  rw [tagGroup2 Erdos23Certificate100H8SmallCore.B376 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK2 Erdos23Certificate100H8SmallCore.B376 Erdos23Certificate100H8SmallCore.tags376_3, ← Erdos23Certificate100H8SmallCore.treeFastOK2 Erdos23Certificate100H8SmallCore.B376 Erdos23Certificate100H8SmallCore.tags376_3, Erdos23Certificate100H8SmallCore.number376_2]
  rw [tagGroup3 Erdos23Certificate100H8SmallCore.B376 symm source3, ← Erdos23Certificate100H8SmallCore.fastOK3 Erdos23Certificate100H8SmallCore.B376 Erdos23Certificate100H8SmallCore.tags376_3, ← Erdos23Certificate100H8SmallCore.treeFastOK3 Erdos23Certificate100H8SmallCore.B376 Erdos23Certificate100H8SmallCore.tags376_3, Erdos23Certificate100H8SmallCore.number376_3]
  rw [tagGroup4 Erdos23Certificate100H8SmallCore.B376 symm source4, ← Erdos23Certificate100H8SmallCore.quadFast_eq4 Erdos23Certificate100H8SmallCore.B376 symm Erdos23Certificate100H8SmallCore.tags376_4 Erdos23Certificate100H8SmallCore.tagsOK376_4, Erdos23Certificate100H8SmallCore.number376_4]
  rw [Erdos23Certificate100H8SmallCore.number376_5]
  rw [tagGroup6 Erdos23Certificate100H8SmallCore.B376 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK6 Erdos23Certificate100H8SmallCore.B376 Erdos23Certificate100H8SmallCore.tags376_4, ← Erdos23Certificate100H8SmallCore.treeFastOK6 Erdos23Certificate100H8SmallCore.B376 Erdos23Certificate100H8SmallCore.tags376_4, Erdos23Certificate100H8SmallCore.number376_6]
  rw [tagGroup7 Erdos23Certificate100H8SmallCore.B376 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK7 Erdos23Certificate100H8SmallCore.B376 Erdos23Certificate100H8SmallCore.tags376_4, ← Erdos23Certificate100H8SmallCore.treeFastOK7 Erdos23Certificate100H8SmallCore.B376 Erdos23Certificate100H8SmallCore.tags376_4, Erdos23Certificate100H8SmallCore.number376_7]
  rw [tagGroup8 Erdos23Certificate100H8SmallCore.B376 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK8 Erdos23Certificate100H8SmallCore.B376 Erdos23Certificate100H8SmallCore.tags376_4, ← Erdos23Certificate100H8SmallCore.treeFastOK8 Erdos23Certificate100H8SmallCore.B376 Erdos23Certificate100H8SmallCore.tags376_4, Erdos23Certificate100H8SmallCore.number376_8]
  rw [tagGroup9 Erdos23Certificate100H8SmallCore.B376 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK9 Erdos23Certificate100H8SmallCore.B376 Erdos23Certificate100H8SmallCore.tags376_4, ← Erdos23Certificate100H8SmallCore.treeFastOK9 Erdos23Certificate100H8SmallCore.B376 Erdos23Certificate100H8SmallCore.tags376_4, Erdos23Certificate100H8SmallCore.number376_9]
  rw [tagGroup10 Erdos23Certificate100H8SmallCore.B376 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK10 Erdos23Certificate100H8SmallCore.B376 Erdos23Certificate100H8SmallCore.tags376_4, ← Erdos23Certificate100H8SmallCore.treeFastOK10 Erdos23Certificate100H8SmallCore.B376 Erdos23Certificate100H8SmallCore.tags376_4, Erdos23Certificate100H8SmallCore.number376_10]
  rw [tagGroup11 Erdos23Certificate100H8SmallCore.B376 symm source4, ← Erdos23Certificate100H8SmallCore.fastOK11 Erdos23Certificate100H8SmallCore.B376 Erdos23Certificate100H8SmallCore.tags376_4, ← Erdos23Certificate100H8SmallCore.treeFastOK11 Erdos23Certificate100H8SmallCore.B376 Erdos23Certificate100H8SmallCore.tags376_4, Erdos23Certificate100H8SmallCore.number376_11]
  rw [Erdos23Certificate100H8SmallCore.number376_12]
  rw [Erdos23Certificate100H8SmallCore.number376_13]
  rw [Erdos23Certificate100H8SmallCore.number376_14]
  rw [Erdos23Certificate100H8SmallCore.number376_15]
  rw [Erdos23Certificate100H8SmallCore.number376_16]
  rw [Erdos23Certificate100H8SmallCore.number376_17]
  rw [Erdos23Certificate100H8SmallCore.number376_18]
  rw [Erdos23Certificate100H8SmallCore.number376_19]
  rw [tagGroup20 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_20]
  rw [tagGroup21 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_21]
  rw [tagGroup22 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_22]
  rw [tagGroup23 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_23]
  rw [tagGroup24 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_24]
  rw [tagGroup25 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_25]
  rw [tagGroup26 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_26]
  rw [tagGroup27 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_27]
  rw [tagGroup28 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_28]
  rw [tagGroup29 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_29]
  rw [tagGroup30 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_30]
  rw [tagGroup31 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_31]
  rw [tagGroup32 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_32]
  rw [tagGroup33 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_33]
  rw [tagGroup34 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_34]
  rw [tagGroup35 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_35]
  rw [tagGroup36 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_36]
  rw [tagGroup37 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_37]
  rw [tagGroup38 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_38]
  rw [tagGroup39 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_39]
  rw [tagGroup40 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_40]
  rw [tagGroup41 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_41]
  rw [tagGroup42 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_42]
  rw [tagGroup43 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_43]
  rw [tagGroup44 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_44]
  rw [tagGroup45 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_45]
  rw [tagGroup46 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_46]
  rw [tagGroup47 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_47]
  rw [tagGroup48 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_48]
  rw [tagGroup49 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_49]
  rw [tagGroup50 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_50]
  rw [tagGroup51 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_51]
  rw [tagGroup52 Erdos23Certificate100H8SmallCore.B376 source6, Erdos23Certificate100H8SmallCore.number376_52]
  decide +kernel

end Erdos23Certificate100H8Small
