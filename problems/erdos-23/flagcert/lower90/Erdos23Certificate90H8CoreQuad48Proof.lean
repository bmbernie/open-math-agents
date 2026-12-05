import Erdos23Certificate90H8CoreQuad48Data
import Erdos23Certificate90H8CoreSym48Proof
import FlagReplayQuadraticMomentProof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 19000

open Erdos23Enumeration Erd23Core

theorem quadToSym48 (B : Matrix 8) (sym : Symmetric B) (tags : List (RootTag 8))
    (tagsOK : checkFootprintTags B 3 tags = true) : quadFast48 B tags = symFast48 B tags := by
  unfold quadFast48 symFast48
  rw [packCoeffOK48]
  exact core_gramSquareScore_eq 25 B sym 3 12 _ autos48 vectors48 ranks48
    (core_taggedRepresentative_length B 3 0x3 tags tagsOK)

theorem quadFastOK48 (B : Matrix 8) (sym : Symmetric B) (tags : List (RootTag 8))
    (tagsOK : checkFootprintTags B 3 tags = true) : quadFast48 B tags = fast48 B tags :=
  (quadToSym48 B sym tags tagsOK).trans (symFastOK48 B tags)

end Erdos23Certificate90H8Core
