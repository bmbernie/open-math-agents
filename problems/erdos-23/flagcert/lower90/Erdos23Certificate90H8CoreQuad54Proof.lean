import Erdos23Certificate90H8CoreQuad54Data
import Erdos23Certificate90H8CoreSym54Proof
import FlagReplayQuadraticMomentProof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 19000

open Erdos23Enumeration Erd23Core

theorem quadToSym54 (B : Matrix 8) (sym : Symmetric B) (tags : List (RootTag 8))
    (tagsOK : checkFootprintTags B 3 tags = true) : quadFast54 B tags = symFast54 B tags := by
  unfold quadFast54 symFast54
  exact core_gramSquareScore_eq 25 B sym 3 32 _ autos54 vectors54 ranks54
    (core_taggedRepresentative_length B 3 0x1 tags tagsOK)

theorem quadFastOK54 (B : Matrix 8) (sym : Symmetric B) (tags : List (RootTag 8))
    (tagsOK : checkFootprintTags B 3 tags = true) : quadFast54 B tags = tg54 B tags :=
  (quadToSym54 B sym tags tagsOK).trans (symFastOK54 B tags)

end Erdos23Certificate90H8Core
