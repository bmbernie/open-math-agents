import Erdos23Certificate90H8CoreQuad44Data
import Erdos23Certificate90H8CoreSym44Proof
import FlagReplayQuadraticMomentProof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 19000

open Erdos23Enumeration Erd23Core

theorem quadToSym44 (B : Matrix 8) (sym : Symmetric B) (tags : List (RootTag 8))
    (tagsOK : checkFootprintTags B 2 tags = true) : quadFast44 B tags = symFast44 B tags := by
  unfold quadFast44 symFast44
  exact core_gramSquareScore_eq 25 B sym 2 6 _ autos44 vectors44 ranks44
    (core_taggedRepresentative_length B 2 0x1 tags tagsOK)

theorem quadFastOK44 (B : Matrix 8) (sym : Symmetric B) (tags : List (RootTag 8))
    (tagsOK : checkFootprintTags B 2 tags = true) : quadFast44 B tags = tg44 B tags :=
  (quadToSym44 B sym tags tagsOK).trans (symFastOK44 B tags)

end Erdos23Certificate90H8Core
