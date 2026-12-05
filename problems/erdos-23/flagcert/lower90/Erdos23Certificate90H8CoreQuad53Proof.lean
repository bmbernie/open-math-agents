import Erdos23Certificate90H8CoreQuad53Data
import Erdos23Certificate90H8CoreSym53Proof
import FlagReplayQuadraticMomentProof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 19000

open Erdos23Enumeration Erd23Core

theorem quadToSym53 (B : Matrix 8) (sym : Symmetric B) (tags : List (RootTag 8))
    (tagsOK : checkFootprintTags B 3 tags = true) : quadFast53 B tags = symFast53 B tags := by
  unfold quadFast53 symFast53
  exact core_gramSquareScore_eq 25 B sym 3 50 _ autos53 vectors53 ranks53
    (core_taggedRepresentative_length B 3 0x0 tags tagsOK)

theorem quadFastOK53 (B : Matrix 8) (sym : Symmetric B) (tags : List (RootTag 8))
    (tagsOK : checkFootprintTags B 3 tags = true) : quadFast53 B tags = tg53 B tags :=
  (quadToSym53 B sym tags tagsOK).trans (symFastOK53 B tags)

end Erdos23Certificate90H8Core
