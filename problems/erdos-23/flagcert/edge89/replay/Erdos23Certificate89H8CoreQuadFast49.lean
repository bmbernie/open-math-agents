import Erdos23Certificate89H8CoreTagged
import FlagReplayGramSymmetryProof
import FlagReplayQuadraticMomentProof

namespace Erdos23Certificate89H8Core

open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def quadFast49 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  gramSquareScore 25 B 2 32 8 aut89_49.length
    (taggedRepresentatives tags 0x0) vectors49 ranks49

private theorem symOK49 : checkGramSymmetry 32 8 vectors49 ranks49 aut89_49 = true := by
  decide +kernel

theorem quadFast_eq49 (B : Matrix 8) (symm : Symmetric B) (tags : List (RootTag 8))
    (tagOK : checkFootprintTags B 2 tags = true) :
    quadFast49 B tags = tg49 B tags := by
  unfold quadFast49 tg49
  trans orbitGramRoots 25 B 2 (taggedRepresentatives tags 0x0)
    (shortcutOrbit 32 aut89_49 (denseCoefficient 32 8 vectors49 ranks49))
  · exact core_gramSquareScore_eq 25 B symm 2 8 _ aut89_49 vectors49 ranks49
      (core_taggedRepresentative_length B 2 0x0 tags tagOK)
  · exact congrArg (orbitGramRoots 25 B 2 (taggedRepresentatives tags 0x0))
      (core_shortcutOrbit 32 8 vectors49 ranks49 aut89_49 symOK49)

end Erdos23Certificate89H8Core
