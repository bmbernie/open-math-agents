import Erdos23Certificate100H8SmallCorePackedCompleteSign4
import FlagReplayGramSymmetryProof
import FlagReplayQuadraticMomentProof

namespace Erdos23Certificate100H8SmallCore

open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def quadFast4 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  gramSquareScore 25 B 4 512 177 autos4.length
    (taggedRepresentatives tags 0x0) vectors4 ranks4

theorem quadFast_eq4 (B : Matrix 8) (symm : Symmetric B) (tags : List (RootTag 8))
    (tagOK : checkFootprintTags B 4 tags = true) :
    quadFast4 B tags = tg4 B tags := by
  unfold quadFast4 tg4
  trans orbitGramRoots 25 B 4 (taggedRepresentatives tags 0x0)
    (shortcutOrbit 512 autos4 (denseCoefficient 512 177 vectors4 ranks4))
  · exact core_gramSquareScore_eq 25 B symm 4 177 _ autos4 vectors4 ranks4
      (core_taggedRepresentative_length B 4 0x0 tags tagOK)
  · exact congrArg (orbitGramRoots 25 B 4 (taggedRepresentatives tags 0x0))
      (core_shortcutOrbit 512 177 vectors4 ranks4 autos4 quadSym4)

end Erdos23Certificate100H8SmallCore
