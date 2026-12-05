import Erdos23Certificate90H8CoreLeaf2
import FlagReplayPlainOrbit

namespace Erdos23Certificate90H8Core

def fastPlain2Pure (B : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) : Int :=
  Erd23Core.plainOrbitFromTags tags 0 5 autos2.length (data2 B)

end Erdos23Certificate90H8Core
