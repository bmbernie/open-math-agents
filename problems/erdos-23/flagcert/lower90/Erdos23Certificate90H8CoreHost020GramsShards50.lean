import Erdos23Certificate90H8CoreHost020Tags
import Erdos23Certificate90H8CoreTree50Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def shards20_50 : List (List (RootTag 8)) := []
theorem shardsOK20_50 : taggedRepresentatives tags20_4 0xd =
    taggedRepresentatives shards20_50.flatten 0xd := by decide +kernel

end Erdos23Certificate90H8Core
