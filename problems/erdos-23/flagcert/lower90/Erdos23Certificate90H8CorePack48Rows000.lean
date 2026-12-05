import Erdos23Certificate90H8CorePack48Inputs

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem rowOK48_0 (i : Fin 8) : packed48[i.val+0]?.getD 0 =
    packedGramRowCached vectors48 packInput48 (i.val+0) + 0x438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40 := by
  fin_cases i <;> decide +kernel

end Erdos23Certificate90H8Core
