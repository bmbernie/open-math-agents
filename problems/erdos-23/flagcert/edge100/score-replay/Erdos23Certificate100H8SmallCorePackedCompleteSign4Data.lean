import Erdos23Certificate100H8SmallCorePackedSign4Row0Proof
import Erdos23Certificate100H8SmallCorePackedSign4Row1Proof

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def cachedGramSign4 (order : List (Fin 4)) : Bool :=
  (checkPackedFlagSign 512 16 32276 packedSignVector4_0 order 1 || checkPackedFlagSign 512 16 32276 packedSignVector4_0 order (-1)) && (checkPackedFlagSign 512 16 32276 packedSignVector4_1 order 1 || checkPackedFlagSign 512 16 32276 packedSignVector4_1 order (-1))

theorem gramSign4_eq (orders : List (List (Fin 4))) :
    checkGramSymmetry 512 177 vectors4 ranks4 orders = orders.all cachedGramSign4 := by
  have layout : vectors4 = [(3655813465770654919104, symmetryVector4_0), (1616254586342561301840, symmetryVector4_1)] := rfl
  rw [layout]
  simp only [checkGramSymmetry, List.all_cons, List.all_nil, Bool.and_true,
    checkFlagSign_eq_packed (by decide : 0 < 512) symmetryVector4_0 ranks4 32276 packedSignVector4_0 packSignReadOK4_0,
    checkFlagSign_eq_packed (by decide : 0 < 512) symmetryVector4_1 ranks4 32276 packedSignVector4_1 packSignReadOK4_1]

  rfl

end Erdos23Certificate100H8SmallCore

