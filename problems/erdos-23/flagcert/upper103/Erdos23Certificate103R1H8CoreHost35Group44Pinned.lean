import Erdos23Certificate103R1H8CoreData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8CoreBridge
import Erdos23Certificate103R1H8CoreHost35Group44PinnedValues

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

theorem groupValue35_44 : g44 host35 = -22532289925824000000000000 := by
  have h := Erdos23Certificate103R1H8.corePinnedGroup44 host35
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero] at h
  change g44 host35 = pairScorePinned host35 (Erd23Core.matrix 6 0x44b) pairData44 (0 : Fin 8) + (pairScorePinned host35 (Erd23Core.matrix 6 0x44b) pairData44 (1 : Fin 8) + (pairScorePinned host35 (Erd23Core.matrix 6 0x44b) pairData44 (2 : Fin 8) + (pairScorePinned host35 (Erd23Core.matrix 6 0x44b) pairData44 (3 : Fin 8) + (pairScorePinned host35 (Erd23Core.matrix 6 0x44b) pairData44 (4 : Fin 8) + (pairScorePinned host35 (Erd23Core.matrix 6 0x44b) pairData44 (5 : Fin 8) + (pairScorePinned host35 (Erd23Core.matrix 6 0x44b) pairData44 (6 : Fin 8) + (pairScorePinned host35 (Erd23Core.matrix 6 0x44b) pairData44 (7 : Fin 8) + 0))))))) at h
  have hv := congrArg₂ Int.add pin35_44_0 (congrArg₂ Int.add pin35_44_1 (congrArg₂ Int.add pin35_44_2 (congrArg₂ Int.add pin35_44_3 (congrArg₂ Int.add pin35_44_4 (congrArg₂ Int.add pin35_44_5 (congrArg₂ Int.add pin35_44_6 (congrArg₂ Int.add pin35_44_7 ((rfl : (0 : Int) = 0)))))))))
  exact h.trans (hv.trans (by decide +kernel))

end Erdos23Certificate103R1H8Core
