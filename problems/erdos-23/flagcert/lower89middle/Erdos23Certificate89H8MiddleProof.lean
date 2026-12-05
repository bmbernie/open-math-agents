import Erdos23Certificate89H8MiddleWindow90
import Erdos23Certificate89H8MiddleWindow105
import Erdos23Certificate89H8MiddleWindow120
import Erdos23Certificate89H8MiddleWindow135
import Erdos23Certificate89H8MiddleWindow150

namespace Erdos23Certificate89H8
open Erd23Core Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 21000


theorem checkedMiddle (i : Fin 61) :
    score (Erdos23Enumeration.matrix 8 (FlagHosts8.masks8[90+i.val]?.getD 0)) < 0 := by
  have within : i.val < 61 := i.isLt
  by_cases lo15 : i.val < 15
  · let j : Fin 15 := ⟨i.val-0, by omega⟩
    have index : 90+j.val = 90+i.val := by dsimp [j]
    simpa only [index] using middleWindow90 j
  by_cases lo30 : i.val < 30
  · let j : Fin 15 := ⟨i.val-15, by omega⟩
    have index : 105+j.val = 90+i.val := by dsimp [j]; omega
    simpa only [index] using middleWindow105 j
  by_cases lo45 : i.val < 45
  · let j : Fin 15 := ⟨i.val-30, by omega⟩
    have index : 120+j.val = 90+i.val := by dsimp [j]; omega
    simpa only [index] using middleWindow120 j
  by_cases lo60 : i.val < 60
  · let j : Fin 15 := ⟨i.val-45, by omega⟩
    have index : 135+j.val = 90+i.val := by dsimp [j]; omega
    simpa only [index] using middleWindow135 j
  let j : Fin 1 := ⟨i.val-60, by omega⟩
  have index : 150+j.val = 90+i.val := by dsimp [j]; omega
  simpa only [index] using middleWindow150 j

end Erdos23Certificate89H8

#print axioms Erdos23Certificate89H8.checkedMiddle
