import Erdos23Certificate103R1H8Reduction

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

theorem hostChecks_of_windows
    (checkedWindow0 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[0 + j.val]?.getD 0)) < 0)
    (checkedWindow15 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[15 + j.val]?.getD 0)) < 0)
    (checkedWindow30 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[30 + j.val]?.getD 0)) < 0)
    (checkedWindow45 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[45 + j.val]?.getD 0)) < 0)
    (checkedWindow60 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[60 + j.val]?.getD 0)) < 0)
    (checkedWindow75 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[75 + j.val]?.getD 0)) < 0)
    (checkedWindow90 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[90 + j.val]?.getD 0)) < 0)
    (checkedWindow105 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[105 + j.val]?.getD 0)) < 0)
    (checkedWindow120 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[120 + j.val]?.getD 0)) < 0)
    (checkedWindow135 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[135 + j.val]?.getD 0)) < 0)
    (checkedWindow150 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[150 + j.val]?.getD 0)) < 0)
    (checkedWindow165 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[165 + j.val]?.getD 0)) < 0)
    (checkedWindow180 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[180 + j.val]?.getD 0)) < 0)
    (checkedWindow195 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[195 + j.val]?.getD 0)) < 0)
    (checkedWindow210 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[210 + j.val]?.getD 0)) < 0)
    (checkedWindow225 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[225 + j.val]?.getD 0)) < 0)
    (checkedWindow240 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[240 + j.val]?.getD 0)) < 0)
    (checkedWindow255 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[255 + j.val]?.getD 0)) < 0)
    (checkedWindow270 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[270 + j.val]?.getD 0)) < 0)
    (checkedWindow285 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[285 + j.val]?.getD 0)) < 0)
    (checkedWindow300 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[300 + j.val]?.getD 0)) < 0)
    (checkedWindow315 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[315 + j.val]?.getD 0)) < 0)
    (checkedWindow330 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[330 + j.val]?.getD 0)) < 0)
    (checkedWindow345 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[345 + j.val]?.getD 0)) < 0)
    (checkedWindow360 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[360 + j.val]?.getD 0)) < 0)
    (checkedWindow375 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[375 + j.val]?.getD 0)) < 0)
    (checkedWindow390 : ∀ j : Fin 15,
      score (matrix 8 (FlagHosts8.masks8[390 + j.val]?.getD 0)) < 0)
    (checkedWindow405 : ∀ j : Fin 5,
      score (matrix 8 (FlagHosts8.masks8[405 + j.val]?.getD 0)) < 0)
    (i : Fin FlagHosts8.masks8.size) : score (matrix 8 FlagHosts8.masks8[i.val]) < 0 := by
  have hi : i.val < 410 := i.isLt
  by_cases h0 : i.val < 15
  · let j : Fin 15 := ⟨i.val - 0, by omega⟩
    have jval : 0 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow0 j
  by_cases h15 : i.val < 30
  · let j : Fin 15 := ⟨i.val - 15, by omega⟩
    have jval : 15 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow15 j
  by_cases h30 : i.val < 45
  · let j : Fin 15 := ⟨i.val - 30, by omega⟩
    have jval : 30 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow30 j
  by_cases h45 : i.val < 60
  · let j : Fin 15 := ⟨i.val - 45, by omega⟩
    have jval : 45 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow45 j
  by_cases h60 : i.val < 75
  · let j : Fin 15 := ⟨i.val - 60, by omega⟩
    have jval : 60 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow60 j
  by_cases h75 : i.val < 90
  · let j : Fin 15 := ⟨i.val - 75, by omega⟩
    have jval : 75 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow75 j
  by_cases h90 : i.val < 105
  · let j : Fin 15 := ⟨i.val - 90, by omega⟩
    have jval : 90 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow90 j
  by_cases h105 : i.val < 120
  · let j : Fin 15 := ⟨i.val - 105, by omega⟩
    have jval : 105 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow105 j
  by_cases h120 : i.val < 135
  · let j : Fin 15 := ⟨i.val - 120, by omega⟩
    have jval : 120 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow120 j
  by_cases h135 : i.val < 150
  · let j : Fin 15 := ⟨i.val - 135, by omega⟩
    have jval : 135 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow135 j
  by_cases h150 : i.val < 165
  · let j : Fin 15 := ⟨i.val - 150, by omega⟩
    have jval : 150 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow150 j
  by_cases h165 : i.val < 180
  · let j : Fin 15 := ⟨i.val - 165, by omega⟩
    have jval : 165 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow165 j
  by_cases h180 : i.val < 195
  · let j : Fin 15 := ⟨i.val - 180, by omega⟩
    have jval : 180 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow180 j
  by_cases h195 : i.val < 210
  · let j : Fin 15 := ⟨i.val - 195, by omega⟩
    have jval : 195 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow195 j
  by_cases h210 : i.val < 225
  · let j : Fin 15 := ⟨i.val - 210, by omega⟩
    have jval : 210 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow210 j
  by_cases h225 : i.val < 240
  · let j : Fin 15 := ⟨i.val - 225, by omega⟩
    have jval : 225 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow225 j
  by_cases h240 : i.val < 255
  · let j : Fin 15 := ⟨i.val - 240, by omega⟩
    have jval : 240 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow240 j
  by_cases h255 : i.val < 270
  · let j : Fin 15 := ⟨i.val - 255, by omega⟩
    have jval : 255 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow255 j
  by_cases h270 : i.val < 285
  · let j : Fin 15 := ⟨i.val - 270, by omega⟩
    have jval : 270 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow270 j
  by_cases h285 : i.val < 300
  · let j : Fin 15 := ⟨i.val - 285, by omega⟩
    have jval : 285 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow285 j
  by_cases h300 : i.val < 315
  · let j : Fin 15 := ⟨i.val - 300, by omega⟩
    have jval : 300 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow300 j
  by_cases h315 : i.val < 330
  · let j : Fin 15 := ⟨i.val - 315, by omega⟩
    have jval : 315 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow315 j
  by_cases h330 : i.val < 345
  · let j : Fin 15 := ⟨i.val - 330, by omega⟩
    have jval : 330 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow330 j
  by_cases h345 : i.val < 360
  · let j : Fin 15 := ⟨i.val - 345, by omega⟩
    have jval : 345 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow345 j
  by_cases h360 : i.val < 375
  · let j : Fin 15 := ⟨i.val - 360, by omega⟩
    have jval : 360 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow360 j
  by_cases h375 : i.val < 390
  · let j : Fin 15 := ⟨i.val - 375, by omega⟩
    have jval : 375 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow375 j
  by_cases h390 : i.val < 405
  · let j : Fin 15 := ⟨i.val - 390, by omega⟩
    have jval : 390 + j.val = i.val := by dsimp [j] <;> omega
    simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow390 j
  let j : Fin 5 := ⟨i.val - 405, by omega⟩
  have jval : 405 + j.val = i.val := by dsimp [j] <;> omega
  simpa only [jval, Array.getElem?_eq_getElem i.isLt, Option.getD_some] using checkedWindow405 j

end Erdos23Certificate103R1H8

#print axioms Erdos23Certificate103R1H8.hostChecks_of_windows
