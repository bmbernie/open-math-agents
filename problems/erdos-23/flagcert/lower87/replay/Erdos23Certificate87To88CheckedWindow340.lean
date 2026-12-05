import Erdos23Certificate87To88Host340Fallback
import Erdos23Certificate87To88Host341
import Erdos23Certificate87To88Host342
import Erdos23Certificate87To88Host343
import Erdos23Certificate87To88Host344
import Erdos23Certificate87To88Host345
import Erdos23Certificate87To88Host346
import Erdos23Certificate87To88Host347
import Erdos23Certificate87To88Host348
import Erdos23Certificate87To88Host349
import Erdos23Certificate87To88Host350
import Erdos23Certificate87To88Host351
import Erdos23Certificate87To88Host352
import Erdos23Certificate87To88Host353
import Erdos23Certificate87To88Host354
import Erdos23Certificate87To88Host355
import Erdos23Certificate87To88Host356
import Erdos23Certificate87To88Host357
import Erdos23Certificate87To88Host358
import Erdos23Certificate87To88Host359

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow340 (i : Fin masks8.size) (lower : 340 ≤ i.val) (upper : i.val < 360) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 340
  · have word : masks8[i.val]?.getD 0 = 0x12319b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked340
  by_cases value : i.val = 341
  · have word : masks8[i.val]?.getD 0 = 0x499b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked341
  by_cases value : i.val = 342
  · have word : masks8[i.val]?.getD 0 = 0x2499b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked342
  by_cases value : i.val = 343
  · have word : masks8[i.val]?.getD 0 = 0x4499b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked343
  by_cases value : i.val = 344
  · have word : masks8[i.val]?.getD 0 = 0x12499b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked344
  by_cases value : i.val = 345
  · have word : masks8[i.val]?.getD 0 = 0x20499b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked345
  by_cases value : i.val = 346
  · have word : masks8[i.val]?.getD 0 = 0x22499b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked346
  by_cases value : i.val = 347
  · have word : masks8[i.val]?.getD 0 = 0x60499b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked347
  by_cases value : i.val = 348
  · have word : masks8[i.val]?.getD 0 = 0x80499b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked348
  by_cases value : i.val = 349
  · have word : masks8[i.val]?.getD 0 = 0x84499b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked349
  by_cases value : i.val = 350
  · have word : masks8[i.val]?.getD 0 = 0xa0499b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked350
  by_cases value : i.val = 351
  · have word : masks8[i.val]?.getD 0 = 0xe0499b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked351
  by_cases value : i.val = 352
  · have word : masks8[i.val]?.getD 0 = 0x25b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked352
  by_cases value : i.val = 353
  · have word : masks8[i.val]?.getD 0 = 0x80025b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked353
  by_cases value : i.val = 354
  · have word : masks8[i.val]?.getD 0 = 0xa5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked354
  by_cases value : i.val = 355
  · have word : masks8[i.val]?.getD 0 = 0x20a5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked355
  by_cases value : i.val = 356
  · have word : masks8[i.val]?.getD 0 = 0x40a5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked356
  by_cases value : i.val = 357
  · have word : masks8[i.val]?.getD 0 = 0x100a5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked357
  by_cases value : i.val = 358
  · have word : masks8[i.val]?.getD 0 = 0x200a5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked358
  have value : i.val = 359 := by omega
  have word : masks8[i.val]?.getD 0 = 0x400a5b3 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked359

end Erdos23Certificate87To88
