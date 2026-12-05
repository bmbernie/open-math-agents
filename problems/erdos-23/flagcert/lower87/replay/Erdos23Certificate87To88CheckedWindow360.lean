import Erdos23Certificate87To88Host360
import Erdos23Certificate87To88Host361
import Erdos23Certificate87To88Host362
import Erdos23Certificate87To88Host363
import Erdos23Certificate87To88Host364
import Erdos23Certificate87To88Host365
import Erdos23Certificate87To88Host366
import Erdos23Certificate87To88Host367
import Erdos23Certificate87To88Host368
import Erdos23Certificate87To88Host369
import Erdos23Certificate87To88Host370
import Erdos23Certificate87To88Host371
import Erdos23Certificate87To88Host372
import Erdos23Certificate87To88Host373
import Erdos23Certificate87To88Host374
import Erdos23Certificate87To88Host375
import Erdos23Certificate87To88Host376
import Erdos23Certificate87To88Host377
import Erdos23Certificate87To88Host378
import Erdos23Certificate87To88Host379

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow360 (i : Fin masks8.size) (lower : 360 ≤ i.val) (upper : i.val < 380) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 360
  · have word : masks8[i.val]?.getD 0 = 0x800a5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked360
  by_cases value : i.val = 361
  · have word : masks8[i.val]?.getD 0 = 0x825b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked361
  by_cases value : i.val = 362
  · have word : masks8[i.val]?.getD 0 = 0x20825b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked362
  by_cases value : i.val = 363
  · have word : masks8[i.val]?.getD 0 = 0x40825b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked363
  by_cases value : i.val = 364
  · have word : masks8[i.val]?.getD 0 = 0x80825b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked364
  by_cases value : i.val = 365
  · have word : masks8[i.val]?.getD 0 = 0xc0825b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked365
  by_cases value : i.val = 366
  · have word : masks8[i.val]?.getD 0 = 0x8a5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked366
  by_cases value : i.val = 367
  · have word : masks8[i.val]?.getD 0 = 0x28a5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked367
  by_cases value : i.val = 368
  · have word : masks8[i.val]?.getD 0 = 0x48a5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked368
  by_cases value : i.val = 369
  · have word : masks8[i.val]?.getD 0 = 0x108a5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked369
  by_cases value : i.val = 370
  · have word : masks8[i.val]?.getD 0 = 0x308a5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked370
  by_cases value : i.val = 371
  · have word : masks8[i.val]?.getD 0 = 0x408a5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked371
  by_cases value : i.val = 372
  · have word : masks8[i.val]?.getD 0 = 0x448a5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked372
  by_cases value : i.val = 373
  · have word : masks8[i.val]?.getD 0 = 0x608a5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked373
  by_cases value : i.val = 374
  · have word : masks8[i.val]?.getD 0 = 0xc08a5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked374
  by_cases value : i.val = 375
  · have word : masks8[i.val]?.getD 0 = 0xc48a5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked375
  by_cases value : i.val = 376
  · have word : masks8[i.val]?.getD 0 = 0x1825b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked376
  by_cases value : i.val = 377
  · have word : masks8[i.val]?.getD 0 = 0x3825b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked377
  by_cases value : i.val = 378
  · have word : masks8[i.val]?.getD 0 = 0x21825b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked378
  have value : i.val = 379 := by omega
  have word : masks8[i.val]?.getD 0 = 0x61825b3 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked379

end Erdos23Certificate87To88
