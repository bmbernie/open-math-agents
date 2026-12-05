import Erdos23Certificate87To88Host400
import Erdos23Certificate87To88Host401
import Erdos23Certificate87To88Host402
import Erdos23Certificate87To88Host403
import Erdos23Certificate87To88Host404
import Erdos23Certificate87To88Host405
import Erdos23Certificate87To88Host406
import Erdos23Certificate87To88Host407Fallback
import Erdos23Certificate87To88Host408
import Erdos23Certificate87To88Host409Fallback

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow400 (i : Fin masks8.size) (lower : 400 ≤ i.val) (upper : i.val < 410) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 400
  · have word : masks8[i.val]?.getD 0 = 0x92365b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked400
  by_cases value : i.val = 401
  · have word : masks8[i.val]?.getD 0 = 0xc0365b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked401
  by_cases value : i.val = 402
  · have word : masks8[i.val]?.getD 0 = 0xce5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked402
  by_cases value : i.val = 403
  · have word : masks8[i.val]?.getD 0 = 0x2ce5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked403
  by_cases value : i.val = 404
  · have word : masks8[i.val]?.getD 0 = 0x4ce5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked404
  by_cases value : i.val = 405
  · have word : masks8[i.val]?.getD 0 = 0xcce5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked405
  by_cases value : i.val = 406
  · have word : masks8[i.val]?.getD 0 = 0x12ce5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked406
  by_cases value : i.val = 407
  · have word : masks8[i.val]?.getD 0 = 0x32ce5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked407
  by_cases value : i.val = 408
  · have word : masks8[i.val]?.getD 0 = 0x4cce5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked408
  have value : i.val = 409 := by omega
  have word : masks8[i.val]?.getD 0 = 0xccce5b3 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked409

end Erdos23Certificate87To88
