import Erdos23Certificate87To88Host020FromTail
import Erdos23Certificate87To88Host021FromTail
import Erdos23Certificate87To88Host022FromTail
import Erdos23Certificate87To88Host023
import Erdos23Certificate87To88Host024FromTail
import Erdos23Certificate87To88Host025FromTail
import Erdos23Certificate87To88Host026FromTail
import Erdos23Certificate87To88Host027FromTail
import Erdos23Certificate87To88Host028FromTail
import Erdos23Certificate87To88Host029FromTail
import Erdos23Certificate87To88Host030FromTail
import Erdos23Certificate87To88Host031FromTail
import Erdos23Certificate87To88Host032FromTail
import Erdos23Certificate87To88Host033FromTail
import Erdos23Certificate87To88Host034FromTail
import Erdos23Certificate87To88Host035FromTags
import Erdos23Certificate87To88Host036FromTail
import Erdos23Certificate87To88Host037FromTail
import Erdos23Certificate87To88Host038FromTail
import Erdos23Certificate87To88Host039FromTail

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow020 (i : Fin masks8.size) (lower : 20 ≤ i.val) (upper : i.val < 40) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 20
  · have word : masks8[i.val]?.getD 0 = 0x20461 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked20
  by_cases value : i.val = 21
  · have word : masks8[i.val]?.getD 0 = 0x820461 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked21
  by_cases value : i.val = 22
  · have word : masks8[i.val]?.getD 0 = 0x1020461 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked22
  by_cases value : i.val = 23
  · have word : masks8[i.val]?.getD 0 = 0x861 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked23
  by_cases value : i.val = 24
  · have word : masks8[i.val]?.getD 0 = 0x20861 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked24
  by_cases value : i.val = 25
  · have word : masks8[i.val]?.getD 0 = 0x1020861 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked25
  by_cases value : i.val = 26
  · have word : masks8[i.val]?.getD 0 = 0x2020861 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked26
  by_cases value : i.val = 27
  · have word : masks8[i.val]?.getD 0 = 0x80861 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked27
  by_cases value : i.val = 28
  · have word : masks8[i.val]?.getD 0 = 0x4080861 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked28
  by_cases value : i.val = 29
  · have word : masks8[i.val]?.getD 0 = 0x1061 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked29
  by_cases value : i.val = 30
  · have word : masks8[i.val]?.getD 0 = 0x3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked30
  by_cases value : i.val = 31
  · have word : masks8[i.val]?.getD 0 = 0xb :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked31
  by_cases value : i.val = 32
  · have word : masks8[i.val]?.getD 0 = 0x4b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked32
  by_cases value : i.val = 33
  · have word : masks8[i.val]?.getD 0 = 0x44b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked33
  by_cases value : i.val = 34
  · have word : masks8[i.val]?.getD 0 = 0x844b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked34
  by_cases value : i.val = 35
  · have word : masks8[i.val]?.getD 0 = 0x20844b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked35
  by_cases value : i.val = 36
  · have word : masks8[i.val]?.getD 0 = 0x40844b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked36
  by_cases value : i.val = 37
  · have word : masks8[i.val]?.getD 0 = 0x1044b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked37
  by_cases value : i.val = 38
  · have word : masks8[i.val]?.getD 0 = 0x41044b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked38
  have value : i.val = 39 := by omega
  have word : masks8[i.val]?.getD 0 = 0x81044b :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked39

end Erdos23Certificate87To88
