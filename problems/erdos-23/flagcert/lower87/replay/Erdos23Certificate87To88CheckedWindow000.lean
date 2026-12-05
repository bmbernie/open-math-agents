import Erdos23Certificate87To88Host000
import Erdos23Certificate87To88Host001FromCore
import Erdos23Certificate87To88Host002FromSlices
import Erdos23Certificate87To88Host003
import Erdos23Certificate87To88Host004FromTail
import Erdos23Certificate87To88Host005FromTail
import Erdos23Certificate87To88Host006FromTail
import Erdos23Certificate87To88Host007FromTail
import Erdos23Certificate87To88Host008FromTail
import Erdos23Certificate87To88Host009FromTail
import Erdos23Certificate87To88Host010FromTail
import Erdos23Certificate87To88Host011FromTail
import Erdos23Certificate87To88Host012FromTail
import Erdos23Certificate87To88Host013FromTail
import Erdos23Certificate87To88Host014FromTail
import Erdos23Certificate87To88Host015FromTail
import Erdos23Certificate87To88Host016FromTail
import Erdos23Certificate87To88Host017FromTail
import Erdos23Certificate87To88Host018FromTail
import Erdos23Certificate87To88Host019FromTail

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow000 (i : Fin masks8.size) (lower : 0 ≤ i.val) (upper : i.val < 20) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 0
  · have word : masks8[i.val]?.getD 0 = 0x0 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked0
  by_cases value : i.val = 1
  · have word : masks8[i.val]?.getD 0 = 0x1 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked1
  by_cases value : i.val = 2
  · have word : masks8[i.val]?.getD 0 = 0x21 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked2
  by_cases value : i.val = 3
  · have word : masks8[i.val]?.getD 0 = 0x4021 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked3
  by_cases value : i.val = 4
  · have word : masks8[i.val]?.getD 0 = 0x8004021 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked4
  by_cases value : i.val = 5
  · have word : masks8[i.val]?.getD 0 = 0xc021 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked5
  by_cases value : i.val = 6
  · have word : masks8[i.val]?.getD 0 = 0x20c021 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked6
  by_cases value : i.val = 7
  · have word : masks8[i.val]?.getD 0 = 0x40c021 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked7
  by_cases value : i.val = 8
  · have word : masks8[i.val]?.getD 0 = 0x80c021 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked8
  by_cases value : i.val = 9
  · have word : masks8[i.val]?.getD 0 = 0x61 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked9
  by_cases value : i.val = 10
  · have word : masks8[i.val]?.getD 0 = 0x461 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked10
  by_cases value : i.val = 11
  · have word : masks8[i.val]?.getD 0 = 0x8461 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked11
  by_cases value : i.val = 12
  · have word : masks8[i.val]?.getD 0 = 0x208461 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked12
  by_cases value : i.val = 13
  · have word : masks8[i.val]?.getD 0 = 0x408461 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked13
  by_cases value : i.val = 14
  · have word : masks8[i.val]?.getD 0 = 0x808461 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked14
  by_cases value : i.val = 15
  · have word : masks8[i.val]?.getD 0 = 0x10461 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked15
  by_cases value : i.val = 16
  · have word : masks8[i.val]?.getD 0 = 0x410461 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked16
  by_cases value : i.val = 17
  · have word : masks8[i.val]?.getD 0 = 0x810461 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked17
  by_cases value : i.val = 18
  · have word : masks8[i.val]?.getD 0 = 0x2010461 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked18
  have value : i.val = 19 := by omega
  have word : masks8[i.val]?.getD 0 = 0x8010461 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked19

end Erdos23Certificate87To88
