import Erdos23Certificate87To88Host080FromTail
import Erdos23Certificate87To88Host081FromTail
import Erdos23Certificate87To88Host082FromTail
import Erdos23Certificate87To88Host083FromTail
import Erdos23Certificate87To88Host084FromTail
import Erdos23Certificate87To88Host085FromTail
import Erdos23Certificate87To88Host086FromTail
import Erdos23Certificate87To88Host087FromTail
import Erdos23Certificate87To88Host088FromTail
import Erdos23Certificate87To88Host089FromTail
import Erdos23Certificate87To88Host090FromTail
import Erdos23Certificate87To88Host091FromTail
import Erdos23Certificate87To88Host092FromTail
import Erdos23Certificate87To88Host093FromTail
import Erdos23Certificate87To88Host094FromTail
import Erdos23Certificate87To88Host095FromTail
import Erdos23Certificate87To88Host096FromTail
import Erdos23Certificate87To88Host097FromTail
import Erdos23Certificate87To88Host098FromTail
import Erdos23Certificate87To88Host099FromTail

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow080 (i : Fin masks8.size) (lower : 80 ≤ i.val) (upper : i.val < 100) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 80
  · have word : masks8[i.val]?.getD 0 = 0xd82113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked80
  by_cases value : i.val = 81
  · have word : masks8[i.val]?.getD 0 = 0x1982113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked81
  by_cases value : i.val = 82
  · have word : masks8[i.val]?.getD 0 = 0x6113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked82
  by_cases value : i.val = 83
  · have word : masks8[i.val]?.getD 0 = 0x8006113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked83
  by_cases value : i.val = 84
  · have word : masks8[i.val]?.getD 0 = 0xe113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked84
  by_cases value : i.val = 85
  · have word : masks8[i.val]?.getD 0 = 0x20e113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked85
  by_cases value : i.val = 86
  · have word : masks8[i.val]?.getD 0 = 0x40e113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked86
  by_cases value : i.val = 87
  · have word : masks8[i.val]?.getD 0 = 0x100e113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked87
  by_cases value : i.val = 88
  · have word : masks8[i.val]?.getD 0 = 0x400e113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked88
  by_cases value : i.val = 89
  · have word : masks8[i.val]?.getD 0 = 0x800e113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked89
  by_cases value : i.val = 90
  · have word : masks8[i.val]?.getD 0 = 0x840e113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked90
  by_cases value : i.val = 91
  · have word : masks8[i.val]?.getD 0 = 0xc00e113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked91
  by_cases value : i.val = 92
  · have word : masks8[i.val]?.getD 0 = 0x36113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked92
  by_cases value : i.val = 93
  · have word : masks8[i.val]?.getD 0 = 0x236113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked93
  by_cases value : i.val = 94
  · have word : masks8[i.val]?.getD 0 = 0x436113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked94
  by_cases value : i.val = 95
  · have word : masks8[i.val]?.getD 0 = 0xc36113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked95
  by_cases value : i.val = 96
  · have word : masks8[i.val]?.getD 0 = 0x1036113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked96
  by_cases value : i.val = 97
  · have word : masks8[i.val]?.getD 0 = 0x1236113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked97
  by_cases value : i.val = 98
  · have word : masks8[i.val]?.getD 0 = 0x1836113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked98
  have value : i.val = 99 := by omega
  have word : masks8[i.val]?.getD 0 = 0x3036113 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked99

end Erdos23Certificate87To88
