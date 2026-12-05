import Erdos23Certificate87To88Host060
import Erdos23Certificate87To88Host061FromTail
import Erdos23Certificate87To88Host062FromTail
import Erdos23Certificate87To88Host063FromTail
import Erdos23Certificate87To88Host064FromTail
import Erdos23Certificate87To88Host065FromTail
import Erdos23Certificate87To88Host066FromTail
import Erdos23Certificate87To88Host067FromTail
import Erdos23Certificate87To88Host068FromTail
import Erdos23Certificate87To88Host069FromTail
import Erdos23Certificate87To88Host070FromTail
import Erdos23Certificate87To88Host071FromTail
import Erdos23Certificate87To88Host072FromTail
import Erdos23Certificate87To88Host073
import Erdos23Certificate87To88Host074FromTail
import Erdos23Certificate87To88Host075FromTail
import Erdos23Certificate87To88Host076FromTail
import Erdos23Certificate87To88Host077FromTail
import Erdos23Certificate87To88Host078
import Erdos23Certificate87To88Host079FromTail

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow060 (i : Fin masks8.size) (lower : 60 ≤ i.val) (upper : i.val < 80) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 60
  · have word : masks8[i.val]?.getD 0 = 0x4108b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked60
  by_cases value : i.val = 61
  · have word : masks8[i.val]?.getD 0 = 0x204108b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked61
  by_cases value : i.val = 62
  · have word : masks8[i.val]?.getD 0 = 0x8108b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked62
  by_cases value : i.val = 63
  · have word : masks8[i.val]?.getD 0 = 0x208108b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked63
  by_cases value : i.val = 64
  · have word : masks8[i.val]?.getD 0 = 0x408108b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked64
  by_cases value : i.val = 65
  · have word : masks8[i.val]?.getD 0 = 0x808108b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked65
  by_cases value : i.val = 66
  · have word : masks8[i.val]?.getD 0 = 0x408b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked66
  by_cases value : i.val = 67
  · have word : masks8[i.val]?.getD 0 = 0x8408b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked67
  by_cases value : i.val = 68
  · have word : masks8[i.val]?.getD 0 = 0x10408b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked68
  by_cases value : i.val = 69
  · have word : masks8[i.val]?.getD 0 = 0x410408b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked69
  by_cases value : i.val = 70
  · have word : masks8[i.val]?.getD 0 = 0x810408b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked70
  by_cases value : i.val = 71
  · have word : masks8[i.val]?.getD 0 = 0x13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked71
  by_cases value : i.val = 72
  · have word : masks8[i.val]?.getD 0 = 0x113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked72
  by_cases value : i.val = 73
  · have word : masks8[i.val]?.getD 0 = 0x2113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked73
  by_cases value : i.val = 74
  · have word : masks8[i.val]?.getD 0 = 0x82113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked74
  by_cases value : i.val = 75
  · have word : masks8[i.val]?.getD 0 = 0x4082113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked75
  by_cases value : i.val = 76
  · have word : masks8[i.val]?.getD 0 = 0xc082113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked76
  by_cases value : i.val = 77
  · have word : masks8[i.val]?.getD 0 = 0xc084033 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked77
  by_cases value : i.val = 78
  · have word : masks8[i.val]?.getD 0 = 0x182113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked78
  have value : i.val = 79 := by omega
  have word : masks8[i.val]?.getD 0 = 0x382113 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked79

end Erdos23Certificate87To88
