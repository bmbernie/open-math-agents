import Erdos23Certificate87To88Host100FromTail
import Erdos23Certificate87To88Host101FromTail
import Erdos23Certificate87To88Host102FromTail
import Erdos23Certificate87To88Host103FromTail
import Erdos23Certificate87To88Host104FromTail
import Erdos23Certificate87To88Host105FromTail
import Erdos23Certificate87To88Host106FromTail
import Erdos23Certificate87To88Host107
import Erdos23Certificate87To88Host108
import Erdos23Certificate87To88Host109
import Erdos23Certificate87To88Host110
import Erdos23Certificate87To88Host111
import Erdos23Certificate87To88Host112
import Erdos23Certificate87To88Host113FromTags
import Erdos23Certificate87To88Host114FromTags
import Erdos23Certificate87To88Host115
import Erdos23Certificate87To88Host116
import Erdos23Certificate87To88Host117FromTags
import Erdos23Certificate87To88Host118FromTags
import Erdos23Certificate87To88Host119FromTags

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow100 (i : Fin masks8.size) (lower : 100 ≤ i.val) (upper : i.val < 120) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 100
  · have word : masks8[i.val]?.getD 0 = 0x2466113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked100
  by_cases value : i.val = 101
  · have word : masks8[i.val]?.getD 0 = 0x4036113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked101
  by_cases value : i.val = 102
  · have word : masks8[i.val]?.getD 0 = 0x4236113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked102
  by_cases value : i.val = 103
  · have word : masks8[i.val]?.getD 0 = 0x4436113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked103
  by_cases value : i.val = 104
  · have word : masks8[i.val]?.getD 0 = 0x8236113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked104
  by_cases value : i.val = 105
  · have word : masks8[i.val]?.getD 0 = 0x66113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked105
  by_cases value : i.val = 106
  · have word : masks8[i.val]?.getD 0 = 0x266113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked106
  by_cases value : i.val = 107
  · have word : masks8[i.val]?.getD 0 = 0x866113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked107
  by_cases value : i.val = 108
  · have word : masks8[i.val]?.getD 0 = 0x1866113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked108
  by_cases value : i.val = 109
  · have word : masks8[i.val]?.getD 0 = 0x8066113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked109
  by_cases value : i.val = 110
  · have word : masks8[i.val]?.getD 0 = 0x8266113 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked110
  by_cases value : i.val = 111
  · have word : masks8[i.val]?.getD 0 = 0x313 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked111
  by_cases value : i.val = 112
  · have word : masks8[i.val]?.getD 0 = 0x100313 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked112
  by_cases value : i.val = 113
  · have word : masks8[i.val]?.getD 0 = 0x300313 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked113
  by_cases value : i.val = 114
  · have word : masks8[i.val]?.getD 0 = 0x4100313 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked114
  by_cases value : i.val = 115
  · have word : masks8[i.val]?.getD 0 = 0x713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked115
  by_cases value : i.val = 116
  · have word : masks8[i.val]?.getD 0 = 0x8713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked116
  by_cases value : i.val = 117
  · have word : masks8[i.val]?.getD 0 = 0x208713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked117
  by_cases value : i.val = 118
  · have word : masks8[i.val]?.getD 0 = 0x408713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked118
  have value : i.val = 119 := by omega
  have word : masks8[i.val]?.getD 0 = 0x1008713 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked119

end Erdos23Certificate87To88
