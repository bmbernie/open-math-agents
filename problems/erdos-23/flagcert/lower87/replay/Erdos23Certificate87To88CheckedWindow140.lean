import Erdos23Certificate87To88Host140
import Erdos23Certificate87To88Host141
import Erdos23Certificate87To88Host142
import Erdos23Certificate87To88Host143
import Erdos23Certificate87To88Host144
import Erdos23Certificate87To88Host145
import Erdos23Certificate87To88Host146
import Erdos23Certificate87To88Host147
import Erdos23Certificate87To88Host148
import Erdos23Certificate87To88Host149
import Erdos23Certificate87To88Host150
import Erdos23Certificate87To88Host151
import Erdos23Certificate87To88Host152
import Erdos23Certificate87To88Host153
import Erdos23Certificate87To88Host154FromTags
import Erdos23Certificate87To88Host155FromTags
import Erdos23Certificate87To88Host156
import Erdos23Certificate87To88Host157
import Erdos23Certificate87To88Host158
import Erdos23Certificate87To88Host159

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow140 (i : Fin masks8.size) (lower : 140 ≤ i.val) (upper : i.val < 160) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 140
  · have word : masks8[i.val]?.getD 0 = 0x4110713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked140
  by_cases value : i.val = 141
  · have word : masks8[i.val]?.getD 0 = 0x4510713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked141
  by_cases value : i.val = 142
  · have word : masks8[i.val]?.getD 0 = 0x4910713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked142
  by_cases value : i.val = 143
  · have word : masks8[i.val]?.getD 0 = 0x1b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked143
  by_cases value : i.val = 144
  · have word : masks8[i.val]?.getD 0 = 0x8001b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked144
  by_cases value : i.val = 145
  · have word : masks8[i.val]?.getD 0 = 0x9b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked145
  by_cases value : i.val = 146
  · have word : masks8[i.val]?.getD 0 = 0x209b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked146
  by_cases value : i.val = 147
  · have word : masks8[i.val]?.getD 0 = 0x409b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked147
  by_cases value : i.val = 148
  · have word : masks8[i.val]?.getD 0 = 0x1009b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked148
  by_cases value : i.val = 149
  · have word : masks8[i.val]?.getD 0 = 0x4009b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked149
  by_cases value : i.val = 150
  · have word : masks8[i.val]?.getD 0 = 0x8009b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked150
  by_cases value : i.val = 151
  · have word : masks8[i.val]?.getD 0 = 0xc009b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked151
  by_cases value : i.val = 152
  · have word : masks8[i.val]?.getD 0 = 0x9024873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked152
  by_cases value : i.val = 153
  · have word : masks8[i.val]?.getD 0 = 0x11b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked153
  by_cases value : i.val = 154
  · have word : masks8[i.val]?.getD 0 = 0x411b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked154
  by_cases value : i.val = 155
  · have word : masks8[i.val]?.getD 0 = 0x811b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked155
  by_cases value : i.val = 156
  · have word : masks8[i.val]?.getD 0 = 0x1011b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked156
  by_cases value : i.val = 157
  · have word : masks8[i.val]?.getD 0 = 0x2011b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked157
  by_cases value : i.val = 158
  · have word : masks8[i.val]?.getD 0 = 0x8011b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked158
  have value : i.val = 159 := by omega
  have word : masks8[i.val]?.getD 0 = 0x31b13 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked159

end Erdos23Certificate87To88
