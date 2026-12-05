import Erdos23Certificate87To88Host180
import Erdos23Certificate87To88Host181
import Erdos23Certificate87To88Host182
import Erdos23Certificate87To88Host183
import Erdos23Certificate87To88Host184
import Erdos23Certificate87To88Host185
import Erdos23Certificate87To88Host186
import Erdos23Certificate87To88Host187
import Erdos23Certificate87To88Host188
import Erdos23Certificate87To88Host189
import Erdos23Certificate87To88Host190
import Erdos23Certificate87To88Host191
import Erdos23Certificate87To88Host192
import Erdos23Certificate87To88Host193
import Erdos23Certificate87To88Host194
import Erdos23Certificate87To88Host195
import Erdos23Certificate87To88Host196
import Erdos23Certificate87To88Host197
import Erdos23Certificate87To88Host198FromTags
import Erdos23Certificate87To88Host199

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow180 (i : Fin masks8.size) (lower : 180 ≤ i.val) (upper : i.val < 200) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 180
  · have word : masks8[i.val]?.getD 0 = 0x6049b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked180
  by_cases value : i.val = 181
  · have word : masks8[i.val]?.getD 0 = 0xc049b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked181
  by_cases value : i.val = 182
  · have word : masks8[i.val]?.getD 0 = 0x50a4873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked182
  by_cases value : i.val = 183
  · have word : masks8[i.val]?.getD 0 = 0xe049b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked183
  by_cases value : i.val = 184
  · have word : masks8[i.val]?.getD 0 = 0xd0a4873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked184
  by_cases value : i.val = 185
  · have word : masks8[i.val]?.getD 0 = 0x61b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked185
  by_cases value : i.val = 186
  · have word : masks8[i.val]?.getD 0 = 0x261b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked186
  by_cases value : i.val = 187
  · have word : masks8[i.val]?.getD 0 = 0x461b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked187
  by_cases value : i.val = 188
  · have word : masks8[i.val]?.getD 0 = 0x861b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked188
  by_cases value : i.val = 189
  · have word : masks8[i.val]?.getD 0 = 0x4261b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked189
  by_cases value : i.val = 190
  · have word : masks8[i.val]?.getD 0 = 0x109b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked190
  by_cases value : i.val = 191
  · have word : masks8[i.val]?.getD 0 = 0x309b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked191
  by_cases value : i.val = 192
  · have word : masks8[i.val]?.getD 0 = 0x509b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked192
  by_cases value : i.val = 193
  · have word : masks8[i.val]?.getD 0 = 0x1109b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked193
  by_cases value : i.val = 194
  · have word : masks8[i.val]?.getD 0 = 0x4309b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked194
  by_cases value : i.val = 195
  · have word : masks8[i.val]?.getD 0 = 0x8109b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked195
  by_cases value : i.val = 196
  · have word : masks8[i.val]?.getD 0 = 0x8509b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked196
  by_cases value : i.val = 197
  · have word : masks8[i.val]?.getD 0 = 0x9109b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked197
  by_cases value : i.val = 198
  · have word : masks8[i.val]?.getD 0 = 0x33 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked198
  have value : i.val = 199 := by omega
  have word : masks8[i.val]?.getD 0 = 0x4033 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked199

end Erdos23Certificate87To88
