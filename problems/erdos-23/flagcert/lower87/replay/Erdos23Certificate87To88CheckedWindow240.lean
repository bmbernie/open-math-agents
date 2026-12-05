import Erdos23Certificate87To88Host240
import Erdos23Certificate87To88Host241
import Erdos23Certificate87To88Host242
import Erdos23Certificate87To88Host243
import Erdos23Certificate87To88Host244
import Erdos23Certificate87To88Host245FromTags
import Erdos23Certificate87To88Host246FromTags
import Erdos23Certificate87To88Host247FromTags
import Erdos23Certificate87To88Host248
import Erdos23Certificate87To88Host249FromTags
import Erdos23Certificate87To88Host250
import Erdos23Certificate87To88Host251FromTags
import Erdos23Certificate87To88Host252
import Erdos23Certificate87To88Host253
import Erdos23Certificate87To88Host254FromTags
import Erdos23Certificate87To88Host255FromTags
import Erdos23Certificate87To88Host256
import Erdos23Certificate87To88Host257FromTags
import Erdos23Certificate87To88Host258FromTags
import Erdos23Certificate87To88Host259

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow240 (i : Fin masks8.size) (lower : 240 ≤ i.val) (upper : i.val < 260) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 240
  · have word : masks8[i.val]?.getD 0 = 0x1020873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked240
  by_cases value : i.val = 241
  · have word : masks8[i.val]?.getD 0 = 0x2020873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked241
  by_cases value : i.val = 242
  · have word : masks8[i.val]?.getD 0 = 0x4020873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked242
  by_cases value : i.val = 243
  · have word : masks8[i.val]?.getD 0 = 0x80873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked243
  by_cases value : i.val = 244
  · have word : masks8[i.val]?.getD 0 = 0x2080873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked244
  by_cases value : i.val = 245
  · have word : masks8[i.val]?.getD 0 = 0x4080873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked245
  by_cases value : i.val = 246
  · have word : masks8[i.val]?.getD 0 = 0x8080873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked246
  by_cases value : i.val = 247
  · have word : masks8[i.val]?.getD 0 = 0x2073 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked247
  by_cases value : i.val = 248
  · have word : masks8[i.val]?.getD 0 = 0x82073 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked248
  by_cases value : i.val = 249
  · have word : masks8[i.val]?.getD 0 = 0x2082073 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked249
  by_cases value : i.val = 250
  · have word : masks8[i.val]?.getD 0 = 0x4082073 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked250
  by_cases value : i.val = 251
  · have word : masks8[i.val]?.getD 0 = 0x8082073 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked251
  by_cases value : i.val = 252
  · have word : masks8[i.val]?.getD 0 = 0x4073 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked252
  by_cases value : i.val = 253
  · have word : masks8[i.val]?.getD 0 = 0x84073 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked253
  by_cases value : i.val = 254
  · have word : masks8[i.val]?.getD 0 = 0x2084073 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked254
  by_cases value : i.val = 255
  · have word : masks8[i.val]?.getD 0 = 0x4084073 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked255
  by_cases value : i.val = 256
  · have word : masks8[i.val]?.getD 0 = 0x104073 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked256
  by_cases value : i.val = 257
  · have word : masks8[i.val]?.getD 0 = 0x4104073 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked257
  by_cases value : i.val = 258
  · have word : masks8[i.val]?.getD 0 = 0x8104073 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked258
  have value : i.val = 259 := by omega
  have word : masks8[i.val]?.getD 0 = 0x4873 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked259

end Erdos23Certificate87To88
