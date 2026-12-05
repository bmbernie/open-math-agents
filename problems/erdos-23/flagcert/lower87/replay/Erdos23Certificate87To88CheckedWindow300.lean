import Erdos23Certificate87To88Host300
import Erdos23Certificate87To88Host301
import Erdos23Certificate87To88Host302
import Erdos23Certificate87To88Host303
import Erdos23Certificate87To88Host304
import Erdos23Certificate87To88Host305
import Erdos23Certificate87To88Host306
import Erdos23Certificate87To88Host307
import Erdos23Certificate87To88Host308
import Erdos23Certificate87To88Host309
import Erdos23Certificate87To88Host310
import Erdos23Certificate87To88Host311
import Erdos23Certificate87To88Host312
import Erdos23Certificate87To88Host313
import Erdos23Certificate87To88Host314
import Erdos23Certificate87To88Host315FromTags
import Erdos23Certificate87To88Host316FromTags
import Erdos23Certificate87To88Host317FromTags
import Erdos23Certificate87To88Host318FromTags
import Erdos23Certificate87To88Host319FromTags

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow300 (i : Fin masks8.size) (lower : 300 ≤ i.val) (upper : i.val < 320) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 300
  · have word : masks8[i.val]?.getD 0 = 0x4085b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked300
  by_cases value : i.val = 301
  · have word : masks8[i.val]?.getD 0 = 0x10085b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked301
  by_cases value : i.val = 302
  · have word : masks8[i.val]?.getD 0 = 0x40085b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked302
  by_cases value : i.val = 303
  · have word : masks8[i.val]?.getD 0 = 0x105b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked303
  by_cases value : i.val = 304
  · have word : masks8[i.val]?.getD 0 = 0x4105b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked304
  by_cases value : i.val = 305
  · have word : masks8[i.val]?.getD 0 = 0x8105b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked305
  by_cases value : i.val = 306
  · have word : masks8[i.val]?.getD 0 = 0x10105b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked306
  by_cases value : i.val = 307
  · have word : masks8[i.val]?.getD 0 = 0x40105b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked307
  by_cases value : i.val = 308
  · have word : masks8[i.val]?.getD 0 = 0x80105b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked308
  by_cases value : i.val = 309
  · have word : masks8[i.val]?.getD 0 = 0x405b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked309
  by_cases value : i.val = 310
  · have word : masks8[i.val]?.getD 0 = 0x20405b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked310
  by_cases value : i.val = 311
  · have word : masks8[i.val]?.getD 0 = 0x40405b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked311
  by_cases value : i.val = 312
  · have word : masks8[i.val]?.getD 0 = 0x1005b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked312
  by_cases value : i.val = 313
  · have word : masks8[i.val]?.getD 0 = 0x41005b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked313
  by_cases value : i.val = 314
  · have word : masks8[i.val]?.getD 0 = 0x81005b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked314
  by_cases value : i.val = 315
  · have word : masks8[i.val]?.getD 0 = 0x9b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked315
  by_cases value : i.val = 316
  · have word : masks8[i.val]?.getD 0 = 0x109b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked316
  by_cases value : i.val = 317
  · have word : masks8[i.val]?.getD 0 = 0x4109b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked317
  by_cases value : i.val = 318
  · have word : masks8[i.val]?.getD 0 = 0x8109b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked318
  have value : i.val = 319 := by omega
  have word : masks8[i.val]?.getD 0 = 0x40109b3 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked319

end Erdos23Certificate87To88
