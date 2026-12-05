import Erdos23Certificate87To88Host260
import Erdos23Certificate87To88Host261
import Erdos23Certificate87To88Host262
import Erdos23Certificate87To88Host263
import Erdos23Certificate87To88Host264
import Erdos23Certificate87To88Host265
import Erdos23Certificate87To88Host266
import Erdos23Certificate87To88Host267
import Erdos23Certificate87To88Host268
import Erdos23Certificate87To88Host269
import Erdos23Certificate87To88Host270
import Erdos23Certificate87To88Host271
import Erdos23Certificate87To88Host272
import Erdos23Certificate87To88Host273
import Erdos23Certificate87To88Host274
import Erdos23Certificate87To88Host275
import Erdos23Certificate87To88Host276
import Erdos23Certificate87To88Host277
import Erdos23Certificate87To88Host278
import Erdos23Certificate87To88Host279

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow260 (i : Fin masks8.size) (lower : 260 ≤ i.val) (upper : i.val < 280) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 260
  · have word : masks8[i.val]?.getD 0 = 0x8004873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked260
  by_cases value : i.val = 261
  · have word : masks8[i.val]?.getD 0 = 0xc873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked261
  by_cases value : i.val = 262
  · have word : masks8[i.val]?.getD 0 = 0x20c873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked262
  by_cases value : i.val = 263
  · have word : masks8[i.val]?.getD 0 = 0x40c873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked263
  by_cases value : i.val = 264
  · have word : masks8[i.val]?.getD 0 = 0x80c873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked264
  by_cases value : i.val = 265
  · have word : masks8[i.val]?.getD 0 = 0x100c873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked265
  by_cases value : i.val = 266
  · have word : masks8[i.val]?.getD 0 = 0x800c873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked266
  by_cases value : i.val = 267
  · have word : masks8[i.val]?.getD 0 = 0x840c873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked267
  by_cases value : i.val = 268
  · have word : masks8[i.val]?.getD 0 = 0x24873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked268
  by_cases value : i.val = 269
  · have word : masks8[i.val]?.getD 0 = 0x824873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked269
  by_cases value : i.val = 270
  · have word : masks8[i.val]?.getD 0 = 0x1024873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked270
  by_cases value : i.val = 271
  · have word : masks8[i.val]?.getD 0 = 0x2024873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked271
  by_cases value : i.val = 272
  · have word : masks8[i.val]?.getD 0 = 0x4024873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked272
  by_cases value : i.val = 273
  · have word : masks8[i.val]?.getD 0 = 0x8024873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked273
  by_cases value : i.val = 274
  · have word : masks8[i.val]?.getD 0 = 0x34873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked274
  by_cases value : i.val = 275
  · have word : masks8[i.val]?.getD 0 = 0x234873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked275
  by_cases value : i.val = 276
  · have word : masks8[i.val]?.getD 0 = 0x434873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked276
  by_cases value : i.val = 277
  · have word : masks8[i.val]?.getD 0 = 0x834873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked277
  by_cases value : i.val = 278
  · have word : masks8[i.val]?.getD 0 = 0xc34873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked278
  have value : i.val = 279 := by omega
  have word : masks8[i.val]?.getD 0 = 0x1034873 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked279

end Erdos23Certificate87To88
