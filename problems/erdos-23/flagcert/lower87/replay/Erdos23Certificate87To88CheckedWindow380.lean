import Erdos23Certificate87To88Host380
import Erdos23Certificate87To88Host381
import Erdos23Certificate87To88Host382
import Erdos23Certificate87To88Host383
import Erdos23Certificate87To88Host384
import Erdos23Certificate87To88Host385
import Erdos23Certificate87To88Host386
import Erdos23Certificate87To88Host387
import Erdos23Certificate87To88Host388
import Erdos23Certificate87To88Host389
import Erdos23Certificate87To88Host390
import Erdos23Certificate87To88Host391
import Erdos23Certificate87To88Host392
import Erdos23Certificate87To88Host393
import Erdos23Certificate87To88Host394
import Erdos23Certificate87To88Host395
import Erdos23Certificate87To88Host396
import Erdos23Certificate87To88Host397
import Erdos23Certificate87To88Host398
import Erdos23Certificate87To88Host399

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow380 (i : Fin masks8.size) (lower : 380 ≤ i.val) (upper : i.val < 400) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 380
  · have word : masks8[i.val]?.getD 0 = 0x81825b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked380
  by_cases value : i.val = 381
  · have word : masks8[i.val]?.getD 0 = 0x83825b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked381
  by_cases value : i.val = 382
  · have word : masks8[i.val]?.getD 0 = 0x65b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked382
  by_cases value : i.val = 383
  · have word : masks8[i.val]?.getD 0 = 0x80065b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked383
  by_cases value : i.val = 384
  · have word : masks8[i.val]?.getD 0 = 0xe5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked384
  by_cases value : i.val = 385
  · have word : masks8[i.val]?.getD 0 = 0x20e5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked385
  by_cases value : i.val = 386
  · have word : masks8[i.val]?.getD 0 = 0x40e5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked386
  by_cases value : i.val = 387
  · have word : masks8[i.val]?.getD 0 = 0x100e5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked387
  by_cases value : i.val = 388
  · have word : masks8[i.val]?.getD 0 = 0x800e5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked388
  by_cases value : i.val = 389
  · have word : masks8[i.val]?.getD 0 = 0x840e5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked389
  by_cases value : i.val = 390
  · have word : masks8[i.val]?.getD 0 = 0x900e5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked390
  by_cases value : i.val = 391
  · have word : masks8[i.val]?.getD 0 = 0x365b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked391
  by_cases value : i.val = 392
  · have word : masks8[i.val]?.getD 0 = 0x2365b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked392
  by_cases value : i.val = 393
  · have word : masks8[i.val]?.getD 0 = 0x4365b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked393
  by_cases value : i.val = 394
  · have word : masks8[i.val]?.getD 0 = 0xc365b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked394
  by_cases value : i.val = 395
  · have word : masks8[i.val]?.getD 0 = 0x12365b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked395
  by_cases value : i.val = 396
  · have word : masks8[i.val]?.getD 0 = 0x40365b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked396
  by_cases value : i.val = 397
  · have word : masks8[i.val]?.getD 0 = 0x44365b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked397
  by_cases value : i.val = 398
  · have word : masks8[i.val]?.getD 0 = 0x80365b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked398
  have value : i.val = 399 := by omega
  have word : masks8[i.val]?.getD 0 = 0x82365b3 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked399

end Erdos23Certificate87To88
