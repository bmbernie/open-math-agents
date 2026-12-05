import Erdos23Certificate87To88Host320FromTags
import Erdos23Certificate87To88Host321FromTags
import Erdos23Certificate87To88Host322
import Erdos23Certificate87To88Host323
import Erdos23Certificate87To88Host324FromTags
import Erdos23Certificate87To88Host325
import Erdos23Certificate87To88Host326FromTags
import Erdos23Certificate87To88Host327
import Erdos23Certificate87To88Host328
import Erdos23Certificate87To88Host329
import Erdos23Certificate87To88Host330
import Erdos23Certificate87To88Host331
import Erdos23Certificate87To88Host332FromTags
import Erdos23Certificate87To88Host333FromTags
import Erdos23Certificate87To88Host334FromTags
import Erdos23Certificate87To88Host335FromTags
import Erdos23Certificate87To88Host336FromTags
import Erdos23Certificate87To88Host337Fallback
import Erdos23Certificate87To88Host338Fallback
import Erdos23Certificate87To88Host339Fallback

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow320 (i : Fin masks8.size) (lower : 320 ≤ i.val) (upper : i.val < 340) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 320
  · have word : masks8[i.val]?.getD 0 = 0x209b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked320
  by_cases value : i.val = 321
  · have word : masks8[i.val]?.getD 0 = 0x40209b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked321
  by_cases value : i.val = 322
  · have word : masks8[i.val]?.getD 0 = 0x1009b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked322
  by_cases value : i.val = 323
  · have word : masks8[i.val]?.getD 0 = 0x41009b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked323
  by_cases value : i.val = 324
  · have word : masks8[i.val]?.getD 0 = 0x81009b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked324
  by_cases value : i.val = 325
  · have word : masks8[i.val]?.getD 0 = 0x19b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked325
  by_cases value : i.val = 326
  · have word : masks8[i.val]?.getD 0 = 0x80019b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked326
  by_cases value : i.val = 327
  · have word : masks8[i.val]?.getD 0 = 0x99b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked327
  by_cases value : i.val = 328
  · have word : masks8[i.val]?.getD 0 = 0x2099b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked328
  by_cases value : i.val = 329
  · have word : masks8[i.val]?.getD 0 = 0x4099b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked329
  by_cases value : i.val = 330
  · have word : masks8[i.val]?.getD 0 = 0x10099b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked330
  by_cases value : i.val = 331
  · have word : masks8[i.val]?.getD 0 = 0x80099b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked331
  by_cases value : i.val = 332
  · have word : masks8[i.val]?.getD 0 = 0x119b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked332
  by_cases value : i.val = 333
  · have word : masks8[i.val]?.getD 0 = 0x4119b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked333
  by_cases value : i.val = 334
  · have word : masks8[i.val]?.getD 0 = 0x8119b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked334
  by_cases value : i.val = 335
  · have word : masks8[i.val]?.getD 0 = 0x80119b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked335
  by_cases value : i.val = 336
  · have word : masks8[i.val]?.getD 0 = 0x319b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked336
  by_cases value : i.val = 337
  · have word : masks8[i.val]?.getD 0 = 0x2319b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked337
  by_cases value : i.val = 338
  · have word : masks8[i.val]?.getD 0 = 0x4319b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked338
  have value : i.val = 339 := by omega
  have word : masks8[i.val]?.getD 0 = 0xc319b3 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked339

end Erdos23Certificate87To88
