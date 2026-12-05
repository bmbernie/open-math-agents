import Erdos23Certificate87To88Host220
import Erdos23Certificate87To88Host221
import Erdos23Certificate87To88Host222
import Erdos23Certificate87To88Host223FromTags
import Erdos23Certificate87To88Host224FromTags
import Erdos23Certificate87To88Host225FromTags
import Erdos23Certificate87To88Host226FromTags
import Erdos23Certificate87To88Host227
import Erdos23Certificate87To88Host228
import Erdos23Certificate87To88Host229
import Erdos23Certificate87To88Host230FromTags
import Erdos23Certificate87To88Host231
import Erdos23Certificate87To88Host232FromTags
import Erdos23Certificate87To88Host233
import Erdos23Certificate87To88Host234
import Erdos23Certificate87To88Host235FromTags
import Erdos23Certificate87To88Host236FromTags
import Erdos23Certificate87To88Host237
import Erdos23Certificate87To88Host238
import Erdos23Certificate87To88Host239

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow220 (i : Fin masks8.size) (lower : 220 ≤ i.val) (upper : i.val < 240) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 220
  · have word : masks8[i.val]?.getD 0 = 0x1010473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked220
  by_cases value : i.val = 221
  · have word : masks8[i.val]?.getD 0 = 0x2010473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked221
  by_cases value : i.val = 222
  · have word : masks8[i.val]?.getD 0 = 0x8010473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked222
  by_cases value : i.val = 223
  · have word : masks8[i.val]?.getD 0 = 0x40473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked223
  by_cases value : i.val = 224
  · have word : masks8[i.val]?.getD 0 = 0x1040473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked224
  by_cases value : i.val = 225
  · have word : masks8[i.val]?.getD 0 = 0x2040473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked225
  by_cases value : i.val = 226
  · have word : masks8[i.val]?.getD 0 = 0x8040473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked226
  by_cases value : i.val = 227
  · have word : masks8[i.val]?.getD 0 = 0x80473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked227
  by_cases value : i.val = 228
  · have word : masks8[i.val]?.getD 0 = 0x2080473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked228
  by_cases value : i.val = 229
  · have word : masks8[i.val]?.getD 0 = 0x4080473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked229
  by_cases value : i.val = 230
  · have word : masks8[i.val]?.getD 0 = 0x8080473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked230
  by_cases value : i.val = 231
  · have word : masks8[i.val]?.getD 0 = 0x180473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked231
  by_cases value : i.val = 232
  · have word : masks8[i.val]?.getD 0 = 0x380473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked232
  by_cases value : i.val = 233
  · have word : masks8[i.val]?.getD 0 = 0x580473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked233
  by_cases value : i.val = 234
  · have word : masks8[i.val]?.getD 0 = 0xd80473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked234
  by_cases value : i.val = 235
  · have word : masks8[i.val]?.getD 0 = 0x1180473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked235
  by_cases value : i.val = 236
  · have word : masks8[i.val]?.getD 0 = 0x1380473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked236
  by_cases value : i.val = 237
  · have word : masks8[i.val]?.getD 0 = 0x2580473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked237
  by_cases value : i.val = 238
  · have word : masks8[i.val]?.getD 0 = 0x873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked238
  have value : i.val = 239 := by omega
  have word : masks8[i.val]?.getD 0 = 0x20873 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked239

end Erdos23Certificate87To88
