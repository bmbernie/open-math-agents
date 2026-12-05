import Erdos23Certificate87To88Host200FromTags
import Erdos23Certificate87To88Host201
import Erdos23Certificate87To88Host202FromTags
import Erdos23Certificate87To88Host203
import Erdos23Certificate87To88Host204FromTags
import Erdos23Certificate87To88Host205FromTags
import Erdos23Certificate87To88Host206FromTags
import Erdos23Certificate87To88Host207
import Erdos23Certificate87To88Host208FromTags
import Erdos23Certificate87To88Host209FromTags
import Erdos23Certificate87To88Host210FromTags
import Erdos23Certificate87To88Host211FromTags
import Erdos23Certificate87To88Host212FromTags
import Erdos23Certificate87To88Host213FromTags
import Erdos23Certificate87To88Host214FromTags
import Erdos23Certificate87To88Host215FromTags
import Erdos23Certificate87To88Host216FromTags
import Erdos23Certificate87To88Host217
import Erdos23Certificate87To88Host218
import Erdos23Certificate87To88Host219

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow200 (i : Fin masks8.size) (lower : 200 ≤ i.val) (upper : i.val < 220) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 200
  · have word : masks8[i.val]?.getD 0 = 0x8004033 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked200
  by_cases value : i.val = 201
  · have word : masks8[i.val]?.getD 0 = 0xc033 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked201
  by_cases value : i.val = 202
  · have word : masks8[i.val]?.getD 0 = 0x20c033 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked202
  by_cases value : i.val = 203
  · have word : masks8[i.val]?.getD 0 = 0x40c033 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked203
  by_cases value : i.val = 204
  · have word : masks8[i.val]?.getD 0 = 0x100c033 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked204
  by_cases value : i.val = 205
  · have word : masks8[i.val]?.getD 0 = 0x200c033 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked205
  by_cases value : i.val = 206
  · have word : masks8[i.val]?.getD 0 = 0x800c033 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked206
  by_cases value : i.val = 207
  · have word : masks8[i.val]?.getD 0 = 0x84033 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked207
  by_cases value : i.val = 208
  · have word : masks8[i.val]?.getD 0 = 0x2084033 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked208
  by_cases value : i.val = 209
  · have word : masks8[i.val]?.getD 0 = 0x4084033 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked209
  by_cases value : i.val = 210
  · have word : masks8[i.val]?.getD 0 = 0x73 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked210
  by_cases value : i.val = 211
  · have word : masks8[i.val]?.getD 0 = 0x473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked211
  by_cases value : i.val = 212
  · have word : masks8[i.val]?.getD 0 = 0x8473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked212
  by_cases value : i.val = 213
  · have word : masks8[i.val]?.getD 0 = 0x208473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked213
  by_cases value : i.val = 214
  · have word : masks8[i.val]?.getD 0 = 0x408473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked214
  by_cases value : i.val = 215
  · have word : masks8[i.val]?.getD 0 = 0x1008473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked215
  by_cases value : i.val = 216
  · have word : masks8[i.val]?.getD 0 = 0x2008473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked216
  by_cases value : i.val = 217
  · have word : masks8[i.val]?.getD 0 = 0x10473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked217
  by_cases value : i.val = 218
  · have word : masks8[i.val]?.getD 0 = 0x410473 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked218
  have value : i.val = 219 := by omega
  have word : masks8[i.val]?.getD 0 = 0x810473 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked219

end Erdos23Certificate87To88
