import Erdos23Certificate87To88Host160
import Erdos23Certificate87To88Host161FromTags
import Erdos23Certificate87To88Host162FromTags
import Erdos23Certificate87To88Host163
import Erdos23Certificate87To88Host164
import Erdos23Certificate87To88Host165
import Erdos23Certificate87To88Host166
import Erdos23Certificate87To88Host167
import Erdos23Certificate87To88Host168
import Erdos23Certificate87To88Host169
import Erdos23Certificate87To88Host170
import Erdos23Certificate87To88Host171
import Erdos23Certificate87To88Host172
import Erdos23Certificate87To88Host173
import Erdos23Certificate87To88Host174
import Erdos23Certificate87To88Host175
import Erdos23Certificate87To88Host176
import Erdos23Certificate87To88Host177
import Erdos23Certificate87To88Host178
import Erdos23Certificate87To88Host179

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow160 (i : Fin masks8.size) (lower : 160 ≤ i.val) (upper : i.val < 180) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 160
  · have word : masks8[i.val]?.getD 0 = 0x231b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked160
  by_cases value : i.val = 161
  · have word : masks8[i.val]?.getD 0 = 0x431b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked161
  by_cases value : i.val = 162
  · have word : masks8[i.val]?.getD 0 = 0xc31b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked162
  by_cases value : i.val = 163
  · have word : masks8[i.val]?.getD 0 = 0x1031b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked163
  by_cases value : i.val = 164
  · have word : masks8[i.val]?.getD 0 = 0x1231b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked164
  by_cases value : i.val = 165
  · have word : masks8[i.val]?.getD 0 = 0x1831b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked165
  by_cases value : i.val = 166
  · have word : masks8[i.val]?.getD 0 = 0x4231b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked166
  by_cases value : i.val = 167
  · have word : masks8[i.val]?.getD 0 = 0x41b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked167
  by_cases value : i.val = 168
  · have word : masks8[i.val]?.getD 0 = 0x1041b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked168
  by_cases value : i.val = 169
  · have word : masks8[i.val]?.getD 0 = 0x2041b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked169
  by_cases value : i.val = 170
  · have word : masks8[i.val]?.getD 0 = 0x8041b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked170
  by_cases value : i.val = 171
  · have word : masks8[i.val]?.getD 0 = 0x49b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked171
  by_cases value : i.val = 172
  · have word : masks8[i.val]?.getD 0 = 0x249b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked172
  by_cases value : i.val = 173
  · have word : masks8[i.val]?.getD 0 = 0x849b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked173
  by_cases value : i.val = 174
  · have word : masks8[i.val]?.getD 0 = 0x1849b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked174
  by_cases value : i.val = 175
  · have word : masks8[i.val]?.getD 0 = 0x2049b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked175
  by_cases value : i.val = 176
  · have word : masks8[i.val]?.getD 0 = 0x2249b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked176
  by_cases value : i.val = 177
  · have word : masks8[i.val]?.getD 0 = 0x4049b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked177
  by_cases value : i.val = 178
  · have word : masks8[i.val]?.getD 0 = 0x4249b13 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked178
  have value : i.val = 179 := by omega
  have word : masks8[i.val]?.getD 0 = 0x5049b13 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked179

end Erdos23Certificate87To88
