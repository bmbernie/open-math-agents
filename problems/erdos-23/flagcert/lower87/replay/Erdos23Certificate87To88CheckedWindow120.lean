import Erdos23Certificate87To88Host120FromTags
import Erdos23Certificate87To88Host121FromTags
import Erdos23Certificate87To88Host122
import Erdos23Certificate87To88Host123
import Erdos23Certificate87To88Host124FromTags
import Erdos23Certificate87To88Host125FromTags
import Erdos23Certificate87To88Host126
import Erdos23Certificate87To88Host127FromTags
import Erdos23Certificate87To88Host128
import Erdos23Certificate87To88Host129FromTags
import Erdos23Certificate87To88Host130
import Erdos23Certificate87To88Host131
import Erdos23Certificate87To88Host132FromTags
import Erdos23Certificate87To88Host133
import Erdos23Certificate87To88Host134
import Erdos23Certificate87To88Host135
import Erdos23Certificate87To88Host136
import Erdos23Certificate87To88Host137
import Erdos23Certificate87To88Host138
import Erdos23Certificate87To88Host139

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow120 (i : Fin masks8.size) (lower : 120 ≤ i.val) (upper : i.val < 140) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 120
  · have word : masks8[i.val]?.getD 0 = 0x4008713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked120
  by_cases value : i.val = 121
  · have word : masks8[i.val]?.getD 0 = 0xc008713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked121
  by_cases value : i.val = 122
  · have word : masks8[i.val]?.getD 0 = 0x10713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked122
  by_cases value : i.val = 123
  · have word : masks8[i.val]?.getD 0 = 0x810713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked123
  by_cases value : i.val = 124
  · have word : masks8[i.val]?.getD 0 = 0x2010713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked124
  by_cases value : i.val = 125
  · have word : masks8[i.val]?.getD 0 = 0x4010713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked125
  by_cases value : i.val = 126
  · have word : masks8[i.val]?.getD 0 = 0xc010713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked126
  by_cases value : i.val = 127
  · have word : masks8[i.val]?.getD 0 = 0xc084073 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked127
  by_cases value : i.val = 128
  · have word : masks8[i.val]?.getD 0 = 0x40713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked128
  by_cases value : i.val = 129
  · have word : masks8[i.val]?.getD 0 = 0x4040713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked129
  by_cases value : i.val = 130
  · have word : masks8[i.val]?.getD 0 = 0x100713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked130
  by_cases value : i.val = 131
  · have word : masks8[i.val]?.getD 0 = 0x4100713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked131
  by_cases value : i.val = 132
  · have word : masks8[i.val]?.getD 0 = 0x8100713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked132
  by_cases value : i.val = 133
  · have word : masks8[i.val]?.getD 0 = 0x110713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked133
  by_cases value : i.val = 134
  · have word : masks8[i.val]?.getD 0 = 0x310713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked134
  by_cases value : i.val = 135
  · have word : masks8[i.val]?.getD 0 = 0x910713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked135
  by_cases value : i.val = 136
  · have word : masks8[i.val]?.getD 0 = 0xd10713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked136
  by_cases value : i.val = 137
  · have word : masks8[i.val]?.getD 0 = 0x1910713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked137
  by_cases value : i.val = 138
  · have word : masks8[i.val]?.getD 0 = 0x2110713 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked138
  have value : i.val = 139 := by omega
  have word : masks8[i.val]?.getD 0 = 0x2310713 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked139

end Erdos23Certificate87To88
