import Erdos23Certificate87To88Host040FromTail
import Erdos23Certificate87To88Host041FromTail
import Erdos23Certificate87To88Host042FromTail
import Erdos23Certificate87To88Host043FromTail
import Erdos23Certificate87To88Host044FromTail
import Erdos23Certificate87To88Host045FromTail
import Erdos23Certificate87To88Host046FromTail
import Erdos23Certificate87To88Host047
import Erdos23Certificate87To88Host048FromTail
import Erdos23Certificate87To88Host049FromTail
import Erdos23Certificate87To88Host050FromTail
import Erdos23Certificate87To88Host051FromTail
import Erdos23Certificate87To88Host052FromTail
import Erdos23Certificate87To88Host053FromTail
import Erdos23Certificate87To88Host054
import Erdos23Certificate87To88Host055FromTail
import Erdos23Certificate87To88Host056FromTail
import Erdos23Certificate87To88Host057FromTail
import Erdos23Certificate87To88Host058FromTail
import Erdos23Certificate87To88Host059

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow040 (i : Fin masks8.size) (lower : 40 ≤ i.val) (upper : i.val < 60) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 40
  · have word : masks8[i.val]?.getD 0 = 0x801044b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked40
  by_cases value : i.val = 41
  · have word : masks8[i.val]?.getD 0 = 0x84b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked41
  by_cases value : i.val = 42
  · have word : masks8[i.val]?.getD 0 = 0x1084b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked42
  by_cases value : i.val = 43
  · have word : masks8[i.val]?.getD 0 = 0x41084b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked43
  by_cases value : i.val = 44
  · have word : masks8[i.val]?.getD 0 = 0x81084b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked44
  by_cases value : i.val = 45
  · have word : masks8[i.val]?.getD 0 = 0x401084b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked45
  by_cases value : i.val = 46
  · have word : masks8[i.val]?.getD 0 = 0x2084b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked46
  by_cases value : i.val = 47
  · have word : masks8[i.val]?.getD 0 = 0x102084b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked47
  by_cases value : i.val = 48
  · have word : masks8[i.val]?.getD 0 = 0x402084b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked48
  by_cases value : i.val = 49
  · have word : masks8[i.val]?.getD 0 = 0x10084b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked49
  by_cases value : i.val = 50
  · have word : masks8[i.val]?.getD 0 = 0x410084b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked50
  by_cases value : i.val = 51
  · have word : masks8[i.val]?.getD 0 = 0x810084b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked51
  by_cases value : i.val = 52
  · have word : masks8[i.val]?.getD 0 = 0x8b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked52
  by_cases value : i.val = 53
  · have word : masks8[i.val]?.getD 0 = 0x88b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked53
  by_cases value : i.val = 54
  · have word : masks8[i.val]?.getD 0 = 0x2088b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked54
  by_cases value : i.val = 55
  · have word : masks8[i.val]?.getD 0 = 0x82088b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked55
  by_cases value : i.val = 56
  · have word : masks8[i.val]?.getD 0 = 0x102088b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked56
  by_cases value : i.val = 57
  · have word : masks8[i.val]?.getD 0 = 0x202088b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked57
  by_cases value : i.val = 58
  · have word : masks8[i.val]?.getD 0 = 0x802088b :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked58
  have value : i.val = 59 := by omega
  have word : masks8[i.val]?.getD 0 = 0x108b :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked59

end Erdos23Certificate87To88
