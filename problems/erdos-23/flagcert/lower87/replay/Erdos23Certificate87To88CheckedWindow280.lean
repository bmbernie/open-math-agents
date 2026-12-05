import Erdos23Certificate87To88Host280
import Erdos23Certificate87To88Host281
import Erdos23Certificate87To88Host282
import Erdos23Certificate87To88Host283
import Erdos23Certificate87To88Host284
import Erdos23Certificate87To88Host285
import Erdos23Certificate87To88Host286
import Erdos23Certificate87To88Host287
import Erdos23Certificate87To88Host288
import Erdos23Certificate87To88Host289
import Erdos23Certificate87To88Host290
import Erdos23Certificate87To88Host291
import Erdos23Certificate87To88Host292
import Erdos23Certificate87To88Host293
import Erdos23Certificate87To88Host294
import Erdos23Certificate87To88Host295FromTags
import Erdos23Certificate87To88Host296FromTags
import Erdos23Certificate87To88Host297
import Erdos23Certificate87To88Host298
import Erdos23Certificate87To88Host299

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem checkedWindow280 (i : Fin masks8.size) (lower : 280 ≤ i.val) (upper : i.val < 300) :
    computedScore (masks8[i.val]'i.isLt) < 0 := by
  by_cases value : i.val = 280
  · have word : masks8[i.val]?.getD 0 = 0x1234873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked280
  by_cases value : i.val = 281
  · have word : masks8[i.val]?.getD 0 = 0x2034873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked281
  by_cases value : i.val = 282
  · have word : masks8[i.val]?.getD 0 = 0x2434873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked282
  by_cases value : i.val = 283
  · have word : masks8[i.val]?.getD 0 = 0x2834873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked283
  by_cases value : i.val = 284
  · have word : masks8[i.val]?.getD 0 = 0x4034873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked284
  by_cases value : i.val = 285
  · have word : masks8[i.val]?.getD 0 = 0x4234873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked285
  by_cases value : i.val = 286
  · have word : masks8[i.val]?.getD 0 = 0x5034873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked286
  by_cases value : i.val = 287
  · have word : masks8[i.val]?.getD 0 = 0x9034873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked287
  by_cases value : i.val = 288
  · have word : masks8[i.val]?.getD 0 = 0xa4873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked288
  by_cases value : i.val = 289
  · have word : masks8[i.val]?.getD 0 = 0x2a4873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked289
  by_cases value : i.val = 290
  · have word : masks8[i.val]?.getD 0 = 0x4a4873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked290
  by_cases value : i.val = 291
  · have word : masks8[i.val]?.getD 0 = 0x10a4873 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked291
  by_cases value : i.val = 292
  · have word : masks8[i.val]?.getD 0 = 0x1b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked292
  by_cases value : i.val = 293
  · have word : masks8[i.val]?.getD 0 = 0x1001b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked293
  by_cases value : i.val = 294
  · have word : masks8[i.val]?.getD 0 = 0x3001b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked294
  by_cases value : i.val = 295
  · have word : masks8[i.val]?.getD 0 = 0x5001b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked295
  by_cases value : i.val = 296
  · have word : masks8[i.val]?.getD 0 = 0x41001b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked296
  by_cases value : i.val = 297
  · have word : masks8[i.val]?.getD 0 = 0x5b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked297
  by_cases value : i.val = 298
  · have word : masks8[i.val]?.getD 0 = 0x85b3 :=
      (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
    rw [word]; exact checked298
  have value : i.val = 299 := by omega
  have word : masks8[i.val]?.getD 0 = 0x2085b3 :=
    (congrArg (fun j : ℕ => masks8[j]?.getD 0) value).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at word
  rw [word]; exact checked299

end Erdos23Certificate87To88
