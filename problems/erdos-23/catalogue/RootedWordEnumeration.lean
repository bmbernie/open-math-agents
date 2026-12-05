import RootedEnumeration

/-! Verify a local window of rooted permutations against packed graph words. -/

namespace Erdos23Catalogue.RootedEnumeration

open Erdos23Enumeration

def checkPackedRootedWindow {n : ℕ} (positive : 0 < n) (previous next : GraphWordTable)
    (rows : Array (Array RootedWitness)) (start : ℕ) : Bool :=
  (List.finRange rows.size).all fun j =>
    (List.finRange n).all fun root =>
      match rows[j.val][root.val]? with
      | none => false
      | some (target, code) => decide (target < next.count ∧
          validPerm n positive (previous.word (start + j.val)) (next.word target) code ∧
          decodePerm n positive code ⟨0, positive⟩ = root)

theorem checked_packed_rooted_window {n start : ℕ} {positive : 0 < n}
    {previous next : GraphWordTable} {rows : Array (Array RootedWitness)}
    (h : checkPackedRootedWindow positive previous next rows start = true)
    (i : Fin previous.maskArray.size) (hi : start ≤ i.val ∧ i.val < start + rows.size)
    (root : Fin n) :
    ∃ target ∈ next.maskArray.toList, ∃ code,
      validPerm n positive previous.maskArray[i.val] target code ∧
        decodePerm n positive code ⟨0, positive⟩ = root := by
  let j : Fin rows.size := ⟨i.val - start, by omega⟩
  have hrow := List.all_eq_true.mp h j (List.mem_finRange j)
  have hentry := List.all_eq_true.mp hrow root (List.mem_finRange root)
  have hj : start + j.val = i.val := by dsimp [j]; omega
  split at hentry
  · contradiction
  · rename_i target code _
    obtain ⟨hm, hv, he⟩ := of_decide_eq_true hentry
    have htarget : target < next.maskArray.size := by simpa using hm
    refine ⟨next.maskArray[target], Array.getElem_mem_toList htarget, code, ?_, he⟩
    rw [previous.word_eq_getElem, next.word_eq_getElem]
    rw [hj] at hv
    exact hv

end Erdos23Catalogue.RootedEnumeration
