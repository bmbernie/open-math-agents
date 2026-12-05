import RootedWordEnumeration

/-! Restrict rooted enumeration to samples containing the full degree-four star. -/

namespace Erdos23Catalogue.DegreeFourStarCoverage

open Erdos23Enumeration Erdos23Catalogue.RootedEnumeration

/-- The root has four neighbors, and each sampled nonneighbor meets them. -/
def Eligible {n : ℕ} (A : AdjMatrix n) (root : Fin n) : Prop :=
  degree A root = 4 ∧ ∀ x, x ≠ root → A root x = false →
    ∃ y, A root y = true ∧ A x y = true

instance {n : ℕ} (A : AdjMatrix n) (root : Fin n) : Decidable (Eligible A root) := by
  unfold Eligible
  infer_instance

theorem eligible_relabel {n : ℕ} (A : AdjMatrix n) (p : Fin n ≃ Fin n) (root : Fin n) :
    Eligible (relabel A p) root ↔ Eligible A (p root) := by
  unfold Eligible
  rw [degree_relabel]
  apply and_congr_right
  intro _
  constructor
  · intro h x hne hx
    have pre : p.symm x ≠ root := fun e => hne (by rw [← e, p.apply_symm_apply])
    have hx' : relabel A p root (p.symm x) = false := by simpa [relabel] using hx
    obtain ⟨i, h₁, h₂⟩ := h (p.symm x) pre hx'
    exact ⟨p i, h₁, by simpa [relabel] using h₂⟩
  · intro h i hne hi
    obtain ⟨y, h₁, h₂⟩ := h (p i) (fun e => hne (p.injective e)) hi
    exact ⟨p.symm y, by simpa [relabel] using h₁, by simpa [relabel] using h₂⟩

def CoversEligible (n : ℕ) (positive : 0 < n) (words : List ℕ) : Prop :=
  ∀ A : AdjMatrix n, Symmetric A → Loopless A → TriangleFree A → ∀ root : Fin n,
    Eligible A root → ∃ word ∈ words, ∃ e : Fin n ≃ Fin n,
      e ⟨0, positive⟩ = root ∧ relabel A e = matrix n word

theorem coversEligible_of_relabel {n : ℕ} (positive : 0 < n) {source target : List ℕ}
    (cover : Covers n 0 source)
    (rooted : ∀ w ∈ source, ∀ root : Fin n, Eligible (matrix n w) root →
      ∃ w' ∈ target, ∃ code, validPerm n positive w w' code ∧
        decodePerm n positive code ⟨0, positive⟩ = root) : CoversEligible n positive target := by
  intro A symm loop tri root eligible
  obtain ⟨w, hw, _, p, hp⟩ := cover A symm loop tri (Nat.zero_le _)
  have hel : Eligible (matrix n w) (p.symm root) := by
    rw [← hp, eligible_relabel, p.apply_symm_apply]
    exact eligible
  obtain ⟨w', hw', code, valid, hroot⟩ := rooted w hw (p.symm root) hel
  let e : Fin n ≃ Fin n := Equiv.ofBijective (decodePerm n positive code)
    ⟨valid.1, Finite.surjective_of_injective valid.1⟩
  refine ⟨w', hw', e.trans p, ?_, ?_⟩
  · change p (decodePerm n positive code ⟨0, positive⟩) = root
    rw [hroot, p.apply_symm_apply]
  · funext i j
    change relabel A p (e i) (e j) = matrix n w' i j
    rw [hp]
    exact valid.2 i j

def checkEligibleWindow {n : ℕ} (positive : 0 < n) (previous next : GraphWordTable)
    (rows : Array (Array (Option RootedWitness))) (start : ℕ) : Bool :=
  (List.finRange rows.size).all fun j =>
    (List.finRange n).all fun root =>
      let w := previous.word (start + j.val)
      if Eligible (matrix n w) root then
        match (rows[j.val][root.val]?).getD none with
        | none => false
        | some (target, code) => decide (target < next.count ∧
            validPerm n positive w (next.word target) code ∧
            decodePerm n positive code ⟨0, positive⟩ = root)
      else true

theorem checkedEligibleWindow {n start : ℕ} {positive : 0 < n}
    {previous next : GraphWordTable} {rows : Array (Array (Option RootedWitness))}
    (h : checkEligibleWindow positive previous next rows start = true)
    (i : Fin previous.maskArray.size) (hi : start ≤ i.val ∧ i.val < start + rows.size)
    (root : Fin n) (hr : Eligible (matrix n previous.maskArray[i.val]) root) :
    ∃ target ∈ next.maskArray.toList, ∃ code,
      validPerm n positive previous.maskArray[i.val] target code ∧
        decodePerm n positive code ⟨0, positive⟩ = root := by
  let j : Fin rows.size := ⟨i.val - start, by omega⟩
  have hrow := List.all_eq_true.mp h j (List.mem_finRange j)
  have entry := List.all_eq_true.mp hrow root (List.mem_finRange root)
  have hj : start + j.val = i.val := by dsimp [j]; omega
  dsimp only at entry
  have hw : previous.word i.val = previous.maskArray[i.val] :=
    (previous.word_eq_getElem i.val i.isLt).symm
  rw [hj, hw, if_pos hr] at entry
  split at entry
  · contradiction
  · rename_i target code _
    obtain ⟨hm, hv, hs⟩ := of_decide_eq_true entry
    have ht : target < next.maskArray.size := by simpa using hm
    rw [← next.word_eq_getElem target ht] at hv
    exact ⟨next.maskArray[target], Array.getElem_mem_toList ht, code, hv, hs⟩

end Erdos23Catalogue.DegreeFourStarCoverage
