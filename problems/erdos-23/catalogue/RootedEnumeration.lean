import DenseEnumeration

/-! Rooted coverage derived from ordinary graph coverage and checked relabelings. -/

namespace Erdos23Catalogue.RootedEnumeration

open Erdos23Enumeration

/-- The representative labels the prescribed vertex by zero. -/
def CoversAt (n : ℕ) (positive : 0 < n) (lower : ℕ) (words : List ℕ) : Prop :=
  ∀ A : AdjMatrix n, Symmetric A → Loopless A → TriangleFree A →
    2 * lower ≤ orderedEdges A → ∀ root : Fin n,
    ∃ word ∈ words, ∃ e : Fin n ≃ Fin n,
      e ⟨0, positive⟩ = root ∧ relabel A e = matrix n word

theorem coversAt_of_relabel {n lower : ℕ} (positive : 0 < n) {words targets : List ℕ}
    (covered : Covers n lower words)
    (rooted : ∀ source ∈ words, ∀ root : Fin n,
      ∃ target ∈ targets, ∃ code,
        validPerm n positive source target code ∧ decodePerm n positive code ⟨0, positive⟩ = root) :
    CoversAt n positive lower targets := by
  intro A hsym hloop htri hedge root
  obtain ⟨source, hsource, _, p, hp⟩ := covered A hsym hloop htri hedge
  obtain ⟨target, htarget, code, hv, hroot⟩ := rooted source hsource (p.symm root)
  let e : Fin n ≃ Fin n := Equiv.ofBijective (decodePerm n positive code)
    ⟨hv.1, Finite.surjective_of_injective hv.1⟩
  refine ⟨target, htarget, e.trans p, ?_, ?_⟩
  · change p (decodePerm n positive code ⟨0, positive⟩) = root
    rw [hroot, p.apply_symm_apply]
  · funext i j
    change relabel A p (e i) (e j) = matrix n target i j
    rw [hp]
    exact hv.2 i j

abbrev RootedWitness := ℕ × ℕ

private def checkWitness {n : ℕ} (positive : 0 < n) (source : ℕ) (root : Fin n)
    (targets : Array ℕ) (entry : RootedWitness) : Bool :=
  if h : entry.1 < targets.size then
    decide (validPerm n positive source targets[entry.1] entry.2 ∧
      decodePerm n positive entry.2 ⟨0, positive⟩ = root)
  else false

private def checkRow {n : ℕ} (positive : 0 < n) (source : ℕ)
    (targets : Array ℕ) (row : Array RootedWitness) : Bool :=
  (List.finRange n).all fun root =>
    if h : root.val < row.size then checkWitness positive source root targets row[root.val]
    else false

def checkRootedWindow {n : ℕ} (positive : 0 < n) (sources targets : Array ℕ)
    (rows : Array (Array RootedWitness)) (start length : ℕ) : Bool :=
  (List.range' start length).all fun i =>
    checkRow positive (sources[i]?.getD 0) targets (rows[i]?.getD #[])

theorem checked_rooted_window {n start length : ℕ} {positive : 0 < n}
    {sources targets : Array ℕ} {rows : Array (Array RootedWitness)}
    (h : checkRootedWindow positive sources targets rows start length = true)
    (i : Fin sources.size) (hi : start ≤ i.val ∧ i.val < start + length)
    (root : Fin n) :
    ∃ target ∈ targets.toList, ∃ code,
      validPerm n positive sources[i.val] target code ∧
        decodePerm n positive code ⟨0, positive⟩ = root := by
  have hm : i.val ∈ List.range' start length := by rwa [List.mem_range'_1]
  have hrow := List.all_eq_true.1 h i.val hm
  rw [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hrow
  have hentry := List.all_eq_true.1 hrow root (List.mem_finRange root)
  split at hentry
  · rename_i hroot
    let entry := (rows[i.val]?.getD #[])[root.val]'hroot
    change checkWitness positive sources[i.val] root targets entry = true at hentry
    unfold checkWitness at hentry
    split at hentry
    next bound =>
      exact ⟨targets[entry.1]'bound, Array.getElem_mem_toList bound, entry.2, of_decide_eq_true hentry⟩
    · contradiction
  · contradiction

end Erdos23Catalogue.RootedEnumeration
