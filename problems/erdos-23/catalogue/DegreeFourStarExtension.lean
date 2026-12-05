import DegreeFourStarReplay

/-! Extend an eligible rooted host by one vertex outside its entire star. -/

namespace Erdos23Catalogue.DegreeFourStarCoverage

open Erdos23Enumeration Erdos23Finite Finset

theorem exists_nonneighbor {n : ℕ} (A : AdjMatrix n) (v : Fin n) (loopless : Loopless A)
    (degree_four : degree A v = 4) (room : 5 < n) :
    ∃ x, x ≠ v ∧ A v x = false := by
  by_contra! absent
  have h (x : Fin n) : A v x = (x != v) := by
    by_cases hx : x = v
    · simp [hx, loopless v]
    · have ha := absent x hx
      cases hadj : A v x <;> simp_all
  have amount : degree A v = n - 1 := by
    unfold degree
    simp_rw [h]
    rw [← sum_filter]
    have filt : univ.filter (fun x : Fin n => (x != v) = true) = univ.erase v := by
      ext x
      simp [and_comm]
    rw [filt, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    simp
  omega

/-- A successor representative is assembled by keeping the center first and
deleting one of its nonneighbors. -/
theorem coversEligible_succ {n : ℕ} (room : 5 ≤ n) {previous next : List ℕ}
    (covered : CoversEligible n (by omega) previous)
    (bounded : ∀ w ∈ previous, w < 2 ^ (n * (n - 1) / 2))
    (bridge : ∀ w ∈ previous, ∀ b ∈ independentProfiles w n, b.testBit 0 = false →
      Eligible (matrix (n + 1) (extend n w b)) 0 →
      ∃ w' ∈ next, ∃ p : Fin (n + 1) ≃ Fin (n + 1), p 0 = 0 ∧
        relabel (matrix (n + 1) (extend n w b)) p = matrix (n + 1) w') :
    CoversEligible (n + 1) (by omega) next := by
  intro A hs hl ht v eligible
  obtain ⟨x, hx, nonadjacent⟩ := exists_nonneighbor A v hl eligible.1 (by omega)
  let s := Equiv.swap (Fin.last n) x
  let B := relabel A s
  have removed : s (Fin.last n) = x := Equiv.swap_apply_left _ _
  have hv : s.symm v ≠ Fin.last n := by
    intro hh
    exact hx (removed.symm.trans ((congrArg s hh).symm.trans (s.apply_symm_apply v)))
  obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hv
  have hsi : s i.castSucc = v := by rw [hi, s.apply_symm_apply]
  have ambient : Eligible B i.castSucc := (eligible_relabel A s _).2 (hsi.symm ▸ eligible)
  have bitLast : B i.castSucc (Fin.last n) = false := by
    change A (s i.castSucc) (s (Fin.last n)) = false
    rwa [hsi, removed]
  have sameDegree : degree (restrictLast B) i = degree B i.castSucc := by
    conv_rhs => rw [degree, Fin.sum_univ_castSucc, bitLast]
    simp only [degree, restrictLast, Bool.false_eq_true, if_false, add_zero]
    rfl
  have lower : Eligible (restrictLast B) i :=
    eligible_sample B Fin.castSuccEmb i ambient (sameDegree.trans ambient.1)
  have bs : Symmetric B := fun a b => hs (s a) (s b)
  have bl : Loopless B := fun a => hl (s a)
  have bt : TriangleFree B := fun a b c => ht (s a) (s b) (s c)
  obtain ⟨w, hw, e, e₀, hr⟩ := covered (restrictLast B) (fun a b => bs a.castSucc b.castSucc)
    (fun a => bl a.castSucc) (fun a b c => bt a.castSucc b.castSucc c.castSucc) i lower
  let C := relabel B (liftEquiv e)
  have zero : liftEquiv e (0 : Fin (n + 1)) = i.castSucc := by
    change liftEquiv e (Fin.castSucc ⟨0, by omega⟩) = i.castSucc
    rw [liftEquiv_castSucc, e₀]
  let b := encodeMask n (fun j => if h : j < n then C (Fin.last n) (Fin.castSucc ⟨j, h⟩) else false)
  have nbit (j : Fin n) : b.testBit j.val = C (Fin.last n) j.castSucc := by
    change (encodeMask n _).testBit j.val = _
    rw [testBit_encodeMask, decide_eq_true j.isLt, Bool.true_and, dif_pos j.isLt]
  have prev (a d : Fin n) : C a.castSucc d.castSucc = adj w a.val d.val := by
    have h := congrFun (congrFun hr a) d
    simpa [C, relabel, restrictLast, matrix] using h
  have hC : C = matrix (n + 1) (extend n w b) := by
    funext a d
    induction a using Fin.lastCases with
    | last =>
      induction d using Fin.lastCases with
      | last => simpa [C, relabel, matrix, adj] using bl (Fin.last n)
      | cast d => simpa [matrix, adj_extend_last d.isLt (bounded w hw)] using (nbit d).symm
    | cast a =>
      induction d using Fin.lastCases with
      | last =>
        have h := bs (liftEquiv e a.castSucc) (liftEquiv e (Fin.last n))
        change C a.castSucc (Fin.last n) = C (Fin.last n) a.castSucc at h
        rw [h, ← nbit]
        simp [matrix, adj_symm _ a.val n, adj_extend_last a.isLt (bounded w hw)]
      | cast d => simpa [matrix, adj_extend_old a.isLt d.isLt] using prev a d
  have bmem : b ∈ independentProfiles w n := by
    apply mem_independentProfiles (encodeMask_lt _ _)
    intro a d ha hd
    rw [nbit] at ha hd
    rw [← prev]
    exact bt _ _ _ ((bs _ _).trans ha) hd
  have bzero : b.testBit 0 = false := by
    rw [show b.testBit 0 = b.testBit (⟨0, by omega⟩ : Fin n).val from rfl, nbit]
    change B (liftEquiv e (Fin.last n)) (liftEquiv e 0) = false
    rw [liftEquiv_last, zero, bs]
    exact bitLast
  have Celigible : Eligible C 0 := (eligible_relabel B (liftEquiv e) 0).2 (zero.symm ▸ ambient)
  obtain ⟨w', hw', p, hp, result⟩ := bridge w hw b bmem bzero (hC ▸ Celigible)
  refine ⟨w', hw', p.trans ((liftEquiv e).trans s), ?_, ?_⟩
  · simp [hp, zero, hsi]
  · rw [← result, ← hC]
    rfl

def checkExtensionWindow (n : ℕ) (previous next : GraphWordTable)
    (rows : Array (List (ℕ × ℕ × ℕ))) (start : ℕ) : Bool :=
  (List.finRange rows.size).all fun j =>
    let word := previous.word (start + j.val)
    (independentProfiles word n).all fun b =>
      if b.testBit 0 = false ∧ Eligible (matrix (n + 1) (extend n word b)) 0 then
        match rows[j.val].find? (fun entry => entry.1 == b) with
        | none => false
        | some (_, target, perm) => decide (target < next.count ∧
            validPerm (n + 1) (Nat.succ_pos n) (extend n word b) (next.word target) perm ∧
            decodePerm (n + 1) (Nat.succ_pos n) perm 0 = 0)
      else true

theorem checkedExtensionWindow {n start : ℕ} {previous next : GraphWordTable}
    {rows : Array (List (ℕ × ℕ × ℕ))}
    (h : checkExtensionWindow n previous next rows start = true)
    (i : Fin previous.maskArray.size) (hi : start ≤ i.val ∧ i.val < start + rows.size)
    (b : ℕ) (hb : b ∈ independentProfiles previous.maskArray[i.val] n)
    (bzero : b.testBit 0 = false)
    (eligible : Eligible (matrix (n + 1) (extend n previous.maskArray[i.val] b)) 0) :
    ∃ w' ∈ next.maskArray.toList, ∃ p : Fin (n + 1) ≃ Fin (n + 1), p 0 = 0 ∧
      relabel (matrix (n + 1) (extend n previous.maskArray[i.val] b)) p = matrix (n + 1) w' := by
  let j : Fin rows.size := ⟨i.val - start, by omega⟩
  have hrow := List.all_eq_true.mp h j (List.mem_finRange j)
  have hj : start + j.val = i.val := by dsimp [j]; omega
  rw [show start + j.val = i.val from hj, ← previous.word_eq_getElem i.val i.isLt] at hrow
  have entry := List.all_eq_true.mp hrow b hb
  rw [if_pos ⟨bzero, eligible⟩] at entry
  split at entry
  · contradiction
  · rename_i bb target code _
    obtain ⟨hm, hv, hp⟩ := of_decide_eq_true entry
    have ht : target < next.maskArray.size := by simpa using hm
    rw [← next.word_eq_getElem target ht] at hv
    let p : Fin (n + 1) ≃ Fin (n + 1) := Equiv.ofBijective _
      ⟨hv.1, Finite.surjective_of_injective hv.1⟩
    refine ⟨next.maskArray[target], Array.getElem_mem_toList ht, p, hp, ?_⟩
    funext a d
    exact hv.2 a d

end Erdos23Catalogue.DegreeFourStarCoverage
