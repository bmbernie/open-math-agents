import FiniteHostFlags
import FastEmbedding

/-! Enumerate induced root embeddings before assigning any outer vertices. -/

namespace Erdos23Enumeration

open Finset

variable {h k r : ℕ}

/-- An embedding preserves all prescribed entries of the rooted adjacency matrix. -/
def Matches (A : AdjMatrix h) (P : AdjMatrix k) (e : Fin k ↪ Fin h) : Prop :=
  ∀ i j, A (e i) (e j) = P i j

instance (A : AdjMatrix h) (P : AdjMatrix k) (e : Fin k ↪ Fin h) :
    Decidable (Matches A P e) := inferInstanceAs (Decidable (∀ i j, A (e i) (e j) = P i j))

private def tailMatrix (P : AdjMatrix (k + 1)) : AdjMatrix k := fun i j => P i.succ j.succ

private def HeadMatches (A : AdjMatrix h) (P : AdjMatrix (k + 1))
    (tail : Fin k ↪ Fin h) (x : Fin h) : Prop :=
  x ∉ Set.range tail ∧ A x x = P 0 0 ∧
    ∀ i, A x (tail i) = P 0 i.succ ∧ A (tail i) x = P i.succ 0

private def unused (tail : Fin k ↪ Fin h) (x : Fin h) : Bool :=
  (List.finRange k).all fun i => !(tail i == x)

private theorem unused_eq_true (tail : Fin k ↪ Fin h) (x : Fin h) :
    unused tail x = true ↔ x ∉ Set.range tail := by
  simp [unused, List.all_eq_true]

private def headCheck (A : AdjMatrix h) (P : AdjMatrix (k + 1))
    (tail : Fin k ↪ Fin h) (x : Fin h) : Bool :=
  unused tail x && (A x x == P 0 0) && (List.finRange k).all fun i =>
    (A x (tail i) == P 0 i.succ) && (A (tail i) x == P i.succ 0)

private instance (A : AdjMatrix h) (P : AdjMatrix (k + 1))
    (tail : Fin k ↪ Fin h) (x : Fin h) : Decidable (HeadMatches A P tail x) := by
  apply decidable_of_iff (headCheck A P tail x = true)
  simp [headCheck, HeadMatches, unused_eq_true, List.all_eq_true, and_assoc]

private theorem matches_cons (A : AdjMatrix h) (P : AdjMatrix (k + 1))
    (e : Fin (k + 1) ↪ Fin h) :
    Matches A P e ↔ Matches A (tailMatrix P) (Equiv.embeddingFinSucc k _ e).1 ∧
      HeadMatches A P (Equiv.embeddingFinSucc k _ e).1 (e 0) := by
  constructor
  · intro hm
    exact ⟨fun i j => hm i.succ j.succ, (Equiv.embeddingFinSucc k _ e).2.property,
      hm 0 0, fun i => ⟨hm 0 i.succ, hm i.succ 0⟩⟩
  · rintro ⟨ht, _, h00, hc⟩ i j
    exact Fin.cases (Fin.cases h00 (fun j => (hc j).1) j)
      (fun i => Fin.cases ((hc i).2) (ht i) j) i

private def matchingConsEquiv (A : AdjMatrix h) (P : AdjMatrix (k + 1)) :
    (Σ tail : {e : Fin k ↪ Fin h // Matches A (tailMatrix P) e},
      {x : Fin h // HeadMatches A P tail.1 x}) ≃
    {e : Fin (k + 1) ↪ Fin h // Matches A P e} where
  toFun := fun ⟨⟨tail, ht⟩, ⟨x, hx⟩⟩ => by
    let decomp := Equiv.embeddingFinSucc k (Fin h)
    let p := (⟨tail, ⟨x, hx.1⟩⟩ : Σ tail : Fin k ↪ Fin h, {x // x ∉ Set.range tail})
    refine ⟨decomp.symm p, (matches_cons A P _).2 ?_⟩
    change Matches A (tailMatrix P) (decomp (decomp.symm p)).1 ∧
      HeadMatches A P (decomp (decomp.symm p)).1 (decomp (decomp.symm p)).2.1
    rw [decomp.apply_symm_apply]
    exact ⟨ht, hx⟩
  invFun := fun ⟨e, hm⟩ =>
    let p := Equiv.embeddingFinSucc k (Fin h) e
    ⟨⟨p.1, ((matches_cons A P e).1 hm).1⟩, ⟨p.2.1, ((matches_cons A P e).1 hm).2⟩⟩
  left_inv := by
    rintro ⟨⟨tail, ht⟩, ⟨x, hx⟩⟩
    apply Sigma.subtype_ext
    · apply Subtype.ext
      exact congrArg Sigma.fst ((Equiv.embeddingFinSucc k (Fin h)).apply_symm_apply
        (⟨tail, ⟨x, hx.1⟩⟩ : Σ t : Fin k ↪ Fin h, {x // x ∉ Set.range t}))
    · exact congrArg (fun p : Σ t : Fin k ↪ Fin h, {x // x ∉ Set.range t} => p.2.1)
        ((Equiv.embeddingFinSucc k (Fin h)).apply_symm_apply ⟨tail, ⟨x, hx.1⟩⟩)
  right_inv := by
    rintro ⟨e, hm⟩
    exact Subtype.ext ((Equiv.embeddingFinSucc k (Fin h)).symm_apply_apply e)

/-- Extend a previously enumerated tail pattern by one vertex. -/
@[instance_reducible]
def extendMatching (A : AdjMatrix h) (P : AdjMatrix (k + 1))
    (tails : Fintype {e : Fin k ↪ Fin h // Matches A (tailMatrix P) e}) :
    Fintype {e : Fin (k + 1) ↪ Fin h // Matches A P e} :=
  letI := tails
  Fintype.ofEquiv
    (Σ tail : {e : Fin k ↪ Fin h // Matches A (tailMatrix P) e},
      {x : Fin h // HeadMatches A P tail.1 x})
    (matchingConsEquiv A P)

/-- For each matching tail, add only vertices with the prescribed adjacencies.
No extensions of a mismatching partial embedding are generated. -/
@[instance_reducible] def matchingFintype (A : AdjMatrix h) :
    (k : ℕ) → (P : AdjMatrix k) → Fintype {e : Fin k ↪ Fin h // Matches A P e}
  | 0, _ =>
    { elems := {⟨Function.Embedding.ofIsEmpty, fun i => Fin.elim0 i⟩}
      complete := fun _e => mem_singleton.2 (Subtype.ext (Function.Embedding.ext (fun i => Fin.elim0 i))) }
  | k + 1, P => extendMatching A P (matchingFintype A k (tailMatrix P))

/-- Enumerations whose labeled root adjacency is given by one bit mask. -/
abbrev RootSource (A : AdjMatrix h) (k word : ℕ) :=
  Fintype {e : Fin k ↪ Fin h // Matches A (matrix k word) e}

@[instance_reducible] def RootSource.empty (A : AdjMatrix h) (word : ℕ) : RootSource A 0 word :=
  matchingFintype A 0 (matrix 0 word)

/-- Reuse an enumeration of an encoded tail in the next fixed pattern. -/
@[instance_reducible]
def RootSource.extend {A : AdjMatrix h} {word tailWord : ℕ} (tails : RootSource A k tailWord)
    (compatible : ∀ i j : Fin k, adj tailWord i.val j.val = adj word i.succ.val j.succ.val) :
    RootSource A (k + 1) word :=
  letI := tails
  let transfer : {e : Fin k ↪ Fin h // Matches A (matrix k tailWord) e} ≃
      {e : Fin k ↪ Fin h // Matches A (tailMatrix (matrix (k + 1) word)) e} :=
    { toFun := fun e => ⟨e.1, fun i j => (e.2 i j).trans (compatible i j)⟩
      invFun := fun e => ⟨e.1, fun i j => (e.2 i j).trans (compatible i j).symm⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  extendMatching A (matrix (k + 1) word) (Fintype.ofEquiv _ transfer)

def unusedVertices (e : Fin k ↪ Fin h) : Finset (Fin h) := univ.filter (fun x => unused e x = true)

@[simp] theorem mem_unusedVertices (e : Fin k ↪ Fin h) (x : Fin h) :
    x ∈ unusedVertices e ↔ x ∉ Set.range e := by
  simp only [unusedVertices, mem_filter, mem_univ, true_and, unused_eq_true]

@[instance_reducible] def unusedFintype (e : Fin k ↪ Fin h) : Fintype ↥(Set.range e)ᶜ :=
  Fintype.subtype (unusedVertices e) (mem_unusedVertices e)

def executableSplit (k r : ℕ) (V : Type*) :
    (Fin (k + r) ↪ V) ≃ Σ e : Fin k ↪ V, Fin r ↪ ↥(Set.range e)ᶜ :=
  (Equiv.embeddingCongr finSumFinEquiv.symm (Equiv.refl V)).trans
    Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted

/-- Sum a row over all outer extensions of one root. -/
def rootedSampleTerm (A : AdjMatrix h) (root : Fin k ↪ Fin h)
    (f : AdjMatrix (k + r) → ℤ) : ℤ :=
  letI := unusedFintype root
  sumSamples fun outer => f (sample A ((executableSplit k r (Fin h)).symm ⟨root, outer⟩))

/-- Sum a row over matching roots and all their possible outer extensions. -/
def rootedSumSamples (A : AdjMatrix h) (P : AdjMatrix k)
    (f : AdjMatrix (k + r) → ℤ) : ℤ :=
  (@univ _ (matchingFintype A k P)).sum fun root => rootedSampleTerm A root.1 f

theorem rootedSumSamples_eq (A : AdjMatrix h) (P : AdjMatrix k)
    (f : AdjMatrix (k + r) → ℤ)
    (zero : ∀ B, ¬ Matches B P (Fin.castAddEmb r) → f B = 0) :
    rootedSumSamples A P f = sumSamples (fun e => f (sample A e)) := by
  classical
  let inner (e : Fin k ↪ Fin h) (a : Fin r ↪ ↥(Set.range e)ᶜ) :=
    f (sample A ((executableSplit k r (Fin h)).symm ⟨e, a⟩))
  let canonical (e : Fin k ↪ Fin h) : Fintype (Fin r ↪ ↥(Set.range e)ᶜ) := inferInstance
  let term (e : Fin k ↪ Fin h) := ∑ a, inner e a
  have leftSum : rootedSumSamples A P f = (@univ _ (matchingFintype A k P)).sum
      (fun e => term e.1) := by
    unfold rootedSumSamples rootedSampleTerm
    apply sum_congr rfl
    intro root _
    let computed := @sampleFintype ↥(Set.range root.1)ᶜ (unusedFintype root.1) inferInstance r
    exact congrArg (fun inst => (@univ _ inst).sum (inner root.1))
      (Subsingleton.elim computed (canonical root.1))
  have rightSum : sumSamples (fun e => f (sample A e)) = ∑ e, term e := by
    rw [sumSamples_eq]
    calc
      _ = ∑ p : (Σ e : Fin k ↪ Fin h, Fin r ↪ ↥(Set.range e)ᶜ), inner p.1 p.2 :=
        ((executableSplit k r (Fin h)).symm.sum_comp (fun e => f (sample A e))).symm
      _ = _ := Fintype.sum_sigma _
  have hzero (e : Fin k ↪ Fin h) (hm : ¬ Matches A P e) : term e = 0 := by
    apply sum_eq_zero
    intro a _
    apply zero
    intro ha
    apply hm
    have hprefix : (Fin.castAddEmb r).trans ((Erdos23Finite.splitSample k r (Fin h)).symm ⟨e, a⟩) = e := by
      rw [← Erdos23Finite.splitSample_fst, Equiv.apply_symm_apply]
    change ∀ i j, sample A e i j = P i j
    rw [← hprefix, ← sample_sample]
    exact ha
  rw [leftSum, rightSum]
  let selected := (univ : Finset (Fin k ↪ Fin h)).filter (Matches A P)
  calc
    _ = selected.sum term := (Finset.sum_subtype selected (by simp [selected]) term).symm
    _ = _ := Finset.sum_filter_of_ne (p := Matches A P)
      (fun e _ hne => by by_contra hm; exact hne (hzero e hm))

end Erdos23Enumeration
