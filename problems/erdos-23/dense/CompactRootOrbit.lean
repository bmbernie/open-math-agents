import CompactRootReplay
import Mathlib.Data.Fintype.Perm

namespace Erdos23Enumeration

variable {h k : ℕ}

private noncomputable def rootCoordinates (base sample : Fin k ↪ Fin h)
    (same : Set.range sample = Set.range base) : Equiv.Perm (Fin k) :=
  (Equiv.ofInjective sample sample.injective).trans
    ((Equiv.setCongr same).trans (Equiv.ofInjective base base.injective).symm)

private theorem rootCoordinates_eq (base sample : Fin k ↪ Fin h)
    (same : Set.range sample = Set.range base) (i : Fin k) :
    base (rootCoordinates base sample same i) = sample i := by
  let iso := Equiv.ofInjective base base.injective
  let x := Equiv.setCongr same (Equiv.ofInjective sample sample.injective i)
  change (iso (iso.symm x)).val = sample i
  rw [iso.apply_symm_apply]
  rfl

abbrev RootAutomorphism (P : AdjMatrix k) :=
  {p : Equiv.Perm (Fin k) // Matches P P p.toEmbedding}

abbrev MatchingRootFiber (A : AdjMatrix h) (P : AdjMatrix k) (base : Fin k ↪ Fin h) :=
  {e : Fin k ↪ Fin h // Matches A P e ∧ Set.range e = Set.range base}

noncomputable def rootAutomorphismEquiv {A : AdjMatrix h} {P : AdjMatrix k}
    {base : Fin k ↪ Fin h} (hbase : Matches A P base) :
    RootAutomorphism P ≃ MatchingRootFiber A P base where
  toFun p := ⟨p.1.toEmbedding.trans base,
    (fun i j => (hbase (p.1 i) (p.1 j)).trans (p.2 i j)), by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨p.1 i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨p.1.symm i, congrArg base (p.1.apply_symm_apply i)⟩⟩
  invFun e := ⟨rootCoordinates base e.1 e.2.2, by
    intro i j
    let p := rootCoordinates base e.1 e.2.2
    change P (p i) (p j) = P i j
    rw [← hbase (p i) (p j)]
    rw [rootCoordinates_eq, rootCoordinates_eq]
    exact e.2.1 i j⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply base.injective
    exact rootCoordinates_eq base (p.1.toEmbedding.trans base) _ i
  right_inv e := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact rootCoordinates_eq base e.1 e.2.2 i

open Finset

abbrev MatchingRoot (A : AdjMatrix h) (P : AdjMatrix k) :=
  {e : Fin k ↪ Fin h // Matches A P e}

private noncomputable def automorphismEmbeddingEquiv (P : AdjMatrix k) :
    RootAutomorphism P ≃ MatchingRoot P P where
  toFun p := ⟨p.1.toEmbedding, p.2⟩
  invFun e := ⟨e.1.equivOfFiniteSelfEmbedding, e.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl
  right_inv e := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    rfl

theorem sum_rootAutomorphismLists (P : AdjMatrix k) (f : List (Fin k) → ℤ) :
    (∑ p : RootAutomorphism P, f (List.ofFn p.1)) =
      ((compactRootLists P k P).map f).sum := by
  rw [sum_compactRootLists]
  rw [Subsingleton.elim (matchingFintype P k P) (inferInstance : Fintype (MatchingRoot P P))]
  exact (automorphismEmbeddingEquiv P).sum_comp (fun e => f (List.ofFn e.1))

def rootFootprint (root : Fin k ↪ Fin h) : Finset (Fin h) :=
  univ.map root

private theorem rootFootprint_coe (root : Fin k ↪ Fin h) :
    (rootFootprint root : Set (Fin h)) = Set.range root := by
  simp [rootFootprint, coe_map, Set.image_univ]

theorem rootFootprint_eq_iff (e f : Fin k ↪ Fin h) :
    rootFootprint e = rootFootprint f ↔ Set.range e = Set.range f := by
  rw [← rootFootprint_coe e, ← rootFootprint_coe f, coe_inj]

noncomputable def actRoot {A : AdjMatrix h} {P : AdjMatrix k} (e : MatchingRoot A P)
    (p : RootAutomorphism P) : MatchingRoot A P :=
  ⟨(rootAutomorphismEquiv e.2 p).1, (rootAutomorphismEquiv e.2 p).2.1⟩

private noncomputable def matchFootprintEquiv {A : AdjMatrix h} {P : AdjMatrix k}
    (e : MatchingRoot A P) :
    {f : MatchingRoot A P // rootFootprint f.1 = rootFootprint e.1} ≃
      MatchingRootFiber A P e.1 where
  toFun f := ⟨f.1.1, f.1.2, (rootFootprint_eq_iff f.1.1 e.1).1 f.2⟩
  invFun f := ⟨⟨f.1, f.2.1⟩, (rootFootprint_eq_iff f.1 e.1).2 f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_root_fiber {A : AdjMatrix h} {P : AdjMatrix k}
    (e : MatchingRoot A P) (score : MatchingRoot A P → ℤ) :
    (∑ f ∈ univ.filter (fun f : MatchingRoot A P => rootFootprint f.1 = rootFootprint e.1),
        score f) = ∑ p : RootAutomorphism P, score (actRoot e p) := by
  calc
    _ = ∑ f : {f : MatchingRoot A P // rootFootprint f.1 = rootFootprint e.1}, score f.1 :=
      sum_subtype _ (by simp) _
    _ = ∑ f : MatchingRootFiber A P e.1, score ⟨f.1, f.2.1⟩ :=
      (matchFootprintEquiv e).sum_comp (fun f => score ⟨f.1, f.2.1⟩)
    _ = _ := ((rootAutomorphismEquiv e.2).sum_comp (fun f => score ⟨f.1, f.2.1⟩)).symm

theorem sum_root_representatives {A : AdjMatrix h} {P : AdjMatrix k}
    (reps : Finset (MatchingRoot A P))
    (unique : Set.InjOn (fun e : MatchingRoot A P => rootFootprint e.1) (reps : Set _))
    (complete : ∀ e : MatchingRoot A P, ∃ f ∈ reps, rootFootprint f.1 = rootFootprint e.1)
    (score : MatchingRoot A P → ℤ) :
    (∑ e : MatchingRoot A P, score e) = ∑ f ∈ reps, ∑ p : RootAutomorphism P, score (actRoot f p) := by
  let key (e : MatchingRoot A P) := rootFootprint e.1
  have hkey : ∀ e : MatchingRoot A P, e ∈ univ → key e ∈ reps.image key := by
    intro e _
    obtain ⟨f, hf, he⟩ := complete e
    exact mem_image.mpr ⟨f, hf, he⟩
  calc
    _ = ∑ S ∈ reps.image key, ∑ e ∈ univ.filter (fun e => key e = S), score e :=
      (sum_fiberwise_of_maps_to hkey score).symm
    _ = ∑ f ∈ reps, ∑ e ∈ univ.filter (fun e => key e = key f), score e := sum_image unique
    _ = _ := by
      apply sum_congr rfl
      intro f _
      exact sum_root_fiber f score
end Erdos23Enumeration


