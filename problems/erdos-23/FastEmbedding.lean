import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fin.Basic

/-! Enumerate injective samples by adding an unused vertex at each step. -/

namespace Erdos23Enumeration

open Finset

@[instance_reducible] def sampleFintype (α : Type*) [Fintype α] [DecidableEq α] :
    (k : ℕ) → Fintype (Fin k ↪ α)
  | 0 =>
    { elems := {Function.Embedding.ofIsEmpty}
      complete := fun x => mem_singleton.2 (Function.Embedding.ext (fun i => Fin.elim0 i)) }
  | k + 1 =>
    letI : Fintype (Fin k ↪ α) := sampleFintype α k
    letI : ∀ e : Fin k ↪ α, Fintype {x // x ∉ Set.range e} := fun e => by
      letI : DecidablePred (fun x => x ∉ Set.range e) := fun x =>
        decidable_of_iff (x ∉ (univ : Finset (Fin k)).map e) (by simp)
      infer_instance
    Fintype.ofEquiv (Σ e : Fin k ↪ α, {x // x ∉ Set.range e})
      (Equiv.embeddingFinSucc k α).symm

def sumSamples {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} {R : Type*}
    [AddCommMonoid R] (f : (Fin k ↪ α) → R) : R :=
  (@Finset.univ _ (sampleFintype α k)).sum f

theorem sumSamples_eq {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} {R : Type*}
    [AddCommMonoid R] (f : (Fin k ↪ α) → R) :
    sumSamples f = ∑ e, f e := by
  unfold sumSamples
  rw [Subsingleton.elim (sampleFintype α k) (inferInstance : Fintype (Fin k ↪ α))]

end Erdos23Enumeration
