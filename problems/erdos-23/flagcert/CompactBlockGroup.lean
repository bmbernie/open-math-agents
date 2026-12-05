import CertifiedBlockGroup
import CompactMomentTwo

/-! Direct evaluation of verified Gram tables on compact root lists. -/

namespace Erdos23Enumeration

private def compactTable (A : AdjMatrix h) (k word : ℕ) : CompactRootTable A k word :=
  ⟨compactRootLists A k (matrix k word), rfl⟩

def EvaluatedRootGroup.compactOne {n h lo hi k : ℕ} (word : ℕ)
    (fit : k + 2 ≤ h) (rows : MomentBlockRows) (T : SparseMomentTable)
    (covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ T.codes)
    (verified : T.insideOK rows (2 ^ k) = true) : EvaluatedRootGroup n h lo hi where
  group := ⟨k, word, momentBlockRows (r := 1) fit word rows⟩
  evaluate B _ := compactMomentOneBlock n B (compactTable B k word) fun a b =>
    T.coefficient (Fin.ofNat (2 ^ k) a) (Fin.ofNat (2 ^ k) b)
  correct B roots := by
    have identify (a : Fin (2 ^ k)) : Fin.ofNat (2 ^ k) a.val = a :=
      Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rw [compactMomentOneBlock_eq n B (compactTable B k word) roots]
    simp only [identify, T.checkInside rows covers verified]
    exact momentBlockExec_eq B roots fit (codeBound_one k) rows

def EvaluatedRootGroup.compactTwo {n h lo hi k d : ℕ} [NeZero d] (word : ℕ)
    (fit : k + 4 ≤ h) (bound : FlagCodeBound k 2 d) (rows : MomentBlockRows)
    (T : SparseMomentTable) (covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ T.codes)
    (verified : T.insideOK rows d = true) : EvaluatedRootGroup n h lo hi where
  group := ⟨k, word, momentBlockRows (r := 2) fit word rows⟩
  evaluate B _ := compactMomentTwoBlock n B (compactTable B k word) fun a b =>
    T.coefficient (Fin.ofNat d a) (Fin.ofNat d b)
  correct B roots := by
    have identify (a : Fin d) : Fin.ofNat d a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rw [compactMomentTwoBlock_eq n B (compactTable B k word) roots bound]
    simp only [identify, T.checkInside rows covers verified]
    exact momentBlockExec_eq B roots fit bound rows

end Erdos23Enumeration
