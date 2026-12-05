import FlagReplayCoreThree
import SmallFlagCodes

/-! The compact code table agrees with the ordinary unlabeled flag code. -/

namespace Erdos23Enumeration

private def threeProfiles (a b c : Bool) : Fin 3 → Fin 1 → Bool :=
  fun i _ => ![a,b,c] i

private def threeMatrix (ab ac bc : Bool) : AdjMatrix 3 :=
  ![![false, ab, ac], ![ab, false, bc], ![ac, bc, false]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
private theorem rankThree_exact (a b c ab ac bc : Bool) :
    Erd23Core.rankThree (Erd23Core.rawThree a b c ab ac bc) =
      smallFlagCode (threeProfiles a b c) (threeMatrix ab ac bc) := by
  cases a <;> cases b <;> cases c <;> cases ab <;> cases ac <;> cases bc <;> decide +kernel

theorem tripleCode_exact {h : ℕ} (A : AdjMatrix h) (symm : Symmetric A)
    (loopless : ∀ v, A v v = false) (root : Fin 1 ↪ Fin h) (e : Fin 3 ↪ ↥(Set.range root)ᶜ)
    (bound : ∀ (p : Fin 3 → Fin 1 → Bool) (B : AdjMatrix 3), smallFlagCode p B < 64) :
    Erd23Core.tripleCode A (root 0) ((e 0).val, (e 1).val, (e 2).val) =
      (⟨smallFlagCode (fun i => rootProfile A root (e i).val)
        (sample A (e.trans (Function.Embedding.subtype _))), bound _ _⟩ : Fin 64).val := by
  unfold Erd23Core.tripleCode
  rw [rankThree_exact]
  congr 1
  · funext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    fin_cases i <;> rfl
  · funext i j
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (loopless _).symm | exact symm _ _

end Erdos23Enumeration
