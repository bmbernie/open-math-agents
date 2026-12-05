import DegreeFourStarReplay

/-! Evaluate the counts of exterior star profiles using lists of labels. -/

namespace Erdos23Catalogue.DegreeFourStarCoverage

open Erdos23Enumeration Finset

def profileSizeList {n : ℕ} (A : AdjMatrix n) (v x : Fin n) : ℕ :=
  ((List.finRange n).filter fun y => A v y && A x y).length

theorem profileSizeList_eq {n : ℕ} (A : AdjMatrix n) (v x : Fin n) :
    profileSizeList A v x = starProfileSize A v x := by
  unfold profileSizeList starProfileSize
  let xs := (List.finRange n).filter fun y => A v y && A x y
  have labels : xs.toFinset = (univ.filter fun y => A v y = true).filter fun y => A x y = true := by
    ext y
    simp [xs]
  exact (List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)).symm.trans
    (congrArg Finset.card labels)

def profileCountList {n : ℕ} (A : AdjMatrix n) (v : Fin n) (size : ℕ) : ℕ :=
  ((List.finRange n).filter fun x => x != v && !A v x && (profileSizeList A v x == size)).length

theorem profileCountList_eq {n : ℕ} (A : AdjMatrix n) (v : Fin n) (size : ℕ) :
    profileCountList A v size = starProfileCount A v size := by
  unfold profileCountList starProfileCount
  let xs := (List.finRange n).filter fun x => x != v && !A v x && (profileSizeList A v x == size)
  have labels : xs.toFinset = (univ.filter fun x => x ≠ v ∧ A v x = false).filter
      (fun x => starProfileSize A v x = size) := by
    ext x
    simp [xs, profileSizeList_eq, and_assoc]
  change xs.length = _
  -- This second filtered finset is exactly the exterior-profile count.
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), labels]
  rfl

end Erdos23Catalogue.DegreeFourStarCoverage
