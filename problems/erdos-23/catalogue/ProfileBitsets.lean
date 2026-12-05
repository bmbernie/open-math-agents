import SparseRootedProfileCut

/-! A bit set of admissible profiles indexes subsets by their bit masks.
Each column is the set of all profiles containing one vertex. -/

namespace Erdos23Catalogue.ProfileBitsets

open Erdos23Enumeration Erdos23Profile

private def coordinate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, i =>
      if i = n then (2 ^ (2 ^ n) - 1) <<< (2 ^ n)
      else
        let previous := coordinate n i
        previous ||| (previous <<< (2 ^ n))

private theorem testBit_coordinate {n i : ℕ} (hi : i < n) (p : ℕ) :
    (coordinate n i).testBit p = (decide (p < 2 ^ n) && p.testBit i) := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    have hpow : (2 : ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    by_cases he : i = n
    · subst i
      simp only [coordinate, hpow]
      by_cases hp : p < 2 ^ n
      · simp [Nat.not_le_of_lt hp, Nat.testBit_lt_two_pow hp]
      · have h₁ : 2 ^ n ≤ p := by omega
        by_cases hp' : p < 2 ^ n + 2 ^ n
        · have h₂ : p - 2 ^ n < 2 ^ n := by omega
          have hbit : p.testBit n = true := by
            have hpq : p = 2 ^ n * 1 + (p - 2 ^ n) := by simp; omega
            calc
              p.testBit n = (2 ^ n * 1 + (p - 2 ^ n)).testBit n :=
                congrArg (fun x : ℕ => x.testBit n) hpq
              _ = true := by rw [Nat.testBit_two_pow_mul_add 1 h₂ n]; simp
          simp [h₁, h₂, hp', hbit]
        · have h₂ : ¬ p - 2 ^ n < 2 ^ n := by omega
          simp [h₂, hp']
    · have hlt : i < n := by omega
      simp only [coordinate, if_neg he, Nat.testBit_or, Nat.testBit_shiftLeft, ih hlt, hpow]
      by_cases hp : p < 2 ^ n
      · have hp' : p < 2 ^ n + 2 ^ n := by omega
        simp [hp, hp', Nat.not_le_of_lt hp]
      · have hge : 2 ^ n ≤ p := by omega
        by_cases hp' : p < 2 ^ n + 2 ^ n
        · have hsub : p - 2 ^ n < 2 ^ n := by omega
          have hbit : (p - 2 ^ n).testBit i = p.testBit i := by
            have hpq : p = 2 ^ n + (p - 2 ^ n) := by omega
            exact (Nat.testBit_two_pow_add_gt hlt _).symm.trans
              (congrArg (fun x : ℕ => x.testBit i) hpq.symm)
          simp [hp, hp', hge, hsub, hbit]
        · have hsub : ¬ p - 2 ^ n < 2 ^ n := by omega
          simp [hp, hp', hsub]

private def full : ℕ := 2 ^ (2 ^ 12) - 1

private def coordinates : Array ℕ := ((List.range 12).map (coordinate 12)).toArray

private def plane (i : ℕ) : ℕ := coordinates[i]?.getD 0

private theorem testBit_plane {i p : ℕ} (hi : i < 12) (hp : p < 2 ^ 12) :
    (plane i).testBit p = p.testBit i := by
  have hget : coordinates[i]? = some (coordinate 12 i) := by
    simp [coordinates, List.getElem?_range hi]
  rw [plane, hget, Option.getD_some, testBit_coordinate hi p, decide_eq_true hp, Bool.true_and]

private theorem testBit_full {p : ℕ} (hp : p < 2 ^ 12) : full.testBit p = true := by
  rw [full, Nat.testBit_two_pow_sub_one, decide_eq_true hp]

private def unionSets (s : List ℕ) : ℕ := s.foldr (· ||| ·) 0

private def intersectSets (s : List ℕ) : ℕ := s.foldr (· &&& ·) full

private theorem testBit_unionSets (s : List ℕ) (p : ℕ) :
    (unionSets s).testBit p = true ↔ ∃ a ∈ s, a.testBit p = true := by
  induction s with
  | nil => simp [unionSets]
  | cons a s ih =>
    change (a ||| unionSets s).testBit p = true ↔ _
    simp [Nat.testBit_or, ih]

private theorem testBit_intersectSets {s : List ℕ} {p : ℕ} (hp : p < 2 ^ 12)
    (h : ∀ a ∈ s, a.testBit p = true) : (intersectSets s).testBit p = true := by
  induction s with
  | nil => exact testBit_full hp
  | cons a s ih =>
    have ha := h a List.mem_cons_self
    have hs := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simpa only [intersectSets, List.foldr_cons, Nat.testBit_and, ha, Bool.true_and] using hs

private def independentClauses (word : ℕ) : List ℕ :=
  (List.range 12).flatMap fun j =>
    ((List.range j).filter fun i => adj word i j).map fun i =>
      full ^^^ (plane i &&& plane j)

private def dominationClauses (word : ℕ) : List ℕ :=
  (List.range 12).map fun i =>
    unionSets (((List.range 12).filter fun j => (j == i) || adj word i j).map plane)

/-- Bit (p) is set for every independent dominating profile (p). -/
def allowed (word : ℕ) : ℕ :=
  intersectSets (independentClauses word ++ dominationClauses word)

theorem testBit_allowed {word p : ℕ} (hp : p < 2 ^ 12)
    (hind : independentMask 12 word p) (hdom : RootedProfile.dominatingMask 12 word p) :
    (allowed word).testBit p = true := by
  apply testBit_intersectSets hp
  intro clause hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨j, hj, hclause⟩ := List.mem_flatMap.1 hc
    obtain ⟨i, himem, rfl⟩ := List.mem_map.1 hclause
    obtain ⟨hi, hadj⟩ := List.mem_filter.1 himem
    have hj' := List.mem_range.1 hj
    have hi' : i < 12 := (List.mem_range.1 hi).trans hj'
    have hfalse : (p.testBit i && p.testBit j) = false := by
      cases hpi : p.testBit i <;> cases hpj : p.testBit j <;> try rfl
      exact False.elim (Bool.false_ne_true ((hind ⟨i, hi'⟩ ⟨j, hj'⟩ hpi hpj).symm.trans hadj))
    simp only [Nat.testBit_xor, testBit_full hp, Nat.testBit_and, testBit_plane hi' hp,
      testBit_plane hj' hp, hfalse, Bool.true_xor, Bool.not_false]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    have hi' := List.mem_range.1 hi
    have hnear : ∃ j < 12, p.testBit j = true ∧ ((j == i) || adj word i j) = true := by
      cases hpi : p.testBit i
      · obtain ⟨j, hj, hji⟩ := hdom ⟨i, hi'⟩ hpi
        exact ⟨j.val, j.isLt, hj, by simp [hji]⟩
      · exact ⟨i, hi', hpi, by simp⟩
    obtain ⟨j, hj, hjp, hq⟩ := hnear
    apply (testBit_unionSets _ _).2
    exact ⟨plane j, List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hj, hq⟩, rfl⟩,
      (testBit_plane hj hp).trans hjp⟩

/-- Check that the recorded profiles include every independent dominating profile. -/
def covers (word : ℕ) (profiles : List ℕ) : Bool :=
  (allowed word &&& unionSets (profiles.map (fun p => 2 ^ p))) == allowed word

theorem mem_of_covers {word mask : ℕ} {profiles : List ℕ}
    (h : covers word profiles = true) (hp : mask < 2 ^ 12)
    (hind : independentMask 12 word mask) (hdom : RootedProfile.dominatingMask 12 word mask) :
    mask ∈ profiles := by
  have heq : allowed word &&& unionSets (profiles.map (fun p => 2 ^ p)) = allowed word :=
    beq_iff_eq.1 h
  have hh := congrArg (fun x : ℕ => x.testBit mask) heq
  change (allowed word &&& unionSets (profiles.map (fun p => 2 ^ p))).testBit mask =
    (allowed word).testBit mask at hh
  rw [Nat.testBit_and, testBit_allowed hp hind hdom, Bool.true_and] at hh
  obtain ⟨w, hw, hwbit⟩ := (testBit_unionSets _ _).1 hh
  obtain ⟨p, hmem, rfl⟩ := List.mem_map.1 hw
  have he : p = mask := by simpa [Nat.testBit_two_pow] using hwbit
  simpa [he] using hmem

end Erdos23Catalogue.ProfileBitsets
