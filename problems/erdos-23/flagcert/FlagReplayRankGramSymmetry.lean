import FlagReplayGramSymmetryProof

namespace Erd23Core

/-- A relabeling of pair codes acts through a map on their compressed ranks. -/
def checkRelabeledRanks (d size : Nat) (ranks : Array Nat) (auto : List (Fin k))
    (rankMap : Array Nat) : Bool :=
  (List.range d).all fun a =>
    if canonicalCode k a then
      let r := ranks[a]?.getD size
      decide (r ≤ size ∧ ranks[(relabelPair auto a) % d]?.getD size =
        rankMap[r]?.getD size)
    else true

/-- A compressed coefficient vector transforms by a fixed sign. -/
def checkRankSign (size : Nat) (values : Array Int) (rankMap : Array Nat) (s : Int) : Bool :=
  (List.range (size + 1)).all fun a =>
    decide (values[rankMap[a]?.getD size]?.getD 0 = s * values[a]?.getD 0)

theorem checkFlagSign_of_rank_sign {d size : Nat} {ranks : Array Nat}
    {auto : List (Fin k)} {rankMap : Array Nat}
    (hRanks : checkRelabeledRanks d size ranks auto rankMap = true)
    {values : Array Int} {s : Int} (hSign : checkRankSign size values rankMap s = true) :
    checkFlagSign d size values ranks auto s = true := by
  refine List.all_eq_true.mpr (fun a ha => ?_)
  have bound := List.mem_range.mp ha
  by_cases hc : canonicalCode k a = true
  · have hMap := List.all_eq_true.mp hRanks a ha
    simp only [hc, if_true, decide_eq_true_eq] at hMap
    have hRank := List.all_eq_true.mp hSign _ (List.mem_range.mpr (Nat.lt_succ_of_le hMap.1))
    simpa only [hc, if_true, indexedFlagValue, Nat.mod_eq_of_lt bound, hMap.2] using hRank
  · simp [hc]

theorem checkGramSymmetry_of_rank_signs {d size : Nat} {ranks : Array Nat}
    {autos : List (List (Fin k))} {vectors : List (Nat × Array Int)}
    (h : ∀ auto ∈ autos, ∃ rankMap,
      checkRelabeledRanks d size ranks auto rankMap = true ∧
      (vectors.all fun (_, row) =>
        checkRankSign size row rankMap 1 || checkRankSign size row rankMap (-1)) = true) :
    checkGramSymmetry d size vectors ranks autos = true := by
  refine List.all_eq_true.mpr (fun auto hauto => ?_)
  obtain ⟨rankMap, hRanks, hSign⟩ := h auto hauto
  refine List.all_eq_true.mpr (fun row hrow => ?_)
  simpa only [Bool.or_eq_true_iff] using
    (Bool.or_eq_true_iff.mp (List.all_eq_true.mp hSign row hrow)).imp
      (checkFlagSign_of_rank_sign hRanks) (checkFlagSign_of_rank_sign hRanks)

#print axioms checkGramSymmetry_of_rank_signs

end Erd23Core

