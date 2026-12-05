import LocalResidualReplay

/-! Packed exact certificate records for saturated twelve-vertex residuals. -/

namespace Erdos23Catalogue.LocalReplay

open Erdos23Enumeration Erdos23Profile

/-- A cut record contains profiles packed in twelve-bit fields and cut or
degree rows packed in fields with a thirteen-bit tag. -/
inductive SaturatedRecord where
  | cut (word : ℕ) (lower : ℤ) (profiles rows : ℕ × ℕ)
  | bipartite (word left right : ℕ)

def SaturatedRecord.word : SaturatedRecord → ℕ
  | .cut word _ _ _ => word
  | .bipartite word _ _ => word

private def unpackProfiles (p : ℕ × ℕ) : List ℕ :=
  (List.range p.1).map fun i => (p.2 >>> (12 * i)) % 2 ^ 12

private def unpackRows (p : ℕ × ℕ) : List (Row 12 × ℕ) :=
  (List.range p.1).map fun i =>
    let entry := (p.2 >>> (77 * i)) % 2 ^ 77
    let tag := entry % 2 ^ 13
    let row := if h : tag < 12 then Row.degree ⟨tag, h⟩ else Row.cut (tag - 12)
    (row, entry >>> 13)

private def checkBipartite (word left right : ℕ) : Bool :=
  decide ((∃ i : Fin 12, left.testBit i.val = true) ∧
    (∀ i : Fin 12, left.testBit i.val = true → right.testBit i.val = false) ∧
    ∀ i j : Fin 12, adj word i.val j.val =
      ((left.testBit i.val && right.testBit j.val) ||
        (right.testBit i.val && left.testBit j.val)))

private def checkRecord (lo hi d beta : ℕ) : SaturatedRecord → Bool
  | .cut word lower profiles rows =>
    FastResidual.verifiesSaturated12FromList lo hi d beta word
      (unpackProfiles profiles) (unpackRows rows) lower
  | .bipartite word left right => checkBipartite word left right

def checkSaturatedRecords (lo hi d beta : ℕ) (records : List SaturatedRecord) : Bool :=
  records.all (checkRecord lo hi d beta)

private theorem checked_record {lo hi d beta : ℕ} {record : SaturatedRecord}
    (h : checkRecord lo hi d beta record = true) :
    (∃ rows : List (Row 12 × ℕ), ∃ lower,
      RootedProfile.verifiesSaturated lo hi d beta record.word rows lower) ∨
      completeBipartiteWord 12 record.word := by
  cases record with
  | cut word lower profiles rows =>
    exact Or.inl ⟨unpackRows rows, lower, FastResidual.verifies_of_verifiesSaturated12FromList h⟩
  | bipartite word left right =>
    exact Or.inr ⟨left, right, of_decide_eq_true h⟩

theorem checked_local_saturated_residual {lo hi d beta : ℕ} {table : GraphWordTable} {start : ℕ}
    {records : List SaturatedRecord}
    (hcheck : checkSaturatedRecords lo hi d beta records = true)
    (hsource : checkSources table start (records.map SaturatedRecord.word) = true)
    (i : Fin table.maskArray.size) (hi' : start ≤ i.val ∧ i.val < start + records.length) :
    (∃ rows : List (Row 12 × ℕ), ∃ lower,
      RootedProfile.verifiesSaturated lo hi d beta table.maskArray[i.val] rows lower) ∨
      completeBipartiteWord 12 table.maskArray[i.val] := by
  let j := i.val - start
  have hj : j < records.length := by dsimp [j]; omega
  let c := records[j]
  have hc := checked_record (List.all_eq_true.1 hcheck c (List.getElem_mem hj))
  have hword := source_at hsource i.val hi'.1 (by simpa using hi'.2)
  rw [List.getElem_map] at hword
  change c.word = table.word i.val at hword
  rw [← GraphWordTable.word_eq_getElem table i.val i.isLt] at hword
  rwa [hword] at hc

end Erdos23Catalogue.LocalReplay
