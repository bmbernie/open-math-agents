import FastResidualCertificates

/-! Soundness of residual certificate windows containing only local graph words. -/

namespace Erdos23Catalogue.LocalReplay

open Erdos23Enumeration Erdos23Profile

structure Extension where
  source : ℕ
  targets : Array ℕ
  indices : List ℕ
  witnesses : ℕ × ℕ

def checkExtensions (n lower : ℕ) (next : GraphWordTable) (records : List Extension) : Bool :=
  records.all fun e =>
    checkLocalExtensions n lower e.source e.targets e.witnesses &&
      checkTargetIndices next e.targets e.indices

def checkSources (previous : GraphWordTable) (start : ℕ) (words : List ℕ) : Bool :=
  words == (List.range' start words.length).map previous.word

theorem source_at {previous : GraphWordTable} {start : ℕ} {words : List ℕ}
    (h : checkSources previous start words = true)
    (i : ℕ) (hlo : start ≤ i) (hi : i < start + words.length) :
    words[i - start] = previous.word i := by
  have hj : i - start < words.length := by omega
  have he : words = (List.range' start words.length).map previous.word := beq_iff_eq.1 h
  have hm := congrArg (fun xs : List ℕ => xs[i - start]?) he
  simp only [List.getElem?_eq_getElem hj] at hm
  rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hj),
    List.getElem_range', Option.map_some, Nat.one_mul, Nat.add_sub_of_le hlo] at hm
  exact Option.some.inj hm

theorem checked_local_extensions {n lower : ℕ} {previous next : GraphWordTable} {start : ℕ}
    {records : List Extension} (hcheck : checkExtensions n lower next records = true)
    (hsource : checkSources previous start (records.map Extension.source) = true)
    (i : Fin previous.maskArray.size) (hi : start ≤ i.val ∧ i.val < start + records.length) :
    ∃ (targets : Array ℕ) (witnesses : ℕ × ℕ),
      checkLocalExtensions n lower previous.maskArray[i.val] targets witnesses = true ∧
        targets.toList ⊆ next.maskArray.toList := by
  let j := i.val - start
  have hj : j < records.length := by dsimp [j]; omega
  let e := records[j]
  have hm : e ∈ records := List.getElem_mem hj
  have hrec := List.all_eq_true.1 hcheck e hm
  rw [Bool.and_eq_true] at hrec
  have hsource' := source_at hsource i.val hi.1 (by simpa using hi.2)
  rw [List.getElem_map] at hsource'
  change e.source = previous.word i.val at hsource'
  rw [← GraphWordTable.word_eq_getElem previous i.val i.isLt] at hsource'
  refine ⟨e.targets, e.witnesses, ?_, included_of_checked_target_indices hrec.2⟩
  simpa only [← hsource'] using hrec.1

structure Cut where
  word : ℕ
  lower : ℤ
  rows : List (Row 11 × ℕ)

def checkCuts (lo hi d beta : ℕ) (records : List Cut) : Bool :=
  records.all fun c => FastResidual.verifies11 lo hi d beta c.word c.rows c.lower

theorem checked_local_cuts {lo hi d beta : ℕ} {table : GraphWordTable} {start : ℕ}
    {records : List Cut} (hcheck : checkCuts lo hi d beta records = true)
    (hsource : checkSources table start (records.map Cut.word) = true)
    (i : Fin table.maskArray.size) (hi' : start ≤ i.val ∧ i.val < start + records.length) :
    ∃ rows : List (Row 11 × ℕ), ∃ lower,
      verifies lo hi d beta table.maskArray[i.val] rows lower := by
  let j := i.val - start
  have hj : j < records.length := by dsimp [j]; omega
  let c := records[j]
  have hm : c ∈ records := List.getElem_mem hj
  have hrec := FastResidual.verifies_of_verifies11 (List.all_eq_true.1 hcheck c hm)
  have hsource' := source_at hsource i.val hi'.1 (by simpa using hi'.2)
  rw [List.getElem_map] at hsource'
  change c.word = table.word i.val at hsource'
  rw [← GraphWordTable.word_eq_getElem table i.val i.isLt] at hsource'
  exact ⟨c.rows, c.lower, hsource' ▸ hrec⟩

end Erdos23Catalogue.LocalReplay
