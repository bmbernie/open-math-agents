import IndependentCoreFastMasks
import IndependentCoreSlope

/-! Check a single slope against the actual neighborhood cuts of a numbered core. -/

namespace N5Reduction.IndependentCoreSlope

open Finset Erdos23Enumeration IndependentCoreMask

def rowMask (word r : ℕ) : ℕ := encodeMask 13 (adj word r)

def rowMasks (word : ℕ) : List ℕ := (List.range 13).map (rowMask word)

def maskPenalty (neighbors : List ℕ) (mask : ℕ) : ℕ :=
  let size := countThirteen mask
  (neighbors.map fun row =>
    let hit := countThirteen (mask &&& row)
    min hit (size - hit)).sum

def verifiesSlope (word p q : ℕ) (neighbors : List ℕ) : Bool :=
  let degrees := neighbors.map countThirteen
  let edges := degrees.sum / 2
  let squares := (degrees.map (fun d => d ^ 2)).sum
  (neighbors == rowMasks word) && (Erdos23Catalogue.FastResidual.independentProfiles word 13).all
    (fun mask =>
      let size := countThirteen mask
      if 4 ≤ size ∧ size ≤ 9 then
        decide (slopeInequality edges squares p q size (maskPenalty neighbors mask))
      else true)

private theorem sum_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

theorem rowMask_bit (word : ℕ) (r i : Fin 13) :
    (rowMask word r.val).testBit i.val = adj word r.val i.val := by
  rw [rowMask, testBit_encodeMask, decide_eq_true i.isLt, Bool.true_and]

private theorem row_degree (word : ℕ) (r : Fin 13) :
    countThirteen (rowMask word r.val) = degree (matrix 13 word) r := by
  simp only [countThirteen_eq, Erdos23Profile.ones_eq_sum, rowMask_bit, degree, matrix]
  rfl

theorem maskPenalty_eq (word mask : ℕ) : maskPenalty (rowMasks word) mask =
    ∑ r : Fin 13, min (∑ i : Fin 13, if mask.testBit i.val && adj word r.val i.val then 1 else 0)
      (Erdos23Profile.ones 13 mask - ∑ i : Fin 13, if mask.testBit i.val && adj word r.val i.val then 1 else 0) := by
  simp only [maskPenalty, rowMasks, List.map_map, sum_range, Function.comp_def, countThirteen_eq]
  apply sum_congr rfl
  intro r _
  congr 1 <;>
    simp only [Erdos23Profile.ones_eq_sum, Nat.testBit_and, rowMask_bit]

theorem slope_of_verifiesSlope {word p q mask : ℕ} {neighbors : List ℕ}
    (checked : verifiesSlope word p q neighbors = true) (fit : mask < 2 ^ 13)
    (independent : Erdos23Profile.independentMask 13 word mask)
    (hmin : 4 ≤ Erdos23Profile.ones 13 mask) (hmax : Erdos23Profile.ones 13 mask ≤ 9) :
    slopeInequality (Erdos23Profile.maskEdges 13 word)
      (∑ v : Fin 13, (degree (matrix 13 word) v)^2) p q (Erdos23Profile.ones 13 mask)
      (maskPenalty (rowMasks word) mask) := by
  simp only [verifiesSlope, Bool.and_eq_true, beq_iff_eq,
    Erdos23Catalogue.FastResidual.independentProfiles_eq] at checked
  obtain ⟨rfl, rows⟩ := checked
  have h := List.all_eq_true.1 rows mask (mem_independentProfiles fit independent)
  rw [countThirteen_eq, if_pos ⟨hmin, hmax⟩, decide_eq_true_eq] at h
  simpa only [rowMasks, List.map_map, Function.comp_def, sum_range, row_degree,
    Erdos23Profile.maskEdges, orderedEdges] using h

structure SlopeEntry where
  word : ℕ
  numerator : ℕ
  denominator : ℕ
  neighbors : List ℕ

def SlopeEntry.checked (entry : SlopeEntry) : Bool :=
  verifiesSlope entry.word entry.numerator entry.denominator entry.neighbors

theorem SlopeEntry.checked_of_mem {entries : List SlopeEntry}
    (checked : entries.all SlopeEntry.checked = true) {entry : SlopeEntry} (mem : entry ∈ entries) :
    verifiesSlope entry.word entry.numerator entry.denominator entry.neighbors = true :=
  List.all_eq_true.1 checked entry mem

end N5Reduction.IndependentCoreSlope
