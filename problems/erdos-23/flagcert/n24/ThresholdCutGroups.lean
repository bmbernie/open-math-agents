import ThresholdCutRows
import GroupEmptyReplay

namespace Erdos23Enumeration

/-- A set of threshold rows sharing the same rooted pattern. -/
structure ThresholdRootedGroup (n h lo hi : ℕ) (threshold : ℤ) where
  rootOrder : ℕ
  word : ℕ
  rows : List (ℕ × {r : ThresholdRootedRow n h lo hi threshold //
    r.row.rootOrder = rootOrder ∧ r.row.word = word})

def ThresholdRootedGroup.boundedRows (g : ThresholdRootedGroup n h lo hi threshold) :
    List (ℕ × ThresholdRootedRow n h lo hi threshold) :=
  g.rows.map fun (weight, row) => (weight, row.val)

def ThresholdRootedGroup.rootedGroup (g : ThresholdRootedGroup n h lo hi threshold) :
    RootedRowGroup n h lo hi :=
  ⟨g.rootOrder, g.word, g.rows.map fun (weight, row) => (weight, ⟨row.val.row, row.property⟩)⟩

theorem thresholdGraphRows_eq_grouped (groups : List (ThresholdRootedGroup n h lo hi threshold)) :
    thresholdGraphRows (groups.flatMap ThresholdRootedGroup.boundedRows) =
      ((groups.map ThresholdRootedGroup.rootedGroup).flatMap RootedRowGroup.plainRows).map
        (fun (w, r) => (w, r.graphRow)) := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.map_append, thresholdGraphRows] at ih ⊢
    rw [ih]
    simp only [ThresholdRootedGroup.boundedRows, RootedRowGroup.plainRows,
      ThresholdRootedGroup.rootedGroup, List.map_map, Function.comp_def]

end Erdos23Enumeration
