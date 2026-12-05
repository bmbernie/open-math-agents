import GroupedGraphRows
import FlagHosts5

/-! An exact flag certificate for the 80-edge case. -/

namespace Erdos23Edges80
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def group0 : RootedRowGroup 25 5 80 80 := ⟨2, 0x1, [
  (275892871980000000000, ⟨RootedGraphRow.ofUpper (k := 2) (by decide) 0x1, by decide⟩),
  (110477613730000000000, ⟨RootedGraphRow.ofCutCodes (k := 2) (by decide) 0x1 0x3 0x1 0x0, by decide⟩)]⟩

private def group1 : RootedRowGroup 25 5 80 80 := ⟨3, 0x0, [
  (188858554500000000000, ⟨RootedGraphRow.ofLower (k := 3) (by decide) 0x0, by decide⟩),
  (260773946180000000000, ⟨RootedGraphRow.ofCutCodes (k := 3) (by decide) 0x0 0x7 0x1 0x0, by decide⟩),
  (13922999101, ⟨RootedGraphRow.ofMomentCodes (k := 3) (r := 1) (by decide) 0x0 [(0x1, -16295), (0x2, -60710), (0x3, -8449), (0x4, 77005), (0x5, 6661), (0x6, 1788)], by decide⟩),
  (52113840404, ⟨RootedGraphRow.ofMomentCodes (k := 3) (r := 1) (by decide) 0x0 [(0x0, -46891), (0x1, 22621), (0x2, 22621), (0x3, 36901), (0x4, 22621), (0x5, 36901), (0x6, 36901), (0x7, 46703)], by decide⟩)]⟩

private def group2 : RootedRowGroup 25 5 80 80 := ⟨3, 0x1, [
  (860618927520000000000, ⟨RootedGraphRow.ofUpper (k := 3) (by decide) 0x1, by decide⟩),
  (430943152860000000000, ⟨RootedGraphRow.ofCutCodes (k := 3) (by decide) 0x1 0x7 0x1 0x0, by decide⟩),
  (22316747901, ⟨RootedGraphRow.ofMomentCodes (k := 3) (r := 1) (by decide) 0x1 [(0x0, -24303), (0x1, -16948), (0x2, -16948), (0x4, 80469), (0x5, 34348), (0x6, 34348)], by decide⟩)]⟩

private def group3 : RootedRowGroup 25 5 80 80 := ⟨3, 0x3, [
  (169214192400000000000, ⟨RootedGraphRow.ofCutCodes (k := 3) (by decide) 0x3 0x6 0x3 0x0, by decide⟩),
  (204353213130000000000, ⟨RootedGraphRow.ofCutCodes (k := 3) (by decide) 0x3 0x4 0x6 0x0, by decide⟩),
  (3827578971, ⟨RootedGraphRow.ofMomentCodes (k := 3) (r := 1) (by decide) 0x3 [(0x0, -56590), (0x1, 82198), (0x2, 2285), (0x4, 2285), (0x6, -5542)], by decide⟩),
  (50863150038, ⟨RootedGraphRow.ofMomentCodes (k := 3) (r := 1) (by decide) 0x3 [(0x0, 51585), (0x1, 12229), (0x2, -45514), (0x4, -45514), (0x6, -55194)], by decide⟩)]⟩

private def group4 : RootedRowGroup 25 5 80 80 := ⟨2, 0x0, [
  (1787330204, ⟨RootedGraphRow.ofMomentCodes (k := 2) (r := 1) (by decide) 0x0 [(0x0, -44266), (0x1, 50231), (0x2, 50231), (0x3, 54719)], by decide⟩)]⟩

private def groups : List (RootedRowGroup 25 5 80 80) := [group0, group1, group2, group3, group4]

private theorem host0 : groupedScoreExec groups (matrix 5 0x0) < 0 := by
  decide +kernel

private theorem host1 : groupedScoreExec groups (matrix 5 0x1) < 0 := by
  decide +kernel

private theorem host2 : groupedScoreExec groups (matrix 5 0x21) < 0 := by
  decide +kernel

private theorem host3 : groupedScoreExec groups (matrix 5 0x61) < 0 := by
  decide +kernel

private theorem host4 : groupedScoreExec groups (matrix 5 0x3) < 0 := by
  decide +kernel

private theorem host5 : groupedScoreExec groups (matrix 5 0xb) < 0 := by
  decide +kernel

private theorem host6 : groupedScoreExec groups (matrix 5 0x4b) < 0 := by
  decide +kernel

private theorem host7 : groupedScoreExec groups (matrix 5 0x8b) < 0 := by
  decide +kernel

private theorem host8 : groupedScoreExec groups (matrix 5 0x13) < 0 := by
  decide +kernel

private theorem host9 : groupedScoreExec groups (matrix 5 0x113) < 0 := by
  decide +kernel

private theorem host10 : groupedScoreExec groups (matrix 5 0x313) < 0 := by
  decide +kernel

private theorem host11 : groupedScoreExec groups (matrix 5 0x33) < 0 := by
  decide +kernel

private theorem host12 : groupedScoreExec groups (matrix 5 0x73) < 0 := by
  decide +kernel

private theorem host13 : groupedScoreExec groups (matrix 5 0x1b3) < 0 := by
  decide +kernel

theorem eliminates (A : AdjMatrix 25) (bad : CutObstruction 25 80 80 A) : False := by
  apply certificate_eliminates_obstruction (by decide) Erdos23FlagHosts.covered5
    ((groups.flatMap RootedRowGroup.plainRows).map fun (w, r) => (w, r.graphRow)) _ bad
  intro word hword
  rw [← groupedScoreExec_eq]
  have hosts : word = 0x0 ∨ word = 0x1 ∨ word = 0x21 ∨ word = 0x61 ∨ word = 0x3 ∨ word = 0xb ∨ word = 0x4b ∨ word = 0x8b ∨ word = 0x13 ∨ word = 0x113 ∨ word = 0x313 ∨ word = 0x33 ∨ word = 0x73 ∨ word = 0x1b3 := by
    simpa [Erdos23FlagHosts.masks5] using hword
  rcases hosts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host0
  · exact host1
  · exact host2
  · exact host3
  · exact host4
  · exact host5
  · exact host6
  · exact host7
  · exact host8
  · exact host9
  · exact host10
  · exact host11
  · exact host12
  · exact host13

end Erdos23Edges80
