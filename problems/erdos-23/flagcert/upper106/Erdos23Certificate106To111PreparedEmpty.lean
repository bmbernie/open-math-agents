import Erdos23Certificate106To111Prepared

namespace Erdos23Certificate106To111Prepared
open Erdos23Enumeration Erdos23RegularEight
set_option maxRecDepth 12000

private def emptyPart (g : EvaluatedRootGroup 25 7 106 111) : ℤ :=
  certifiedEmptyScore (g.group.plainRows.map fun (w, row) => (w, row.graphRow))

set_option maxHeartbeats 0 in
private theorem emptyPart0 : emptyPart group0 = 0 := by
  simp only [emptyPart, group0, EvaluatedRootGroup.plain, checkedIndexedBlock,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart1 : emptyPart group1 = 0 := by
  simp only [emptyPart, group1, EvaluatedRootGroup.plain, checkedIndexedBlock,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart2 : emptyPart group2 = 0 := by
  simp only [emptyPart, group2, EvaluatedRootGroup.plain, checkedIndexedBlock,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart3 : emptyPart group3 = 0 := by
  simp only [emptyPart, group3, EvaluatedRootGroup.plain, checkedIndexedBlock,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart4 : emptyPart group4 = -201447704960941824000 := by
  simp only [emptyPart, group4, EvaluatedRootGroup.plain, checkedIndexedBlock,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart5 : emptyPart group5 = 0 := by
  simp only [emptyPart, group5, EvaluatedRootGroup.plain, checkedIndexedBlock,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart6 : emptyPart group6 = 0 := by
  simp only [emptyPart, group6, EvaluatedRootGroup.plain, checkedIndexedBlock,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart7 : emptyPart group7 = 0 := by
  simp only [emptyPart, group7, EvaluatedRootGroup.plain, checkedIndexedBlock,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart8 : emptyPart group8 = 0 := by
  simp only [emptyPart, group8, EvaluatedRootGroup.plain, checkedIndexedBlock,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart9 : emptyPart group9 = 0 := by
  simp only [emptyPart, group9, EvaluatedRootGroup.plain, checkedIndexedBlock,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart10 : emptyPart group10 = 0 := by
  simp only [emptyPart, group10, EvaluatedRootGroup.plain, checkedIndexedBlock,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart11 : emptyPart group11 = 0 := by
  simp only [emptyPart, group11, EvaluatedRootGroup.plain, checkedIndexedBlock,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart12 : emptyPart group12 = 0 := by
  simp only [emptyPart, group12, EvaluatedRootGroup.plain, checkedIndexedBlock,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

theorem negativeEmpty : computedScore 0 < 0 := by
  rw [computedScore_eq, ← certifiedEmptyScore_eq]
  have q : certifiedEmptyScore ((groups.flatMap RootedRowGroup.plainRows).map
        fun (w, row) => (w, row.graphRow)) =
      (emptyPart group0 + emptyPart group1 + emptyPart group2 + emptyPart group3 + emptyPart group4 + emptyPart group5 + emptyPart group6 + emptyPart group7 + emptyPart group8 + emptyPart group9 + emptyPart group10 + emptyPart group11 + emptyPart group12) := by
    simp only [groups, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      certifiedEmptyScore, emptyPart, List.sum_append, mul_add, add_zero]
    ring
  rw [q, emptyPart0, emptyPart1, emptyPart2, emptyPart3, emptyPart4, emptyPart5, emptyPart6, emptyPart7, emptyPart8, emptyPart9, emptyPart10, emptyPart11, emptyPart12]
  decide +kernel

end Erdos23Certificate106To111Prepared
