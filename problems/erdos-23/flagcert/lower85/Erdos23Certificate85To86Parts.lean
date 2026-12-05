import Erdos23Certificate85To86Compact
set_option linter.unusedSimpArgs false

namespace Erdos23Certificate85To86Optimized
open Erdos23Enumeration
set_option maxRecDepth 12000

def chunk (B : AdjMatrix 7) (i : ℕ) : List (EvaluatedRootCache B 25 85 86) :=
  ((compactCache B).drop (3*i)).take 3

def scoreChunk (word i : ℕ) : ℤ :=
  let B := matrix 7 word
  evaluateWithCache B (chunk B i)

theorem sumChunks (word : ℕ) :
  scoreChunk word 0 + scoreChunk word 1 + scoreChunk word 2 + scoreChunk word 3 + scoreChunk word 4 + scoreChunk word 5 + scoreChunk word 6 + scoreChunk word 7 + scoreChunk word 8 = compactScore word := by
  let B := matrix 7 word
  have hs : chunk B 0 ++ chunk B 1 ++ chunk B 2 ++ chunk B 3 ++ chunk B 4 ++ chunk B 5 ++ chunk B 6 ++ chunk B 7 ++ chunk B 8 = compactCache B := rfl
  change _ = evaluateWithCache B (compactCache B)
  rw [← hs]
  simp only [scoreChunk, evaluateWithCache, List.map_append, List.sum_append, B]

private def emptyPart (g : EvaluatedRootGroup 25 7 85 86) : ℤ :=
  certifiedEmptyScore (g.group.plainRows.map fun (w, row) => (w, row.graphRow))

set_option maxHeartbeats 0 in
private theorem emptyPart0 : emptyPart group0 = -3135719955398671872000000000000000 := by
  simp only [emptyPart, group0, tables9, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart1 : emptyPart group1 = 0 := by
  simp only [emptyPart, group1, EvaluatedRootGroup.plain, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart2 : emptyPart group2 = 0 := by
  simp only [emptyPart, group2, EvaluatedRootGroup.plain, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart3 : emptyPart group3 = 0 := by
  simp only [emptyPart, group3, EvaluatedRootGroup.plain, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart4 : emptyPart group4 = 0 := by
  simp only [emptyPart, group4, EvaluatedRootGroup.plain, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart5 : emptyPart group5 = 0 := by
  simp only [emptyPart, group5, EvaluatedRootGroup.plain, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart6 : emptyPart group6 = 0 := by
  simp only [emptyPart, group6, EvaluatedRootGroup.plain, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart7 : emptyPart group7 = 0 := by
  simp only [emptyPart, group7, EvaluatedRootGroup.plain, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart8 : emptyPart group8 = 86834273844237548615530790400000 := by
  simp only [emptyPart, group8, EvaluatedRootGroup.plain, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart9 : emptyPart group9 = 0 := by
  simp only [emptyPart, group9, EvaluatedRootGroup.plain, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart10 : emptyPart group10 = 0 := by
  simp only [emptyPart, group10, tables13, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart11 : emptyPart group11 = 0 := by
  simp only [emptyPart, group11, EvaluatedRootGroup.plain, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart12 : emptyPart group12 = 0 := by
  simp only [emptyPart, group12, EvaluatedRootGroup.plain, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart13 : emptyPart group13 = 0 := by
  simp only [emptyPart, group13, tables13, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart14 : emptyPart group14 = 0 := by
  simp only [emptyPart, group14, tables14, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart15 : emptyPart group15 = 0 := by
  simp only [emptyPart, group15, tables17, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart16 : emptyPart group16 = 0 := by
  simp only [emptyPart, group16, EvaluatedRootGroup.plain, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart17 : emptyPart group17 = 0 := by
  simp only [emptyPart, group17, EvaluatedRootGroup.plain, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart18 : emptyPart group18 = 3048744103603869721015205301600000 := by
  simp only [emptyPart, group18, tables18, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart19 : emptyPart group19 = 0 := by
  simp only [emptyPart, group19, tables19, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart20 : emptyPart group20 = 0 := by
  simp only [emptyPart, group20, tables20, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart21 : emptyPart group21 = 0 := by
  simp only [emptyPart, group21, tables21, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart22 : emptyPart group22 = 0 := by
  simp only [emptyPart, group22, tables22, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart23 : emptyPart group23 = 0 := by
  simp only [emptyPart, group23, tables23, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart24 : emptyPart group24 = 0 := by
  simp only [emptyPart, group24, tables25, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart25 : emptyPart group25 = 0 := by
  simp only [emptyPart, group25, EvaluatedRootGroup.plain, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

set_option maxHeartbeats 0 in
private theorem emptyPart26 : emptyPart group26 = 0 := by
  simp only [emptyPart, group26, tables26, EvaluatedRootGroup.block,
    RootedRowGroup.plainRows, certifiedEmptyScore, momentBlockRows, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

theorem negativeEmpty : compactScore 0 < 0 := by
  rw [compactScore_eq, ← certifiedEmptyScore_eq]
  have q : certifiedEmptyScore ((groups.flatMap RootedRowGroup.plainRows).map
        fun (w, row) => (w, row.graphRow)) =
      (emptyPart group0 + emptyPart group1 + emptyPart group2 + emptyPart group3 + emptyPart group4 + emptyPart group5 + emptyPart group6 + emptyPart group7 + emptyPart group8 + emptyPart group9 + emptyPart group10 + emptyPart group11 + emptyPart group12 + emptyPart group13 + emptyPart group14 + emptyPart group15 + emptyPart group16 + emptyPart group17 + emptyPart group18 + emptyPart group19 + emptyPart group20 + emptyPart group21 + emptyPart group22 + emptyPart group23 + emptyPart group24 + emptyPart group25 + emptyPart group26) := by
    simp only [groups, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      certifiedEmptyScore, emptyPart, List.sum_append, mul_add, add_zero]
    ring
  rw [q, emptyPart0, emptyPart1, emptyPart2, emptyPart3, emptyPart4, emptyPart5, emptyPart6, emptyPart7, emptyPart8, emptyPart9, emptyPart10, emptyPart11, emptyPart12, emptyPart13, emptyPart14, emptyPart15, emptyPart16, emptyPart17, emptyPart18, emptyPart19, emptyPart20, emptyPart21, emptyPart22, emptyPart23, emptyPart24, emptyPart25, emptyPart26]
  decide +kernel

end Erdos23Certificate85To86Optimized



