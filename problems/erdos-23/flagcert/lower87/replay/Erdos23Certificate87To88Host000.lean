import FlagReplayCorePair
import Erdos23Certificate87To88Pruned

namespace Erdos23Certificate87To88
open Erdos23Enumeration
set_option maxRecDepth 22000
set_option maxHeartbeats 0

private def emptyPart (g : EvaluatedRootGroup 25 8 87 88) : ℤ :=
  certifiedEmptyScore (g.group.plainRows.map fun (w, row) => (w, row.graphRow))

private theorem empty0 : emptyPart group0 = (0) := by
  simp only [emptyPart, group0, EvaluatedRootGroup.plain,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty1 : emptyPart group1 = (0) := by
  simp only [emptyPart, group1, EvaluatedRootGroup.plain,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty2 : emptyPart group2 = (0) := by
  simp only [emptyPart, group2, EvaluatedRootGroup.plain,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty3 : emptyPart group3 = (0) := by
  simp only [emptyPart, group3, EvaluatedRootGroup.plain,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty4 : emptyPart group4 = (0) := by
  simp only [emptyPart, group4, EvaluatedRootGroup.plain,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty5 : emptyPart group5 = (0) := by
  simp only [emptyPart, group5, EvaluatedRootGroup.plain,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty6 : emptyPart group6 = (0) := by
  simp only [emptyPart, group6, EvaluatedRootGroup.plain,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty7 : emptyPart group7 = (-92313677895931612108800) := by
  simp only [emptyPart, group7, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty8 : emptyPart group8 = (0) := by
  simp only [emptyPart, group8, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty9 : emptyPart group9 = (0) := by
  simp only [emptyPart, group9, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty10 : emptyPart group10 = (0) := by
  simp only [emptyPart, group10, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty11 : emptyPart group11 = (0) := by
  simp only [emptyPart, group11, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty12 : emptyPart group12 = (0) := by
  simp only [emptyPart, group12, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty13 : emptyPart group13 = (0) := by
  simp only [emptyPart, group13, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty14 : emptyPart group14 = (0) := by
  simp only [emptyPart, group14, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty15 : emptyPart group15 = (0) := by
  simp only [emptyPart, group15, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty16 : emptyPart group16 = (0) := by
  simp only [emptyPart, group16, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty17 : emptyPart group17 = (0) := by
  simp only [emptyPart, group17, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty18 : emptyPart group18 = (0) := by
  simp only [emptyPart, group18, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty19 : emptyPart group19 = (0) := by
  simp only [emptyPart, group19, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty20 : emptyPart group20 = (0) := by
  simp only [emptyPart, group20, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty21 : emptyPart group21 = (0) := by
  simp only [emptyPart, group21, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty22 : emptyPart group22 = (0) := by
  simp only [emptyPart, group22, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty23 : emptyPart group23 = (0) := by
  simp only [emptyPart, group23, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty24 : emptyPart group24 = (0) := by
  simp only [emptyPart, group24, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty25 : emptyPart group25 = (0) := by
  simp only [emptyPart, group25, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty26 : emptyPart group26 = (0) := by
  simp only [emptyPart, group26, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty27 : emptyPart group27 = (0) := by
  simp only [emptyPart, group27, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty28 : emptyPart group28 = (0) := by
  simp only [emptyPart, group28, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty29 : emptyPart group29 = (0) := by
  simp only [emptyPart, group29, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty30 : emptyPart group30 = (0) := by
  simp only [emptyPart, group30, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty31 : emptyPart group31 = (0) := by
  simp only [emptyPart, group31, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty32 : emptyPart group32 = (0) := by
  simp only [emptyPart, group32, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty33 : emptyPart group33 = (0) := by
  simp only [emptyPart, group33, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty34 : emptyPart group34 = (0) := by
  simp only [emptyPart, group34, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty35 : emptyPart group35 = (0) := by
  simp only [emptyPart, group35, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty36 : emptyPart group36 = (0) := by
  simp only [emptyPart, group36, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty37 : emptyPart group37 = (0) := by
  simp only [emptyPart, group37, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty38 : emptyPart group38 = (0) := by
  simp only [emptyPart, group38, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty39 : emptyPart group39 = (0) := by
  simp only [emptyPart, group39, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty40 : emptyPart group40 = (0) := by
  simp only [emptyPart, group40, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty41 : emptyPart group41 = (0) := by
  simp only [emptyPart, group41, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty42 : emptyPart group42 = (0) := by
  simp only [emptyPart, group42, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty43 : emptyPart group43 = (0) := by
  simp only [emptyPart, group43, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

private theorem empty44 : emptyPart group44 = (0) := by
  simp only [emptyPart, group44, EvaluatedRootGroup.prunedPair, EvaluatedRootGroup.pairProfile,
    RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PairScoredRow.ofCut, PairScoredRow.ofUpper,
    PairScoredRow.ofMoment, RootedGraphRow.ofCutCodesCompact,
    RootedGraphRow.ofMomentOneCompact, RootedGraphRow.ofUpperCompact,
    RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  all_goals decide +kernel

theorem checked0 : computedScore 0 < 0 := by
  rw [computedScore_eq, ← certifiedEmptyScore_eq]
  have values : certifiedEmptyScore ((groups.flatMap RootedRowGroup.plainRows).map
      fun (weight, row) => (weight, row.graphRow)) =
        emptyPart group0 + emptyPart group1 + emptyPart group2 + emptyPart group3 + emptyPart group4 + emptyPart group5 + emptyPart group6 + emptyPart group7 + emptyPart group8 + emptyPart group9 + emptyPart group10 + emptyPart group11 + emptyPart group12 + emptyPart group13 + emptyPart group14 + emptyPart group15 + emptyPart group16 + emptyPart group17 + emptyPart group18 + emptyPart group19 + emptyPart group20 + emptyPart group21 + emptyPart group22 + emptyPart group23 + emptyPart group24 + emptyPart group25 + emptyPart group26 + emptyPart group27 + emptyPart group28 + emptyPart group29 + emptyPart group30 + emptyPart group31 + emptyPart group32 + emptyPart group33 + emptyPart group34 + emptyPart group35 + emptyPart group36 + emptyPart group37 + emptyPart group38 + emptyPart group39 + emptyPart group40 + emptyPart group41 + emptyPart group42 + emptyPart group43 + emptyPart group44 := by
    simp only [groups, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      certifiedEmptyScore, emptyPart, List.sum_append, mul_add, add_zero]
    ring
  rw [values, empty0, empty1, empty2, empty3, empty4, empty5, empty6, empty7, empty8, empty9, empty10, empty11, empty12, empty13, empty14, empty15, empty16, empty17, empty18, empty19, empty20, empty21, empty22, empty23, empty24, empty25, empty26, empty27, empty28, empty29, empty30, empty31, empty32, empty33, empty34, empty35, empty36, empty37, empty38, empty39, empty40, empty41, empty42, empty43, empty44]
  decide +kernel

end Erdos23Certificate87To88

