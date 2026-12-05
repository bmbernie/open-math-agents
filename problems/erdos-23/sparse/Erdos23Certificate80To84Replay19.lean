import Erdos23Certificate80To84Data

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem value36_0 : score0 0x25b3 = (0 : ℤ) := by
  decide +kernel

private theorem value36_1 : score1 0x25b3 = (0 : ℤ) := by
  decide +kernel

private theorem value36_2 : score2 0x25b3 = (-19809765370644480000000000 : ℤ) := by
  decide +kernel

private theorem value36_3 : score3 0x25b3 = (-2124525386668952581216957824 : ℤ) := by
  decide +kernel

private theorem value36_4 : score4 0x25b3 = (728871784343186779457589504 : ℤ) := by
  decide +kernel

private theorem value36_5 : score5 0x25b3 = (-69936575718356712817119360 : ℤ) := by
  decide +kernel

private theorem value36_6 : score6 0x25b3 = (1416753760916229120000000000 : ℤ) := by
  decide +kernel

private theorem value36_7 : score7 0x25b3 = (457852580662055040000000000 : ℤ) := by
  decide +kernel

private theorem value36_8 : score8 0x25b3 = (-95673828876041935774176768 : ℤ) := by
  decide +kernel

private theorem value36_9 : score9 0x25b3 = (0 : ℤ) := by
  decide +kernel

private theorem value36_10 : score10 0x25b3 = (-100696206549671159075303424 : ℤ) := by
  decide +kernel

private theorem value36_11 : score11 0x25b3 = (-223692299864902960305629184 : ℤ) := by
  decide +kernel

theorem host36 : computedScore 0x25b3 < 0 := by
  unfold computedScore
  rw [value36_0, value36_1, value36_2, value36_3, value36_4, value36_5, value36_6, value36_7, value36_8, value36_9, value36_10, value36_11]; decide

private theorem value37_0 : score0 0x65b3 = (0 : ℤ) := by
  decide +kernel

private theorem value37_1 : score1 0x65b3 = (0 : ℤ) := by
  decide +kernel

private theorem value37_2 : score2 0x65b3 = (-369090242503234560000000000 : ℤ) := by
  decide +kernel

private theorem value37_3 : score3 0x65b3 = (-4116586081449798866734868736 : ℤ) := by
  decide +kernel

private theorem value37_4 : score4 0x65b3 = (711116324178798664980209664 : ℤ) := by
  decide +kernel

private theorem value37_5 : score5 0x65b3 = (-107740130160711692718264960 : ℤ) := by
  decide +kernel

private theorem value37_6 : score6 0x65b3 = (3561625300449807360000000000 : ℤ) := by
  decide +kernel

private theorem value37_7 : score7 0x65b3 = (0 : ℤ) := by
  decide +kernel

private theorem value37_8 : score8 0x65b3 = (0 : ℤ) := by
  decide +kernel

private theorem value37_9 : score9 0x65b3 = (0 : ℤ) := by
  decide +kernel

private theorem value37_10 : score10 0x65b3 = (0 : ℤ) := by
  decide +kernel

private theorem value37_11 : score11 0x65b3 = (317980859155235795370918528 : ℤ) := by
  decide +kernel

theorem host37 : computedScore 0x65b3 < 0 := by
  unfold computedScore
  rw [value37_0, value37_1, value37_2, value37_3, value37_4, value37_5, value37_6, value37_7, value37_8, value37_9, value37_10, value37_11]; decide

end Erdos23Certificate80To84
