import GroupedGraphRows
import FlagHosts5

/-! Integer flag rows for the range 61 to 79. -/

namespace CheckFlagCertificate61To79
open Erdos23Enumeration

def group0 : RootedRowGroup 25 5 61 79 := ⟨2, 0x1, [
  (3904077893760000000000, ⟨RootedGraphRow.ofUpper (k := 2) (by decide) 0x1, by decide⟩),
  (1175205240000000000000, ⟨RootedGraphRow.ofCutCodes (k := 2) (by decide) 0x1 0x3 0x1 0x0, by decide⟩)
 ]⟩

def group1 : RootedRowGroup 25 5 61 79 := ⟨3, 0x1, [
  (1076487999840000000000, ⟨RootedGraphRow.ofUpper (k := 3) (by decide) 0x1, by decide⟩),
  (4322266613280000000000, ⟨RootedGraphRow.ofCutCodes (k := 3) (by decide) 0x1 0x7 0x1 0x0, by decide⟩),
  (670166244216, ⟨RootedGraphRow.ofMomentCodes (k := 3) (r := 1) (by decide) 0x1 [(0x1, -69558), (0x2, 69558), (0x5, -12714), (0x6, 12714)], by decide⟩)
 ]⟩

def group2 : RootedRowGroup 25 5 61 79 := ⟨2, 0x0, [
  (57399151392, ⟨RootedGraphRow.ofMomentCodes (k := 2) (r := 1) (by decide) 0x0 [(0x1, -70711), (0x2, 70711)], by decide⟩)
 ]⟩

def group3 : RootedRowGroup 25 5 61 79 := ⟨3, 0x3, [
  (2372808509280000000000, ⟨RootedGraphRow.ofCutCodes (k := 3) (by decide) 0x3 0x6 0x3 0x0, by decide⟩),
  (2012642668080000000000, ⟨RootedGraphRow.ofCutCodes (k := 3) (by decide) 0x3 0x2 0x12 0x0, by decide⟩),
  (422214735384, ⟨RootedGraphRow.ofMomentCodes (k := 3) (r := 1) (by decide) 0x3 [(0x0, -69746), (0x1, 34406), (0x2, 36490), (0x4, 36490), (0x6, 35897)], by decide⟩)
 ]⟩

def group4 : RootedRowGroup 25 5 61 79 := ⟨3, 0x0, [
  (2681864444160000000000, ⟨RootedGraphRow.ofCutCodes (k := 3) (by decide) 0x0 0x7 0x1 0x0, by decide⟩),
  (165904053192, ⟨RootedGraphRow.ofMomentCodes (k := 3) (r := 1) (by decide) 0x0 [(0x0, -50442), (0x1, 32085), (0x2, 32085), (0x3, 21898), (0x4, 32085), (0x5, 21898), (0x6, 21898), (0x7, 54118)], by decide⟩),
  (16881249096, ⟨RootedGraphRow.ofMomentCodes (k := 3) (r := 1) (by decide) 0x0 [(0x0, -41161), (0x1, 48640), (0x2, 48640), (0x3, -17813), (0x4, 48640), (0x5, -17813), (0x6, -17813), (0x7, 16003)], by decide⟩),
  (134586080928, ⟨RootedGraphRow.ofMomentCodes (k := 3) (r := 1) (by decide) 0x0 [(0x1, 81428), (0x2, -38406), (0x3, 2850), (0x4, -43021), (0x5, 2544), (0x6, -5394)], by decide⟩)
 ]⟩

def group5 : RootedRowGroup 25 5 61 79 := ⟨1, 0x0, [
  (327307783, ⟨RootedGraphRow.ofMomentCodes (k := 1) (r := 2) (by decide) 0x0 [(0x0, 24306), (0x1, 21698), (0x2, -77424), (0x3, 48406), (0x6, 24511)], by decide⟩)
 ]⟩

def groups : List (RootedRowGroup 25 5 61 79) := [group0, group1, group2, group3, group4, group5]

end CheckFlagCertificate61To79
