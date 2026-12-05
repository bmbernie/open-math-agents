import Erdos23Certificate112To116Replay0
import Erdos23Certificate112To116Replay1
import Erdos23Certificate112To116Replay2
import Erdos23Certificate112To116Replay3
import Erdos23Certificate112To116Replay4
import Erdos23Certificate112To116Replay5
import Erdos23Certificate112To116Replay6
import Erdos23Certificate112To116Replay7
import Erdos23Certificate112To116Replay8
import Erdos23Certificate112To116Replay9
import Erdos23Certificate112To116Replay10
import Erdos23Certificate112To116Replay11
import Erdos23Certificate112To116Replay12
import Erdos23Certificate112To116Replay13
import Erdos23Certificate112To116Replay14
import Erdos23Certificate112To116Replay15
import Erdos23Certificate112To116Replay16
import Erdos23Certificate112To116Replay17
import Erdos23Certificate112To116Replay18

namespace Erdos23Certificate112To116
open Erdos23Enumeration FlagHosts6

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem checked (i : Fin masks6.size) : computedScore masks6[i.val] < 0 := by
  have hi : i.val < 38 := i.isLt
  by_cases h0 : i.val = 0
  · have hw : masks6[i.val]?.getD 0 = 0x0 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h0).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked0
  by_cases h1 : i.val = 1
  · have hw : masks6[i.val]?.getD 0 = 0x1 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h1).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked1
  by_cases h2 : i.val = 2
  · have hw : masks6[i.val]?.getD 0 = 0x21 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h2).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked2
  by_cases h3 : i.val = 3
  · have hw : masks6[i.val]?.getD 0 = 0x4021 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h3).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked3
  by_cases h4 : i.val = 4
  · have hw : masks6[i.val]?.getD 0 = 0x61 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h4).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked4
  by_cases h5 : i.val = 5
  · have hw : masks6[i.val]?.getD 0 = 0x461 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h5).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked5
  by_cases h6 : i.val = 6
  · have hw : masks6[i.val]?.getD 0 = 0x861 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h6).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked6
  by_cases h7 : i.val = 7
  · have hw : masks6[i.val]?.getD 0 = 0x1061 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h7).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked7
  by_cases h8 : i.val = 8
  · have hw : masks6[i.val]?.getD 0 = 0x3 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h8).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked8
  by_cases h9 : i.val = 9
  · have hw : masks6[i.val]?.getD 0 = 0xb := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h9).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked9
  by_cases h10 : i.val = 10
  · have hw : masks6[i.val]?.getD 0 = 0x4b := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h10).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked10
  by_cases h11 : i.val = 11
  · have hw : masks6[i.val]?.getD 0 = 0x44b := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h11).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked11
  by_cases h12 : i.val = 12
  · have hw : masks6[i.val]?.getD 0 = 0x84b := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h12).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked12
  by_cases h13 : i.val = 13
  · have hw : masks6[i.val]?.getD 0 = 0x8b := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h13).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked13
  by_cases h14 : i.val = 14
  · have hw : masks6[i.val]?.getD 0 = 0x88b := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h14).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked14
  by_cases h15 : i.val = 15
  · have hw : masks6[i.val]?.getD 0 = 0x108b := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h15).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked15
  by_cases h16 : i.val = 16
  · have hw : masks6[i.val]?.getD 0 = 0x408b := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h16).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked16
  by_cases h17 : i.val = 17
  · have hw : masks6[i.val]?.getD 0 = 0x13 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h17).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked17
  by_cases h18 : i.val = 18
  · have hw : masks6[i.val]?.getD 0 = 0x113 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h18).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked18
  by_cases h19 : i.val = 19
  · have hw : masks6[i.val]?.getD 0 = 0x2113 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h19).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked19
  by_cases h20 : i.val = 20
  · have hw : masks6[i.val]?.getD 0 = 0x6113 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h20).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked20
  by_cases h21 : i.val = 21
  · have hw : masks6[i.val]?.getD 0 = 0x313 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h21).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked21
  by_cases h22 : i.val = 22
  · have hw : masks6[i.val]?.getD 0 = 0x713 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h22).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked22
  by_cases h23 : i.val = 23
  · have hw : masks6[i.val]?.getD 0 = 0x1b13 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h23).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked23
  by_cases h24 : i.val = 24
  · have hw : masks6[i.val]?.getD 0 = 0x33 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h24).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked24
  by_cases h25 : i.val = 25
  · have hw : masks6[i.val]?.getD 0 = 0x4033 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h25).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked25
  by_cases h26 : i.val = 26
  · have hw : masks6[i.val]?.getD 0 = 0x73 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h26).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked26
  by_cases h27 : i.val = 27
  · have hw : masks6[i.val]?.getD 0 = 0x473 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h27).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked27
  by_cases h28 : i.val = 28
  · have hw : masks6[i.val]?.getD 0 = 0x873 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h28).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked28
  by_cases h29 : i.val = 29
  · have hw : masks6[i.val]?.getD 0 = 0x2073 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h29).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked29
  by_cases h30 : i.val = 30
  · have hw : masks6[i.val]?.getD 0 = 0x4073 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h30).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked30
  by_cases h31 : i.val = 31
  · have hw : masks6[i.val]?.getD 0 = 0x4873 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h31).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked31
  by_cases h32 : i.val = 32
  · have hw : masks6[i.val]?.getD 0 = 0x1b3 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h32).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked32
  by_cases h33 : i.val = 33
  · have hw : masks6[i.val]?.getD 0 = 0x5b3 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h33).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked33
  by_cases h34 : i.val = 34
  · have hw : masks6[i.val]?.getD 0 = 0x9b3 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h34).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked34
  by_cases h35 : i.val = 35
  · have hw : masks6[i.val]?.getD 0 = 0x19b3 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h35).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked35
  by_cases h36 : i.val = 36
  · have hw : masks6[i.val]?.getD 0 = 0x25b3 := by
      exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) h36).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked36
  have hlast : i.val = 37 := by omega
  have hw : masks6[i.val]?.getD 0 = 0x65b3 := by
    exact (congrArg (fun j : ℕ => masks6[j]?.getD 0) hlast).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
  rw [hw]
  exact checked37

private theorem negative (word : ℕ) (hw : word ∈ masks6.toList) : computedScore word < 0 := by
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hw)
  exact checked ⟨i, hi⟩

/-- The finite sample certificate excludes this edge range. -/
theorem eliminates {A : AdjMatrix 25} (bad : CutObstruction 25 112 116 A) : False := by
  apply certificate_eliminates_obstruction (by decide : 6 ≤ 25) covered6
    ((groups.flatMap RootedRowGroup.plainRows).map fun (w, row) => (w, row.graphRow)) _ bad
  intro word hw
  rw [← computedScore_eq]
  exact negative word hw

end Erdos23Certificate112To116

#print axioms Erdos23Certificate112To116.eliminates


