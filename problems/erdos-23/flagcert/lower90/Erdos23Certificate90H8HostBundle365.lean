import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost365Pairs
import Erdos23Certificate90H8CoreHost365Grams
import Erdos23Certificate90H8WideWindow360
import Erdos23Certificate90H8CoreHost366Pairs
import Erdos23Certificate90H8CoreHost366Grams
import Erdos23Certificate90H8CoreHost367Pairs
import Erdos23Certificate90H8CoreHost367Grams
import Erdos23Certificate90H8CoreHost368Pairs
import Erdos23Certificate90H8CoreHost368Grams
import Erdos23Certificate90H8CoreHost369Pairs
import Erdos23Certificate90H8CoreHost369Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked365 : score (matrix 8 0xc0825b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host365 = matrix 8 0xc0825b3 :=
    Erdos23Certificate90H8.padded_eq 0xc0825b3 Erdos23Certificate90H8Core.padding365 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host365 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host365 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags365_2, Erdos23Certificate90H8Core.tagOK365_2, Erdos23Certificate90H8Core.tagLabel365_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host365 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags365_3, Erdos23Certificate90H8Core.tagOK365_3, Erdos23Certificate90H8Core.tagLabel365_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host365 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags365_4, Erdos23Certificate90H8Core.tagOK365_4, Erdos23Certificate90H8Core.tagLabel365_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host365 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags365_5, Erdos23Certificate90H8Core.tagOK365_5, Erdos23Certificate90H8Core.tagLabel365_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host365 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags365_6, Erdos23Certificate90H8Core.tagOK365_6, Erdos23Certificate90H8Core.tagLabel365_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host365 = -3740583867265170900817920000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host365 tags4 tags5).trans Erdos23Certificate90H8Core.number365_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host365 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host365 Erdos23Certificate90H8Core.tags365_5 Erdos23Certificate90H8Core.tagOK365_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host365 tags5).trans (hs.trans Erdos23Certificate90H8Core.number365_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host365 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host365 tags6).trans Erdos23Certificate90H8Core.number365_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host365 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host365 tags6).trans Erdos23Certificate90H8Core.number365_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host365 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host365 tags6).trans Erdos23Certificate90H8Core.number365_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host365 = 43511130452901188069200081843200000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host365 tags6).trans Erdos23Certificate90H8Core.number365_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host365 = 263790921875032028951508914288640000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host365 tags6).trans Erdos23Certificate90H8Core.number365_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host365 = 8340272866212196889548800000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host365 tags6).trans Erdos23Certificate90H8Core.number365_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host365 = 2252521138938939987148800000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host365 tags6).trans Erdos23Certificate90H8Core.number365_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host365 = -1838636298804902074849466637923082240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host365 Erdos23Certificate90H8Core.tags365_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host365 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number365_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host365 = 694279190410671677024534623693332480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host365 Erdos23Certificate90H8Core.tags365_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host365 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number365_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host365 = 52902577416054687446969679377203200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host365 Erdos23Certificate90H8Core.tags365_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host365 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number365_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host365 = -1373033800873235194210452497471078400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host365 Erdos23Certificate90H8Core.tags365_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host365 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number365_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host365 = -410739315781325118369595041201684480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host365 Erdos23Certificate90H8Core.tags365_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host365 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number365_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host365 = 66438674731838136186572064531148800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host365 Erdos23Certificate90H8Core.tags365_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host365 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number365_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host365 = 43584065496491832875899673177702400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host365 Erdos23Certificate90H8Core.tags365_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host365 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number365_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host365 = -2107819803806975396150627742450892800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host365 Erdos23Certificate90H8Core.tags365_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host365 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number365_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host365 = 62188032270301898080979054158448640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host365 Erdos23Certificate90H8Core.tags365_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host365 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number365_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host365 = -76523781544116182222679782732390400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host365 Erdos23Certificate90H8Core.tags365_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host365 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number365_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host365 = 438989675000079023397427392125337600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host365 Erdos23Certificate90H8Core.tags365_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host365 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number365_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host365 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host365 = -2711403586480043834044456201346073600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost365
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host365 = -262181751261351934506419930188800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host365).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked366 : score (matrix 8 0x8a5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host366 = matrix 8 0x8a5b3 :=
    Erdos23Certificate90H8.padded_eq 0x8a5b3 Erdos23Certificate90H8Core.padding366 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host366 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host366 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags366_2, Erdos23Certificate90H8Core.tagOK366_2, Erdos23Certificate90H8Core.tagLabel366_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host366 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags366_3, Erdos23Certificate90H8Core.tagOK366_3, Erdos23Certificate90H8Core.tagLabel366_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host366 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags366_4, Erdos23Certificate90H8Core.tagOK366_4, Erdos23Certificate90H8Core.tagLabel366_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host366 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags366_5, Erdos23Certificate90H8Core.tagOK366_5, Erdos23Certificate90H8Core.tagLabel366_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host366 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags366_6, Erdos23Certificate90H8Core.tagOK366_6, Erdos23Certificate90H8Core.tagLabel366_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host366 = 396299705068614074112000000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host366 tags4 tags5).trans Erdos23Certificate90H8Core.number366_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host366 = 30216131140457687040000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host366 Erdos23Certificate90H8Core.tags366_5 Erdos23Certificate90H8Core.tagOK366_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host366 tags5).trans (hs.trans Erdos23Certificate90H8Core.number366_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host366 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host366 tags6).trans Erdos23Certificate90H8Core.number366_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host366 = -2452044536004001720320000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host366 tags6).trans Erdos23Certificate90H8Core.number366_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host366 = 1481383398740691738378240000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host366 tags6).trans Erdos23Certificate90H8Core.number366_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host366 = -158832390976722019692545827608576000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host366 tags6).trans Erdos23Certificate90H8Core.number366_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host366 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host366 tags6).trans Erdos23Certificate90H8Core.number366_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host366 = -762336025613356355213133312000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host366 tags6).trans Erdos23Certificate90H8Core.number366_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host366 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host366 tags6).trans Erdos23Certificate90H8Core.number366_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host366 = -477979780011339519845866877691893760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host366 Erdos23Certificate90H8Core.tags366_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host366 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number366_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host366 = -15954262075428169718388041189498880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host366 Erdos23Certificate90H8Core.tags366_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host366 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number366_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host366 = 31620544978463944862829974913024000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host366 Erdos23Certificate90H8Core.tags366_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host366 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number366_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host366 = -21407071535397881715794402933268480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host366 Erdos23Certificate90H8Core.tags366_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host366 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number366_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host366 = -130461242162554817084761167330017280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host366 Erdos23Certificate90H8Core.tags366_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host366 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number366_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host366 = 40404561805383021693584273106432000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host366 Erdos23Certificate90H8Core.tags366_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host366 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number366_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host366 = 1692256321380025976378504139810201600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host366 Erdos23Certificate90H8Core.tags366_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host366 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number366_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host366 = 257265716054827564927668907824906240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host366 Erdos23Certificate90H8Core.tags366_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host366 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number366_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host366 = -48801115001055024141852662930826240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host366 Erdos23Certificate90H8Core.tags366_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host366 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number366_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host366 = -134802903265014386218495059172915200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host366 Erdos23Certificate90H8Core.tags366_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host366 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number366_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host366 = 272153773269099589287001195914854400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host366 Erdos23Certificate90H8Core.tags366_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host366 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number366_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host366 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host366 = -2448836183114053631000424983516486400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost366
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host366 = -262865853362209671753842804064000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host366).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked367 : score (matrix 8 0x28a5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host367 = matrix 8 0x28a5b3 :=
    Erdos23Certificate90H8.padded_eq 0x28a5b3 Erdos23Certificate90H8Core.padding367 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host367 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host367 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags367_2, Erdos23Certificate90H8Core.tagOK367_2, Erdos23Certificate90H8Core.tagLabel367_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host367 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags367_3, Erdos23Certificate90H8Core.tagOK367_3, Erdos23Certificate90H8Core.tagLabel367_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host367 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags367_4, Erdos23Certificate90H8Core.tagOK367_4, Erdos23Certificate90H8Core.tagLabel367_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host367 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags367_5, Erdos23Certificate90H8Core.tagOK367_5, Erdos23Certificate90H8Core.tagLabel367_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host367 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags367_6, Erdos23Certificate90H8Core.tagOK367_6, Erdos23Certificate90H8Core.tagLabel367_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host367 = -593288487667209630320640000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host367 tags4 tags5).trans Erdos23Certificate90H8Core.number367_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host367 = 21582950814612633600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host367 Erdos23Certificate90H8Core.tags367_5 Erdos23Certificate90H8Core.tagOK367_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host367 tags5).trans (hs.trans Erdos23Certificate90H8Core.number367_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host367 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host367 tags6).trans Erdos23Certificate90H8Core.number367_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host367 = 216288079093894846832640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host367 tags6).trans Erdos23Certificate90H8Core.number367_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host367 = -459959996994013828730880000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host367 tags6).trans Erdos23Certificate90H8Core.number367_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host367 = 1375973789304422736046080000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host367 tags6).trans Erdos23Certificate90H8Core.number367_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host367 = -171067142457527046635520000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host367 tags6).trans Erdos23Certificate90H8Core.number367_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host367 = -460416417533280187803482043635712000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host367 tags6).trans Erdos23Certificate90H8Core.number367_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host367 = -194243739918251950080000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host367 tags6).trans Erdos23Certificate90H8Core.number367_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host367 = -161194713002390672866754859847219200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host367 Erdos23Certificate90H8Core.tags367_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host367 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number367_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host367 = 61224549454699700790827709779742720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host367 Erdos23Certificate90H8Core.tags367_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host367 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number367_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host367 = -25589979539007242624888982847488000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host367 Erdos23Certificate90H8Core.tags367_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host367 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number367_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host367 = 167524925149513510512019981157007360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host367 Erdos23Certificate90H8Core.tags367_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host367 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number367_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host367 = 36691801352040301708361560493813760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host367 Erdos23Certificate90H8Core.tags367_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host367 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number367_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host367 = 573143798676192191585657041542451200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host367 Erdos23Certificate90H8Core.tags367_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host367 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number367_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host367 = 357159396781346496142212276665241600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host367 Erdos23Certificate90H8Core.tags367_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host367 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number367_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host367 = -831263496547747650348744304645939200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host367 Erdos23Certificate90H8Core.tags367_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host367 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number367_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host367 = 47965656608961619864444729716480000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host367 Erdos23Certificate90H8Core.tags367_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host367 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number367_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host367 = -185540087254370357001779619414681600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host367 Erdos23Certificate90H8Core.tags367_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host367 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number367_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host367 = 280876417561560426859371204624384000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host367 Erdos23Certificate90H8Core.tags367_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host367 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number367_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host367 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host367 = -250179347434752025454280560666745600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost367
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host367 = -262547372972429795435867078664960 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host367).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked368 : score (matrix 8 0x48a5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host368 = matrix 8 0x48a5b3 :=
    Erdos23Certificate90H8.padded_eq 0x48a5b3 Erdos23Certificate90H8Core.padding368 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host368 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host368 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags368_2, Erdos23Certificate90H8Core.tagOK368_2, Erdos23Certificate90H8Core.tagLabel368_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host368 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags368_3, Erdos23Certificate90H8Core.tagOK368_3, Erdos23Certificate90H8Core.tagLabel368_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host368 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags368_4, Erdos23Certificate90H8Core.tagOK368_4, Erdos23Certificate90H8Core.tagLabel368_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host368 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags368_5, Erdos23Certificate90H8Core.tagOK368_5, Erdos23Certificate90H8Core.tagLabel368_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host368 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags368_6, Erdos23Certificate90H8Core.tagOK368_6, Erdos23Certificate90H8Core.tagLabel368_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host368 = -114764674368964205988864000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host368 tags4 tags5).trans Erdos23Certificate90H8Core.number368_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host368 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host368 Erdos23Certificate90H8Core.tags368_5 Erdos23Certificate90H8Core.tagOK368_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host368 tags5).trans (hs.trans Erdos23Certificate90H8Core.number368_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host368 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host368 tags6).trans Erdos23Certificate90H8Core.number368_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host368 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host368 tags6).trans Erdos23Certificate90H8Core.number368_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host368 = 408150717881211472527360000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host368 tags6).trans Erdos23Certificate90H8Core.number368_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host368 = -900274444602915120076800000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host368 tags6).trans Erdos23Certificate90H8Core.number368_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host368 = 1233564271058579435458560000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host368 tags6).trans Erdos23Certificate90H8Core.number368_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host368 = 3100459511286378259761701428614144000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host368 tags6).trans Erdos23Certificate90H8Core.number368_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host368 = 13661327929915960842240000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host368 tags6).trans Erdos23Certificate90H8Core.number368_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host368 = -575878356408802681783303398835107840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host368 Erdos23Certificate90H8Core.tags368_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host368 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number368_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host368 = -68455081719845855194354228941096960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host368 Erdos23Certificate90H8Core.tags368_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host368 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number368_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host368 = -30253606370971383963895833437798400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host368 Erdos23Certificate90H8Core.tags368_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host368 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number368_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host368 = -451721654727981521154314890482155520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host368 Erdos23Certificate90H8Core.tags368_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host368 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number368_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host368 = -665126521577528793984415103345111040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host368 Erdos23Certificate90H8Core.tags368_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host368 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number368_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host368 = -9585166187748998537011176316876800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host368 Erdos23Certificate90H8Core.tags368_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host368 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number368_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host368 = -1012234163514048941874326290416844800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host368 Erdos23Certificate90H8Core.tags368_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host368 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number368_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host368 = 330653303741399462876510408547717120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host368 Erdos23Certificate90H8Core.tags368_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host368 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number368_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host368 = -48365538595750994306948287083095040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host368 Erdos23Certificate90H8Core.tags368_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host368 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number368_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host368 = -20746262999339389969261056025804800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host368 Erdos23Certificate90H8Core.tags368_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host368 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number368_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host368 = -101914158172254338672894171057356800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host368 Erdos23Certificate90H8Core.tags368_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host368 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number368_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host368 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host368 = -1087432270950794487312655642012185600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost368
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host368 = -262768299462121352672240791572480 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host368).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked369 : score (matrix 8 0x108a5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host369 = matrix 8 0x108a5b3 :=
    Erdos23Certificate90H8.padded_eq 0x108a5b3 Erdos23Certificate90H8Core.padding369 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host369 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host369 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags369_2, Erdos23Certificate90H8Core.tagOK369_2, Erdos23Certificate90H8Core.tagLabel369_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host369 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags369_3, Erdos23Certificate90H8Core.tagOK369_3, Erdos23Certificate90H8Core.tagLabel369_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host369 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags369_4, Erdos23Certificate90H8Core.tagOK369_4, Erdos23Certificate90H8Core.tagLabel369_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host369 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags369_5, Erdos23Certificate90H8Core.tagOK369_5, Erdos23Certificate90H8Core.tagLabel369_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host369 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags369_6, Erdos23Certificate90H8Core.tagOK369_6, Erdos23Certificate90H8Core.tagLabel369_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host369 = -1842942796999420094060544000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host369 tags4 tags5).trans Erdos23Certificate90H8Core.number369_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host369 = 21582950814612633600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host369 Erdos23Certificate90H8Core.tags369_5 Erdos23Certificate90H8Core.tagOK369_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host369 tags5).trans (hs.trans Erdos23Certificate90H8Core.number369_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host369 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host369 tags6).trans Erdos23Certificate90H8Core.number369_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host369 = -107520614549177670973440000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host369 tags6).trans Erdos23Certificate90H8Core.number369_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host369 = 670222979601110596362240000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host369 tags6).trans Erdos23Certificate90H8Core.number369_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host369 = 1993265163695193018866204615331840000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host369 tags6).trans Erdos23Certificate90H8Core.number369_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host369 = 99602751659001765672960000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host369 tags6).trans Erdos23Certificate90H8Core.number369_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host369 = -647821928156830262362869152735232000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host369 tags6).trans Erdos23Certificate90H8Core.number369_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host369 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host369 tags6).trans Erdos23Certificate90H8Core.number369_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host369 = 443469833846218401703005727162920960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host369 Erdos23Certificate90H8Core.tags369_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host369 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number369_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host369 = 326941118261930272284631588628551680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host369 Erdos23Certificate90H8Core.tags369_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host369 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number369_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host369 = 32113370369724990041845427178700800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host369 Erdos23Certificate90H8Core.tags369_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host369 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number369_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host369 = -145185658861148599560036182099619840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host369 Erdos23Certificate90H8Core.tags369_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host369 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number369_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host369 = 49013812980636658534811824105574400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host369 Erdos23Certificate90H8Core.tags369_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host369 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number369_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host369 = -165781390481707829409569264713113600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host369 Erdos23Certificate90H8Core.tags369_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host369 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number369_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host369 = -32073848892867204528177527579013120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host369 Erdos23Certificate90H8Core.tags369_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host369 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number369_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host369 = 1046186384779903150599490267212533760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host369 Erdos23Certificate90H8Core.tags369_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host369 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number369_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host369 = 80931238583427263544388411519441920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host369 Erdos23Certificate90H8Core.tags369_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host369 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number369_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host369 = -324817904297454344106159471586560000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host369 Erdos23Certificate90H8Core.tags369_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host369 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number369_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host369 = -85319865969008908238145980301312000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host369 Erdos23Certificate90H8Core.tags369_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host369 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number369_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host369 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host369 = -1412128401945890620707447373702368000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost369
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host369 = -262805561746782736811091577655040 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host369).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
