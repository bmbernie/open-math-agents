import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost175Pairs
import Erdos23Certificate90H8CoreHost175Grams
import Erdos23Certificate90H8WideWindow165
import Erdos23Certificate90H8CoreHost176Pairs
import Erdos23Certificate90H8CoreHost176Grams
import Erdos23Certificate90H8CoreHost177Pairs
import Erdos23Certificate90H8CoreHost177Grams
import Erdos23Certificate90H8CoreHost178Pairs
import Erdos23Certificate90H8CoreHost178Grams
import Erdos23Certificate90H8CoreHost179Pairs
import Erdos23Certificate90H8CoreHost179Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked175 : score (matrix 8 0x2049b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host175 = matrix 8 0x2049b13 :=
    Erdos23Certificate90H8.padded_eq 0x2049b13 Erdos23Certificate90H8Core.padding175 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host175 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host175 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags175_2, Erdos23Certificate90H8Core.tagOK175_2, Erdos23Certificate90H8Core.tagLabel175_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host175 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags175_3, Erdos23Certificate90H8Core.tagOK175_3, Erdos23Certificate90H8Core.tagLabel175_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host175 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags175_4, Erdos23Certificate90H8Core.tagOK175_4, Erdos23Certificate90H8Core.tagLabel175_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host175 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags175_5, Erdos23Certificate90H8Core.tagOK175_5, Erdos23Certificate90H8Core.tagLabel175_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host175 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags175_6, Erdos23Certificate90H8Core.tagOK175_6, Erdos23Certificate90H8Core.tagLabel175_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host175 = -1190162895288108331290624000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host175 tags4 tags5).trans Erdos23Certificate90H8Core.number175_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host175 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host175 Erdos23Certificate90H8Core.tags175_5 Erdos23Certificate90H8Core.tagOK175_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host175 tags5).trans (hs.trans Erdos23Certificate90H8Core.number175_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host175 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host175 tags6).trans Erdos23Certificate90H8Core.number175_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host175 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host175 tags6).trans Erdos23Certificate90H8Core.number175_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host175 = 389579926663490715694080000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host175 tags6).trans Erdos23Certificate90H8Core.number175_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host175 = -1022482748193959028049920000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host175 tags6).trans Erdos23Certificate90H8Core.number175_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host175 = -1155829454226506853319680000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host175 tags6).trans Erdos23Certificate90H8Core.number175_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host175 = 632114839406750515200000000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host175 tags6).trans Erdos23Certificate90H8Core.number175_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host175 = -2077533498745887916248917563392000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host175 tags6).trans Erdos23Certificate90H8Core.number175_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host175 = 226718759737151916097262122180638720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host175 Erdos23Certificate90H8Core.tags175_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host175 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number175_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host175 = -536844890680451491025392204205721600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host175 Erdos23Certificate90H8Core.tags175_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host175 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number175_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host175 = 71123959606467430458819238492569600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host175 Erdos23Certificate90H8Core.tags175_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host175 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number175_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host175 = 500351146309182465625690456954675200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host175 Erdos23Certificate90H8Core.tags175_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host175 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number175_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host175 = 291150062528764119822450051203112960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host175 Erdos23Certificate90H8Core.tags175_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host175 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number175_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host175 = 24466955049436072821879539343974400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host175 Erdos23Certificate90H8Core.tags175_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host175 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number175_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host175 = 413033102550750581086618241239080960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host175 Erdos23Certificate90H8Core.tags175_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host175 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number175_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host175 = -404224510045135503512957329045463040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host175 Erdos23Certificate90H8Core.tags175_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host175 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number175_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host175 = 35540551214063731581827867398609920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host175 Erdos23Certificate90H8Core.tags175_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host175 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number175_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host175 = 82857224071478986660418806585497600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host175 Erdos23Certificate90H8Core.tags175_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host175 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number175_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host175 = 156376813206103316611220306858803200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host175 Erdos23Certificate90H8Core.tags175_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host175 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number175_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host175 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host175 = 1488045880245313427608933481467641600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost175
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host175 = -262811343953815845622339089972480 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host175).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked176 : score (matrix 8 0x2249b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host176 = matrix 8 0x2249b13 :=
    Erdos23Certificate90H8.padded_eq 0x2249b13 Erdos23Certificate90H8Core.padding176 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host176 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host176 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags176_2, Erdos23Certificate90H8Core.tagOK176_2, Erdos23Certificate90H8Core.tagLabel176_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host176 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags176_3, Erdos23Certificate90H8Core.tagOK176_3, Erdos23Certificate90H8Core.tagLabel176_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host176 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags176_4, Erdos23Certificate90H8Core.tagOK176_4, Erdos23Certificate90H8Core.tagLabel176_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host176 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags176_5, Erdos23Certificate90H8Core.tagOK176_5, Erdos23Certificate90H8Core.tagLabel176_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host176 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags176_6, Erdos23Certificate90H8Core.tagOK176_6, Erdos23Certificate90H8Core.tagLabel176_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host176 = -1503288581430084652836864000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host176 tags4 tags5).trans Erdos23Certificate90H8Core.number176_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host176 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host176 Erdos23Certificate90H8Core.tags176_5 Erdos23Certificate90H8Core.tagOK176_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host176 tags5).trans (hs.trans Erdos23Certificate90H8Core.number176_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host176 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host176 tags6).trans Erdos23Certificate90H8Core.number176_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host176 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host176 tags6).trans Erdos23Certificate90H8Core.number176_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host176 = 124123409733743045176320000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host176 tags6).trans Erdos23Certificate90H8Core.number176_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host176 = -270375650049435677429760000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host176 tags6).trans Erdos23Certificate90H8Core.number176_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host176 = 181091807349593963074560000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host176 tags6).trans Erdos23Certificate90H8Core.number176_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host176 = 1674310132300488938526060374796288000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host176 tags6).trans Erdos23Certificate90H8Core.number176_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host176 = -2007185312488603484160000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host176 tags6).trans Erdos23Certificate90H8Core.number176_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host176 = -1449010279891961271250069482048245760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host176 Erdos23Certificate90H8Core.tags176_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host176 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number176_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host176 = 23271792610018712012487152360386560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host176 Erdos23Certificate90H8Core.tags176_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host176 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number176_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host176 = 18675973967687720728963439999385600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host176 Erdos23Certificate90H8Core.tags176_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host176 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number176_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host176 = 99834896098269087665227763589365760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host176 Erdos23Certificate90H8Core.tags176_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host176 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number176_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host176 = -28729268205408625849287765108510720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host176 Erdos23Certificate90H8Core.tags176_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host176 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number176_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host176 = -13674555506028923938864322582630400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host176 Erdos23Certificate90H8Core.tags176_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host176 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number176_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host176 = 50599708603769857499833457409269760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host176 Erdos23Certificate90H8Core.tags176_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host176 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number176_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host176 = 241629755489983897856939029570007040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host176 Erdos23Certificate90H8Core.tags176_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host176 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number176_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host176 = 578755873507880210929433650375680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host176 Erdos23Certificate90H8Core.tags176_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host176 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number176_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host176 = 53852470889981246504762860982016000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host176 Erdos23Certificate90H8Core.tags176_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host176 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number176_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host176 = 188342371063410610678502220796723200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host176 Erdos23Certificate90H8Core.tags176_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host176 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number176_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host176 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host176 = 610511899693356158045826810749817600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost176
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host176 = -262546721596636808593025835751680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host176).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked177 : score (matrix 8 0x4049b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host177 = matrix 8 0x4049b13 :=
    Erdos23Certificate90H8.padded_eq 0x4049b13 Erdos23Certificate90H8Core.padding177 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host177 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host177 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags177_2, Erdos23Certificate90H8Core.tagOK177_2, Erdos23Certificate90H8Core.tagLabel177_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host177 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags177_3, Erdos23Certificate90H8Core.tagOK177_3, Erdos23Certificate90H8Core.tagLabel177_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host177 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags177_4, Erdos23Certificate90H8Core.tagOK177_4, Erdos23Certificate90H8Core.tagLabel177_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host177 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags177_5, Erdos23Certificate90H8Core.tagOK177_5, Erdos23Certificate90H8Core.tagLabel177_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host177 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags177_6, Erdos23Certificate90H8Core.tagOK177_6, Erdos23Certificate90H8Core.tagLabel177_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host177 = -1322335534094085559910400000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host177 tags4 tags5).trans Erdos23Certificate90H8Core.number177_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host177 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host177 Erdos23Certificate90H8Core.tags177_5 Erdos23Certificate90H8Core.tagOK177_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host177 tags5).trans (hs.trans Erdos23Certificate90H8Core.number177_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host177 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host177 tags6).trans Erdos23Certificate90H8Core.number177_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host177 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host177 tags6).trans Erdos23Certificate90H8Core.number177_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host177 = 84152324751027470784000000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host177 tags6).trans Erdos23Certificate90H8Core.number177_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host177 = 195201555243819300126720000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host177 tags6).trans Erdos23Certificate90H8Core.number177_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host177 = -550012864382872762798080000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host177 tags6).trans Erdos23Certificate90H8Core.number177_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host177 = 101635677545600186562911889936384000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host177 tags6).trans Erdos23Certificate90H8Core.number177_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host177 = -73541419182987359931709000464384000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host177 tags6).trans Erdos23Certificate90H8Core.number177_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host177 = 736947026628960033371673153787852800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host177 Erdos23Certificate90H8Core.tags177_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host177 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number177_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host177 = 611960329349845524228764585515852800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host177 Erdos23Certificate90H8Core.tags177_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host177 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number177_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host177 = 69313341574532712558798865317888000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host177 Erdos23Certificate90H8Core.tags177_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host177 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number177_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host177 = -109597594918319634720597047637626880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host177 Erdos23Certificate90H8Core.tags177_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host177 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number177_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host177 = -35624874258186131431633266960844800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host177 Erdos23Certificate90H8Core.tags177_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host177 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number177_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host177 = 209032450680319981288859826326016000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host177 Erdos23Certificate90H8Core.tags177_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host177 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number177_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host177 = 368592913733957595521641356624322560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host177 Erdos23Certificate90H8Core.tags177_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host177 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number177_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host177 = -267687102928131399991794856418672640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host177 Erdos23Certificate90H8Core.tags177_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host177 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number177_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host177 = 44884165869055067349015193067504640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host177 Erdos23Certificate90H8Core.tags177_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host177 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number177_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host177 = 58190526438035916925731396811622400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host177 Erdos23Certificate90H8Core.tags177_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host177 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number177_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host177 = 46288678966356883838129984898662400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host177 Erdos23Certificate90H8Core.tags177_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host177 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number177_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host177 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host177 = -167662377351549831354033397670841600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost177
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host177 = -262776334622007582001316866264320 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host177).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked178 : score (matrix 8 0x4249b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host178 = matrix 8 0x4249b13 :=
    Erdos23Certificate90H8.padded_eq 0x4249b13 Erdos23Certificate90H8Core.padding178 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host178 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host178 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags178_2, Erdos23Certificate90H8Core.tagOK178_2, Erdos23Certificate90H8Core.tagLabel178_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host178 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags178_3, Erdos23Certificate90H8Core.tagOK178_3, Erdos23Certificate90H8Core.tagLabel178_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host178 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags178_4, Erdos23Certificate90H8Core.tagOK178_4, Erdos23Certificate90H8Core.tagLabel178_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host178 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags178_5, Erdos23Certificate90H8Core.tagOK178_5, Erdos23Certificate90H8Core.tagLabel178_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host178 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags178_6, Erdos23Certificate90H8Core.tagOK178_6, Erdos23Certificate90H8Core.tagLabel178_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host178 = -2096795599315183941672960000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host178 tags4 tags5).trans Erdos23Certificate90H8Core.number178_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host178 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host178 Erdos23Certificate90H8Core.tags178_5 Erdos23Certificate90H8Core.tagOK178_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host178 tags5).trans (hs.trans Erdos23Certificate90H8Core.number178_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host178 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host178 tags6).trans Erdos23Certificate90H8Core.number178_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host178 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host178 tags6).trans Erdos23Certificate90H8Core.number178_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host178 = -87570682165780706027520000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host178 tags6).trans Erdos23Certificate90H8Core.number178_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host178 = 808500839716596571776000000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host178 tags6).trans Erdos23Certificate90H8Core.number178_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host178 = -192756958539772740664320000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host178 tags6).trans Erdos23Certificate90H8Core.number178_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host178 = -1176117668626061881901398859034624000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host178 tags6).trans Erdos23Certificate90H8Core.number178_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host178 = -12517375031953297228800000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host178 tags6).trans Erdos23Certificate90H8Core.number178_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host178 = 419381054118827649789907172273464320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host178 Erdos23Certificate90H8Core.tags178_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host178 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number178_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host178 = 429849449311821826647745132691328000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host178 Erdos23Certificate90H8Core.tags178_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host178 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number178_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host178 = 16927239820821751311363780585062400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host178 Erdos23Certificate90H8Core.tags178_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host178 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number178_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host178 = -81276061473137435410601302423265280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host178 Erdos23Certificate90H8Core.tags178_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host178 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number178_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host178 = 29787358717821145887837900142233600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host178 Erdos23Certificate90H8Core.tags178_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host178 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number178_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host178 = 74986269056836913046027749890867200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host178 Erdos23Certificate90H8Core.tags178_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host178 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number178_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host178 = 77404913254589485479663490149703680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host178 Erdos23Certificate90H8Core.tags178_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host178 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number178_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host178 = 151961967870874320233602761666048000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host178 Erdos23Certificate90H8Core.tags178_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host178 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number178_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host178 = -26937573635757281848645705913187840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host178 Erdos23Certificate90H8Core.tags178_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host178 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number178_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host178 = 29201965538854474608280147301068800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host178 Erdos23Certificate90H8Core.tags178_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host178 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number178_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host178 = 265316431778003377029960129060864000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host178 Erdos23Certificate90H8Core.tags178_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host178 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number178_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host178 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host178 = 1370391830520045111194002260932966400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost178
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host178 = -262599082554657749855342677470720 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host178).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked179 : score (matrix 8 0x5049b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host179 = matrix 8 0x5049b13 :=
    Erdos23Certificate90H8.padded_eq 0x5049b13 Erdos23Certificate90H8Core.padding179 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host179 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host179 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags179_2, Erdos23Certificate90H8Core.tagOK179_2, Erdos23Certificate90H8Core.tagLabel179_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host179 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags179_3, Erdos23Certificate90H8Core.tagOK179_3, Erdos23Certificate90H8Core.tagLabel179_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host179 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags179_4, Erdos23Certificate90H8Core.tagOK179_4, Erdos23Certificate90H8Core.tagLabel179_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host179 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags179_5, Erdos23Certificate90H8Core.tagOK179_5, Erdos23Certificate90H8Core.tagLabel179_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host179 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags179_6, Erdos23Certificate90H8Core.tagOK179_6, Erdos23Certificate90H8Core.tagLabel179_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host179 = -829258944088886377178112000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host179 tags4 tags5).trans Erdos23Certificate90H8Core.number179_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host179 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host179 Erdos23Certificate90H8Core.tags179_5 Erdos23Certificate90H8Core.tagOK179_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host179 tags5).trans (hs.trans Erdos23Certificate90H8Core.number179_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host179 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host179 tags6).trans Erdos23Certificate90H8Core.number179_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host179 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host179 tags6).trans Erdos23Certificate90H8Core.number179_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host179 = 24261270574953667368960000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host179 tags6).trans Erdos23Certificate90H8Core.number179_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host179 = 95572578163039389941760000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host179 tags6).trans Erdos23Certificate90H8Core.number179_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host179 = -174392859332898411448320000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host179 tags6).trans Erdos23Certificate90H8Core.number179_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host179 = 3020883885484228882047814689530880000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host179 tags6).trans Erdos23Certificate90H8Core.number179_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host179 = -212547004129271892326400000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host179 tags6).trans Erdos23Certificate90H8Core.number179_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host179 = -824942617026987507449333356998604800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host179 Erdos23Certificate90H8Core.tags179_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host179 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number179_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host179 = -53797775674195300547322230066472960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host179 Erdos23Certificate90H8Core.tags179_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host179 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number179_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host179 = 28325448315919835961116153418547200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host179 Erdos23Certificate90H8Core.tags179_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host179 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number179_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host179 = 298061804113046970554309225858334720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host179 Erdos23Certificate90H8Core.tags179_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host179 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number179_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host179 = -495488814352139137876299297099571200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host179 Erdos23Certificate90H8Core.tags179_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host179 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number179_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host179 = 91251428838729147510265316750284800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host179 Erdos23Certificate90H8Core.tags179_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host179 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number179_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host179 = -150724493235987515505041846139924480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host179 Erdos23Certificate90H8Core.tags179_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host179 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number179_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host179 = -300954009481850855097275705158164480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host179 Erdos23Certificate90H8Core.tags179_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host179 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number179_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host179 = -25677464489246739688214456179077120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host179 Erdos23Certificate90H8Core.tags179_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host179 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number179_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host179 = -8668382359226127253080676003123200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host179 Erdos23Certificate90H8Core.tags179_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host179 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number179_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host179 = -41263528698699949397558452233830400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host179 Erdos23Certificate90H8Core.tags179_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host179 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number179_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host179 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host179 = -440903400595271657301318606098784000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost179
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host179 = -262877974743577684051240419505920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host179).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
