import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost035Pairs
import Erdos23Certificate90H8CoreHost035Grams
import Erdos23Certificate90H8WideWindow030
import Erdos23Certificate90H8CoreHost036Pairs
import Erdos23Certificate90H8CoreHost036Grams
import Erdos23Certificate90H8CoreHost037Pairs
import Erdos23Certificate90H8CoreHost037Grams
import Erdos23Certificate90H8CoreHost038Pairs
import Erdos23Certificate90H8CoreHost038Grams
import Erdos23Certificate90H8CoreHost039Pairs
import Erdos23Certificate90H8CoreHost039Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked35 : score (matrix 8 0x20844b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host35 = matrix 8 0x20844b :=
    Erdos23Certificate90H8.padded_eq 0x20844b Erdos23Certificate90H8Core.padding35 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host35 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host35 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags35_2, Erdos23Certificate90H8Core.tagOK35_2, Erdos23Certificate90H8Core.tagLabel35_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host35 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags35_3, Erdos23Certificate90H8Core.tagOK35_3, Erdos23Certificate90H8Core.tagLabel35_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host35 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags35_4, Erdos23Certificate90H8Core.tagOK35_4, Erdos23Certificate90H8Core.tagLabel35_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host35 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags35_5, Erdos23Certificate90H8Core.tagOK35_5, Erdos23Certificate90H8Core.tagLabel35_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host35 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags35_6, Erdos23Certificate90H8Core.tagOK35_6, Erdos23Certificate90H8Core.tagLabel35_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host35 = 1023694824735884231884800000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host35 tags4 tags5).trans Erdos23Certificate90H8Core.number35_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host35 = -1903616261848834283520000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host35 tags5).trans Erdos23Certificate90H8Core.number35_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host35 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host35 tags6).trans Erdos23Certificate90H8Core.number35_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host35 = 5564073883609640406712320000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host35 tags6).trans Erdos23Certificate90H8Core.number35_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host35 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host35 tags6).trans Erdos23Certificate90H8Core.number35_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host35 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host35 tags6).trans Erdos23Certificate90H8Core.number35_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host35 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host35 tags6).trans Erdos23Certificate90H8Core.number35_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host35 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host35 tags6).trans Erdos23Certificate90H8Core.number35_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host35 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host35 tags6).trans Erdos23Certificate90H8Core.number35_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host35 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host35 Erdos23Certificate90H8Core.tags35_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host35 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number35_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host35 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host35 Erdos23Certificate90H8Core.tags35_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host35 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number35_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host35 = 2369949911101472567083459246080000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host35 Erdos23Certificate90H8Core.tags35_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host35 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number35_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host35 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host35 Erdos23Certificate90H8Core.tags35_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host35 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number35_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host35 = 19088497480688554226253422998929408000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host35 Erdos23Certificate90H8Core.tags35_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host35 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number35_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host35 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host35 Erdos23Certificate90H8Core.tags35_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host35 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number35_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host35 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host35 Erdos23Certificate90H8Core.tags35_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host35 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number35_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host35 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host35 Erdos23Certificate90H8Core.tags35_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host35 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number35_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host35 = -24578981577487042850916377753849856000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host35 Erdos23Certificate90H8Core.tags35_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host35 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number35_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host35 = -562016253830132324005883783907840000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host35 Erdos23Certificate90H8Core.tags35_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host35 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number35_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host35 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host35 Erdos23Certificate90H8Core.tags35_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host35 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number35_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host35 = -24519488945907978697973760000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host35 = 23517623660786688342711588000762240000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost35
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host35 = -263278151748381770431291986048000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host35).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked36 : score (matrix 8 0x40844b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host36 = matrix 8 0x40844b :=
    Erdos23Certificate90H8.padded_eq 0x40844b Erdos23Certificate90H8Core.padding36 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host36 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host36 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags36_2, Erdos23Certificate90H8Core.tagOK36_2, Erdos23Certificate90H8Core.tagLabel36_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host36 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags36_3, Erdos23Certificate90H8Core.tagOK36_3, Erdos23Certificate90H8Core.tagLabel36_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host36 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags36_4, Erdos23Certificate90H8Core.tagOK36_4, Erdos23Certificate90H8Core.tagLabel36_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host36 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags36_5, Erdos23Certificate90H8Core.tagOK36_5, Erdos23Certificate90H8Core.tagLabel36_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host36 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags36_6, Erdos23Certificate90H8Core.tagOK36_6, Erdos23Certificate90H8Core.tagLabel36_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host36 = 1517247224157112324208640000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host36 tags4 tags5).trans Erdos23Certificate90H8Core.number36_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host36 = -630222163786688901120000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host36 tags5).trans Erdos23Certificate90H8Core.number36_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host36 = 431181147002778911692800000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host36 tags6).trans Erdos23Certificate90H8Core.number36_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host36 = -367287770634757346626560000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host36 tags6).trans Erdos23Certificate90H8Core.number36_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host36 = -1090480310095622571417600000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host36 tags6).trans Erdos23Certificate90H8Core.number36_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host36 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host36 tags6).trans Erdos23Certificate90H8Core.number36_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host36 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host36 tags6).trans Erdos23Certificate90H8Core.number36_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host36 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host36 tags6).trans Erdos23Certificate90H8Core.number36_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host36 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host36 tags6).trans Erdos23Certificate90H8Core.number36_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host36 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host36 Erdos23Certificate90H8Core.tags36_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host36 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number36_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host36 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host36 Erdos23Certificate90H8Core.tags36_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host36 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number36_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host36 = 158368328201562892326212340400128000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host36 Erdos23Certificate90H8Core.tags36_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host36 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number36_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host36 = -3193694966675128955515450243670016000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host36 Erdos23Certificate90H8Core.tags36_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host36 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number36_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host36 = -2148228274863796311889311228297216000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host36 Erdos23Certificate90H8Core.tags36_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host36 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number36_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host36 = 73744218754192504491165697494528000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host36 Erdos23Certificate90H8Core.tags36_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host36 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number36_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host36 = 71705847292127207976917695795200000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host36 Erdos23Certificate90H8Core.tags36_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host36 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number36_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host36 = 2816003254487803243669366347257856000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host36 Erdos23Certificate90H8Core.tags36_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host36 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number36_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host36 = 735497689682710338570188712225331200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host36 Erdos23Certificate90H8Core.tags36_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host36 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number36_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host36 = 137918671770626372606501070950400000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host36 Erdos23Certificate90H8Core.tags36_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host36 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number36_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host36 = 200719391736456577949767088799744000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host36 Erdos23Certificate90H8Core.tags36_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host36 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number36_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host36 = -4245638852348759866936320000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host36 = 5532903334403241136290923103065088000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost36
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host36 = -263230916142443722759415978956800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host36).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked37 : score (matrix 8 0x1044b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host37 = matrix 8 0x1044b :=
    Erdos23Certificate90H8.padded_eq 0x1044b Erdos23Certificate90H8Core.padding37 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host37 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host37 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags37_2, Erdos23Certificate90H8Core.tagOK37_2, Erdos23Certificate90H8Core.tagLabel37_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host37 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags37_3, Erdos23Certificate90H8Core.tagOK37_3, Erdos23Certificate90H8Core.tagLabel37_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host37 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags37_4, Erdos23Certificate90H8Core.tagOK37_4, Erdos23Certificate90H8Core.tagLabel37_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host37 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags37_5, Erdos23Certificate90H8Core.tagOK37_5, Erdos23Certificate90H8Core.tagLabel37_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host37 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags37_6, Erdos23Certificate90H8Core.tagOK37_6, Erdos23Certificate90H8Core.tagLabel37_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host37 = 886565949981929062078464000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host37 tags4 tags5).trans Erdos23Certificate90H8Core.number37_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host37 = -388493114663027404800000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host37 tags5).trans Erdos23Certificate90H8Core.number37_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host37 = -1591358831099660729272320000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host37 tags6).trans Erdos23Certificate90H8Core.number37_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host37 = 78451880437872180771840000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host37 tags6).trans Erdos23Certificate90H8Core.number37_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host37 = -498977354013451540254720000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host37 tags6).trans Erdos23Certificate90H8Core.number37_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host37 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host37 tags6).trans Erdos23Certificate90H8Core.number37_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host37 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host37 tags6).trans Erdos23Certificate90H8Core.number37_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host37 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host37 tags6).trans Erdos23Certificate90H8Core.number37_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host37 = -350107126807619833344000000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host37 tags6).trans Erdos23Certificate90H8Core.number37_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host37 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host37 Erdos23Certificate90H8Core.tags37_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host37 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number37_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host37 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host37 Erdos23Certificate90H8Core.tags37_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host37 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number37_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host37 = -146125211959896932663308176762470400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host37 Erdos23Certificate90H8Core.tags37_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host37 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number37_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host37 = -77851580997823452845041119238840320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host37 Erdos23Certificate90H8Core.tags37_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host37 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number37_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host37 = -22778644756784169201744940756254720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host37 Erdos23Certificate90H8Core.tags37_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host37 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number37_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host37 = -13295050413289602724690810596864000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host37 Erdos23Certificate90H8Core.tags37_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host37 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number37_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host37 = 2270294859660176713636640679096360960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host37 Erdos23Certificate90H8Core.tags37_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host37 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number37_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host37 = 201941917459774471300486183177420800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host37 Erdos23Certificate90H8Core.tags37_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host37 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number37_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host37 = 643399688736311389204467200686202880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host37 Erdos23Certificate90H8Core.tags37_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host37 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number37_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host37 = 91079657439044688723490893347328000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host37 Erdos23Certificate90H8Core.tags37_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host37 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number37_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host37 = -354156325548199286851790560670515200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host37 Erdos23Certificate90H8Core.tags37_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host37 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number37_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host37 = -4182924800563064511943680000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host37 = 3454071016645548648514609242933657600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost37
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host37 = -263070462160309671297408783974400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host37).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked38 : score (matrix 8 0x41044b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host38 = matrix 8 0x41044b :=
    Erdos23Certificate90H8.padded_eq 0x41044b Erdos23Certificate90H8Core.padding38 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host38 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host38 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags38_2, Erdos23Certificate90H8Core.tagOK38_2, Erdos23Certificate90H8Core.tagLabel38_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host38 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags38_3, Erdos23Certificate90H8Core.tagOK38_3, Erdos23Certificate90H8Core.tagLabel38_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host38 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags38_4, Erdos23Certificate90H8Core.tagOK38_4, Erdos23Certificate90H8Core.tagLabel38_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host38 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags38_5, Erdos23Certificate90H8Core.tagOK38_5, Erdos23Certificate90H8Core.tagLabel38_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host38 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags38_6, Erdos23Certificate90H8Core.tagOK38_6, Erdos23Certificate90H8Core.tagLabel38_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host38 = -465330344670225543979008000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host38 tags4 tags5).trans Erdos23Certificate90H8Core.number38_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host38 = -487774688410245519360000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host38 tags5).trans Erdos23Certificate90H8Core.number38_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host38 = -2066378215649750516828160000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host38 tags6).trans Erdos23Certificate90H8Core.number38_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host38 = 1411416820902272058040320000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host38 tags6).trans Erdos23Certificate90H8Core.number38_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host38 = -872384248076498057134080000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host38 tags6).trans Erdos23Certificate90H8Core.number38_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host38 = -3920693305689144301363200000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host38 tags6).trans Erdos23Certificate90H8Core.number38_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host38 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host38 tags6).trans Erdos23Certificate90H8Core.number38_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host38 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host38 tags6).trans Erdos23Certificate90H8Core.number38_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host38 = -1308301696861032328519680000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host38 tags6).trans Erdos23Certificate90H8Core.number38_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host38 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host38 Erdos23Certificate90H8Core.tags38_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host38 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number38_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host38 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host38 Erdos23Certificate90H8Core.tags38_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host38 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number38_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host38 = -106113316685669264155360813675315200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host38 Erdos23Certificate90H8Core.tags38_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host38 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number38_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host38 = -4737618422642081912689574332907028480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host38 Erdos23Certificate90H8Core.tags38_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host38 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number38_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host38 = 742087797918349655067629174043033600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host38 Erdos23Certificate90H8Core.tags38_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host38 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number38_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host38 = 92133125203700194915900342973644800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host38 Erdos23Certificate90H8Core.tags38_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host38 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number38_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host38 = 3150685442957720133469185008769761280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host38 Erdos23Certificate90H8Core.tags38_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host38 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number38_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host38 = -2868314708311023038961122343655833600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host38 Erdos23Certificate90H8Core.tags38_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host38 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number38_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host38 = 889611041960918316646417103159623680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host38 Erdos23Certificate90H8Core.tags38_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host38 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number38_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host38 = -184214602283353303632972230612275200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host38 Erdos23Certificate90H8Core.tags38_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host38 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number38_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host38 = -983823639201922405824631936018022400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host38 Erdos23Certificate90H8Core.tags38_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host38 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number38_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host38 = 16538955664460557664286720000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host38 = -4824205914743369711446615524389606400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost38
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host38 = -263209820797881468233552312017920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host38).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked39 : score (matrix 8 0x81044b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host39 = matrix 8 0x81044b :=
    Erdos23Certificate90H8.padded_eq 0x81044b Erdos23Certificate90H8Core.padding39 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host39 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host39 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags39_2, Erdos23Certificate90H8Core.tagOK39_2, Erdos23Certificate90H8Core.tagLabel39_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host39 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags39_3, Erdos23Certificate90H8Core.tagOK39_3, Erdos23Certificate90H8Core.tagLabel39_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host39 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags39_4, Erdos23Certificate90H8Core.tagOK39_4, Erdos23Certificate90H8Core.tagLabel39_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host39 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags39_5, Erdos23Certificate90H8Core.tagOK39_5, Erdos23Certificate90H8Core.tagLabel39_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host39 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags39_6, Erdos23Certificate90H8Core.tagOK39_6, Erdos23Certificate90H8Core.tagLabel39_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host39 = 1506027727264471411359744000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host39 tags4 tags5).trans Erdos23Certificate90H8Core.number39_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host39 = -69065442606760427520000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host39 tags5).trans Erdos23Certificate90H8Core.number39_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host39 = -1007012828777548861255680000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host39 tags6).trans Erdos23Certificate90H8Core.number39_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host39 = -588569070017040116336640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host39 tags6).trans Erdos23Certificate90H8Core.number39_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host39 = -338709793287276707788800000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host39 tags6).trans Erdos23Certificate90H8Core.number39_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host39 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host39 tags6).trans Erdos23Certificate90H8Core.number39_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host39 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host39 tags6).trans Erdos23Certificate90H8Core.number39_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host39 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host39 tags6).trans Erdos23Certificate90H8Core.number39_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host39 = -344516466054406422712320000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host39 tags6).trans Erdos23Certificate90H8Core.number39_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host39 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host39 Erdos23Certificate90H8Core.tags39_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host39 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number39_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host39 = 295934615188042696860060200623104000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host39 Erdos23Certificate90H8Core.tags39_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host39 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number39_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host39 = -106227933735338900715239596700467200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host39 Erdos23Certificate90H8Core.tags39_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host39 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number39_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host39 = -2008362315385424109919713176915804160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host39 Erdos23Certificate90H8Core.tags39_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host39 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number39_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host39 = 315521955343756292157566643009392640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host39 Erdos23Certificate90H8Core.tags39_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host39 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number39_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host39 = -37593844750599854796346462839705600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host39 Erdos23Certificate90H8Core.tags39_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host39 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number39_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host39 = 1526290085247221298872596293180887040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host39 Erdos23Certificate90H8Core.tags39_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host39 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number39_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host39 = 118108538935828132647378461764239360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host39 Erdos23Certificate90H8Core.tags39_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host39 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number39_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host39 = -123710609935348212143033050970234880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host39 Erdos23Certificate90H8Core.tags39_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host39 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number39_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host39 = 14807539689474304323912107045376000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host39 Erdos23Certificate90H8Core.tags39_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host39 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number39_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host39 = -275833628407493749339833179042611200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host39 Erdos23Certificate90H8Core.tags39_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host39 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number39_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host39 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host39 = 1122648463882042015936654920765081600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost39
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host39 = -263007406401210369692840080742400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host39).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
