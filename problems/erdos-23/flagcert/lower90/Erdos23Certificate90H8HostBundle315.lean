import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost315Pairs
import Erdos23Certificate90H8CoreHost315Grams
import Erdos23Certificate90H8WideWindow315
import Erdos23Certificate90H8CoreHost316Pairs
import Erdos23Certificate90H8CoreHost316Grams
import Erdos23Certificate90H8CoreHost317Pairs
import Erdos23Certificate90H8CoreHost317Grams
import Erdos23Certificate90H8CoreHost318Pairs
import Erdos23Certificate90H8CoreHost318Grams
import Erdos23Certificate90H8CoreHost319Pairs
import Erdos23Certificate90H8CoreHost319Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked315 : score (matrix 8 0x9b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host315 = matrix 8 0x9b3 :=
    Erdos23Certificate90H8.padded_eq 0x9b3 Erdos23Certificate90H8Core.padding315 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host315 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host315 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags315_2, Erdos23Certificate90H8Core.tagOK315_2, Erdos23Certificate90H8Core.tagLabel315_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host315 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags315_3, Erdos23Certificate90H8Core.tagOK315_3, Erdos23Certificate90H8Core.tagLabel315_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host315 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags315_4, Erdos23Certificate90H8Core.tagOK315_4, Erdos23Certificate90H8Core.tagLabel315_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host315 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags315_5, Erdos23Certificate90H8Core.tagOK315_5, Erdos23Certificate90H8Core.tagLabel315_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host315 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags315_6, Erdos23Certificate90H8Core.tagOK315_6, Erdos23Certificate90H8Core.tagLabel315_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host315 = 1119438900722441993379840000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host315 tags4 tags5).trans Erdos23Certificate90H8Core.number315_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host315 = -176980196679823595520000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host315 Erdos23Certificate90H8Core.tags315_5 Erdos23Certificate90H8Core.tagOK315_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host315 tags5).trans (hs.trans Erdos23Certificate90H8Core.number315_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host315 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host315 tags6).trans Erdos23Certificate90H8Core.number315_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host315 = -1954219619528550610790400000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host315 tags6).trans Erdos23Certificate90H8Core.number315_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host315 = -231233044453877889561600000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host315 tags6).trans Erdos23Certificate90H8Core.number315_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host315 = 256842763210567907880640682250240000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host315 tags6).trans Erdos23Certificate90H8Core.number315_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host315 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host315 tags6).trans Erdos23Certificate90H8Core.number315_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host315 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host315 tags6).trans Erdos23Certificate90H8Core.number315_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host315 = -247984296186738147886080000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host315 tags6).trans Erdos23Certificate90H8Core.number315_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host315 = 795247553682082811337965453503088640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host315 Erdos23Certificate90H8Core.tags315_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host315 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number315_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host315 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host315 Erdos23Certificate90H8Core.tags315_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host315 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number315_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host315 = -9255175082450057365784504465817600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host315 Erdos23Certificate90H8Core.tags315_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host315 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number315_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host315 = -1042364974957356555896677403359334400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host315 Erdos23Certificate90H8Core.tags315_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host315 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number315_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host315 = -98127601666934828273425485489070080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host315 Erdos23Certificate90H8Core.tags315_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host315 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number315_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host315 = 9869000333490987733950504425164800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host315 Erdos23Certificate90H8Core.tags315_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host315 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number315_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host315 = 510705268610884240802196314819358720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host315 Erdos23Certificate90H8Core.tags315_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host315 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number315_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host315 = 1453365586266551733007124234907586560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host315 Erdos23Certificate90H8Core.tags315_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host315 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number315_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host315 = 288812735450314309040543854926842880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host315 Erdos23Certificate90H8Core.tags315_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host315 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number315_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host315 = 390679406312943926297468807306956800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host315 Erdos23Certificate90H8Core.tags315_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host315 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number315_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host315 = 910754428951190788023377647042560000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host315 Erdos23Certificate90H8Core.tags315_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host315 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number315_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host315 = -2969714694951300725130240000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host315 = 993900727528310081779232887653638400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost315
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host315 = -263232438253631141867006478785280 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host315).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked316 : score (matrix 8 0x109b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host316 = matrix 8 0x109b3 :=
    Erdos23Certificate90H8.padded_eq 0x109b3 Erdos23Certificate90H8Core.padding316 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host316 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host316 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags316_2, Erdos23Certificate90H8Core.tagOK316_2, Erdos23Certificate90H8Core.tagLabel316_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host316 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags316_3, Erdos23Certificate90H8Core.tagOK316_3, Erdos23Certificate90H8Core.tagLabel316_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host316 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags316_4, Erdos23Certificate90H8Core.tagOK316_4, Erdos23Certificate90H8Core.tagLabel316_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host316 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags316_5, Erdos23Certificate90H8Core.tagOK316_5, Erdos23Certificate90H8Core.tagLabel316_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host316 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags316_6, Erdos23Certificate90H8Core.tagOK316_6, Erdos23Certificate90H8Core.tagLabel316_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host316 = 596724269076886550713344000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host316 tags4 tags5).trans Erdos23Certificate90H8Core.number316_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host316 = -302161311404576870400000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host316 Erdos23Certificate90H8Core.tags316_5 Erdos23Certificate90H8Core.tagOK316_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host316 tags5).trans (hs.trans Erdos23Certificate90H8Core.number316_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host316 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host316 tags6).trans Erdos23Certificate90H8Core.number316_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host316 = -821372197837738569200640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host316 tags6).trans Erdos23Certificate90H8Core.number316_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host316 = -430853210429626234736640000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host316 tags6).trans Erdos23Certificate90H8Core.number316_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host316 = -846874628737308344257488571926528000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host316 tags6).trans Erdos23Certificate90H8Core.number316_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host316 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host316 tags6).trans Erdos23Certificate90H8Core.number316_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host316 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host316 tags6).trans Erdos23Certificate90H8Core.number316_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host316 = -307611103529501131852800000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host316 tags6).trans Erdos23Certificate90H8Core.number316_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host316 = 446862061246855037261885839232317440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host316 Erdos23Certificate90H8Core.tags316_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host316 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number316_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host316 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host316 Erdos23Certificate90H8Core.tags316_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host316 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number316_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host316 = -80303417016513545885380038962380800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host316 Erdos23Certificate90H8Core.tags316_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host316 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number316_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host316 = 1636935976263206472355839392823398400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host316 Erdos23Certificate90H8Core.tags316_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host316 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number316_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host316 = 428534209458654541512879813166448640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host316 Erdos23Certificate90H8Core.tags316_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host316 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number316_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host316 = 111023010477109883972783269222963200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host316 Erdos23Certificate90H8Core.tags316_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host316 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number316_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host316 = 88517463454469651798703836233175040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host316 Erdos23Certificate90H8Core.tags316_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host316 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number316_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host316 = 687890932461412776572248808877219840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host316 Erdos23Certificate90H8Core.tags316_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host316 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number316_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host316 = 254408010135752575297202712655104000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host316 Erdos23Certificate90H8Core.tags316_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host316 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number316_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host316 = -67095542620009199585241988145510400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host316 Erdos23Certificate90H8Core.tags316_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host316 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number316_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host316 = 367087925653245859443748101645926400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host316 Erdos23Certificate90H8Core.tags316_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host316 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number316_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host316 = -3001071720844148402626560000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host316 = 1239096047996474222669285603826240000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost316
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host316 = -263226195354726946829221351626240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host316).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked317 : score (matrix 8 0x4109b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host317 = matrix 8 0x4109b3 :=
    Erdos23Certificate90H8.padded_eq 0x4109b3 Erdos23Certificate90H8Core.padding317 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host317 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host317 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags317_2, Erdos23Certificate90H8Core.tagOK317_2, Erdos23Certificate90H8Core.tagLabel317_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host317 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags317_3, Erdos23Certificate90H8Core.tagOK317_3, Erdos23Certificate90H8Core.tagLabel317_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host317 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags317_4, Erdos23Certificate90H8Core.tagOK317_4, Erdos23Certificate90H8Core.tagLabel317_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host317 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags317_5, Erdos23Certificate90H8Core.tagOK317_5, Erdos23Certificate90H8Core.tagLabel317_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host317 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags317_6, Erdos23Certificate90H8Core.tagOK317_6, Erdos23Certificate90H8Core.tagLabel317_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host317 = 401562658366982171845632000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host317 tags4 tags5).trans Erdos23Certificate90H8Core.number317_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host317 = -427342426129330145280000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host317 Erdos23Certificate90H8Core.tags317_5 Erdos23Certificate90H8Core.tagOK317_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host317 tags5).trans (hs.trans Erdos23Certificate90H8Core.number317_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host317 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host317 tags6).trans Erdos23Certificate90H8Core.number317_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host317 = -2675735801385655343892480000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host317 tags6).trans Erdos23Certificate90H8Core.number317_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host317 = -232966248065883003893760000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host317 tags6).trans Erdos23Certificate90H8Core.number317_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host317 = -2163009109556386100782080000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host317 tags6).trans Erdos23Certificate90H8Core.number317_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host317 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host317 tags6).trans Erdos23Certificate90H8Core.number317_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host317 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host317 tags6).trans Erdos23Certificate90H8Core.number317_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host317 = 524477406921069684741120000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host317 tags6).trans Erdos23Certificate90H8Core.number317_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host317 = 191726140522029367066118842669056000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host317 Erdos23Certificate90H8Core.tags317_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host317 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number317_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host317 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host317 Erdos23Certificate90H8Core.tags317_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host317 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number317_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host317 = 349549303039337836022544625935974400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host317 Erdos23Certificate90H8Core.tags317_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host317 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number317_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host317 = 687950922217043776345146660452290560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host317 Erdos23Certificate90H8Core.tags317_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host317 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number317_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host317 = -1092792813565426925873106531524935680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host317 Erdos23Certificate90H8Core.tags317_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host317 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number317_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host317 = 1099215679360626807639792338100787200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host317 Erdos23Certificate90H8Core.tags317_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host317 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number317_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host317 = -5912721775651248532395880609541529600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host317 Erdos23Certificate90H8Core.tags317_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host317 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number317_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host317 = 5304837701897279054792712471509913600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host317 Erdos23Certificate90H8Core.tags317_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host317 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number317_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host317 = 1571769499085569134932238720675486720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host317 Erdos23Certificate90H8Core.tags317_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host317 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number317_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host317 = -276206800580146130109155716702003200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host317 Erdos23Certificate90H8Core.tags317_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host317 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number317_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host317 = 1224075160368638647676384223972556800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host317 Erdos23Certificate90H8Core.tags317_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host317 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number317_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host317 = -3032428746736996080122880000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host317 = 4457776261732454414866793080516300800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost317
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host317 = -262988160041366420859893936102400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host317).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked318 : score (matrix 8 0x8109b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host318 = matrix 8 0x8109b3 :=
    Erdos23Certificate90H8.padded_eq 0x8109b3 Erdos23Certificate90H8Core.padding318 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host318 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host318 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags318_2, Erdos23Certificate90H8Core.tagOK318_2, Erdos23Certificate90H8Core.tagLabel318_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host318 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags318_3, Erdos23Certificate90H8Core.tagOK318_3, Erdos23Certificate90H8Core.tagLabel318_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host318 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags318_4, Erdos23Certificate90H8Core.tagOK318_4, Erdos23Certificate90H8Core.tagLabel318_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host318 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags318_5, Erdos23Certificate90H8Core.tagOK318_5, Erdos23Certificate90H8Core.tagLabel318_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host318 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags318_6, Erdos23Certificate90H8Core.tagOK318_6, Erdos23Certificate90H8Core.tagLabel318_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host318 = 376015077481999998163968000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host318 tags4 tags5).trans Erdos23Certificate90H8Core.number318_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host318 = -427342426129330145280000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host318 Erdos23Certificate90H8Core.tags318_5 Erdos23Certificate90H8Core.tagOK318_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host318 tags5).trans (hs.trans Erdos23Certificate90H8Core.number318_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host318 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host318 tags6).trans Erdos23Certificate90H8Core.number318_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host318 = 2875921507195004109219840000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host318 tags6).trans Erdos23Certificate90H8Core.number318_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host318 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host318 tags6).trans Erdos23Certificate90H8Core.number318_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host318 = -1675590364372344666301440000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host318 tags6).trans Erdos23Certificate90H8Core.number318_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host318 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host318 tags6).trans Erdos23Certificate90H8Core.number318_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host318 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host318 tags6).trans Erdos23Certificate90H8Core.number318_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host318 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host318 tags6).trans Erdos23Certificate90H8Core.number318_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host318 = 394181397483022604258301671733288960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host318 Erdos23Certificate90H8Core.tags318_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host318 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number318_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host318 = -327596826064834946626687498387046400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host318 Erdos23Certificate90H8Core.tags318_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host318 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number318_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host318 = -53587174446866345349879408358195200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host318 Erdos23Certificate90H8Core.tags318_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host318 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number318_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host318 = -1162726580439888281612509401450086400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host318 Erdos23Certificate90H8Core.tags318_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host318 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number318_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host318 = 184758631533289011987984828788305920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host318 Erdos23Certificate90H8Core.tags318_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host318 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number318_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host318 = -277946828948553025637486810846361600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host318 Erdos23Certificate90H8Core.tags318_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host318 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number318_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host318 = -1324512522974882620854701166699601920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host318 Erdos23Certificate90H8Core.tags318_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host318 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number318_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host318 = -95333707713169482042286296848056320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host318 Erdos23Certificate90H8Core.tags318_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host318 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number318_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host318 = 31479944558316631854070791575347200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host318 Erdos23Certificate90H8Core.tags318_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host318 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number318_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host318 = 42625308766560180934258491522508800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host318 Erdos23Certificate90H8Core.tags318_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host318 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number318_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host318 = 12949034087289455719750091656396800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host318 Erdos23Certificate90H8Core.tags318_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host318 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number318_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host318 = -3032428746736996080122880000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host318 = 4458870883933871260433353328443968000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost318
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host318 = -263392787512341256343378869532160 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host318).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked319 : score (matrix 8 0x40109b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host319 = matrix 8 0x40109b3 :=
    Erdos23Certificate90H8.padded_eq 0x40109b3 Erdos23Certificate90H8Core.padding319 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host319 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host319 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags319_2, Erdos23Certificate90H8Core.tagOK319_2, Erdos23Certificate90H8Core.tagLabel319_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host319 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags319_3, Erdos23Certificate90H8Core.tagOK319_3, Erdos23Certificate90H8Core.tagLabel319_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host319 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags319_4, Erdos23Certificate90H8Core.tagOK319_4, Erdos23Certificate90H8Core.tagLabel319_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host319 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags319_5, Erdos23Certificate90H8Core.tagOK319_5, Erdos23Certificate90H8Core.tagLabel319_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host319 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags319_6, Erdos23Certificate90H8Core.tagOK319_6, Erdos23Certificate90H8Core.tagLabel319_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host319 = 1343585671111448097113088000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host319 tags4 tags5).trans Erdos23Certificate90H8Core.number319_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host319 = 4316590162922526720000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host319 Erdos23Certificate90H8Core.tags319_5 Erdos23Certificate90H8Core.tagOK319_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host319 tags5).trans (hs.trans Erdos23Certificate90H8Core.number319_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host319 = -1292768301123834881955840000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host319 tags6).trans Erdos23Certificate90H8Core.number319_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host319 = -1816620415079490130745244331459584000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host319 tags6).trans Erdos23Certificate90H8Core.number319_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host319 = 287491591041879294766080000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host319 tags6).trans Erdos23Certificate90H8Core.number319_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host319 = -8666751204332216715171677879808000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host319 tags6).trans Erdos23Certificate90H8Core.number319_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host319 = -385265418412445664952320000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host319 tags6).trans Erdos23Certificate90H8Core.number319_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host319 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host319 tags6).trans Erdos23Certificate90H8Core.number319_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host319 = -1505388984366452613120000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host319 tags6).trans Erdos23Certificate90H8Core.number319_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host319 = -121451949129549934186604836370749440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host319 Erdos23Certificate90H8Core.tags319_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host319 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number319_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host319 = 627872892135146083775227544943298560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host319 Erdos23Certificate90H8Core.tags319_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host319 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number319_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host319 = -45062824882381973690296411850342400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host319 Erdos23Certificate90H8Core.tags319_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host319 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number319_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host319 = 458280361508287823374322865972510720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host319 Erdos23Certificate90H8Core.tags319_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host319 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number319_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host319 = -41943050368501088197803652480880640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host319 Erdos23Certificate90H8Core.tags319_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host319 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number319_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host319 = 230093986052650394486095358535014400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host319 Erdos23Certificate90H8Core.tags319_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host319 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number319_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host319 = 227232708138213840381957437288079360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host319 Erdos23Certificate90H8Core.tags319_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host319 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number319_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host319 = 27715165611117660265251248209244160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host319 Erdos23Certificate90H8Core.tags319_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host319 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number319_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host319 = -126903213929387490154237709393725440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host319 Erdos23Certificate90H8Core.tags319_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host319 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number319_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host319 = 36455455792346627165575131579801600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host319 Erdos23Certificate90H8Core.tags319_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host319 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number319_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host319 = -208551938008454170702423748886528000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host319 Erdos23Certificate90H8Core.tags319_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host319 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number319_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host319 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host319 = 805432002093642644287260139868083200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost319
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host319 = -262827475089011578204641925585920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host319).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
