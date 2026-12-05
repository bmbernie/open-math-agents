import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost165Pairs
import Erdos23Certificate90H8CoreHost165Grams
import Erdos23Certificate90H8WideWindow165
import Erdos23Certificate90H8CoreHost166Pairs
import Erdos23Certificate90H8CoreHost166Grams
import Erdos23Certificate90H8CoreHost167Pairs
import Erdos23Certificate90H8CoreHost167Grams
import Erdos23Certificate90H8CoreHost168Pairs
import Erdos23Certificate90H8CoreHost168Grams
import Erdos23Certificate90H8CoreHost169Pairs
import Erdos23Certificate90H8CoreHost169Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked165 : score (matrix 8 0x1831b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host165 = matrix 8 0x1831b13 :=
    Erdos23Certificate90H8.padded_eq 0x1831b13 Erdos23Certificate90H8Core.padding165 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host165 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host165 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags165_2, Erdos23Certificate90H8Core.tagOK165_2, Erdos23Certificate90H8Core.tagLabel165_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host165 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags165_3, Erdos23Certificate90H8Core.tagOK165_3, Erdos23Certificate90H8Core.tagLabel165_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host165 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags165_4, Erdos23Certificate90H8Core.tagOK165_4, Erdos23Certificate90H8Core.tagLabel165_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host165 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags165_5, Erdos23Certificate90H8Core.tagOK165_5, Erdos23Certificate90H8Core.tagLabel165_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host165 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags165_6, Erdos23Certificate90H8Core.tagOK165_6, Erdos23Certificate90H8Core.tagLabel165_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host165 = -157396951321144714561536000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host165 tags4 tags5).trans Erdos23Certificate90H8Core.number165_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host165 = -51799081955070320640000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host165 Erdos23Certificate90H8Core.tags165_5 Erdos23Certificate90H8Core.tagOK165_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host165 tags5).trans (hs.trans Erdos23Certificate90H8Core.number165_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host165 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host165 tags6).trans Erdos23Certificate90H8Core.number165_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host165 = -483992250375434943098880000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host165 tags6).trans Erdos23Certificate90H8Core.number165_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host165 = 348623250651782367528960000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host165 tags6).trans Erdos23Certificate90H8Core.number165_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host165 = 6289440887599722009400320000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host165 tags6).trans Erdos23Certificate90H8Core.number165_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host165 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host165 tags6).trans Erdos23Certificate90H8Core.number165_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host165 = -335713424509102157844480000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host165 tags6).trans Erdos23Certificate90H8Core.number165_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host165 = -296185098133530906854400000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host165 tags6).trans Erdos23Certificate90H8Core.number165_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host165 = -789563505556966167778060100289945600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host165 Erdos23Certificate90H8Core.tags165_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host165 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number165_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host165 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host165 Erdos23Certificate90H8Core.tags165_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host165 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number165_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host165 = 3123047977970761379214463721472000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host165 Erdos23Certificate90H8Core.tags165_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host165 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number165_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host165 = -562317036724747937168597295432253440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host165 Erdos23Certificate90H8Core.tags165_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host165 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number165_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host165 = -229328316514937422116761369677701120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host165 Erdos23Certificate90H8Core.tags165_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host165 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number165_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host165 = -368241112610185514456699720373657600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host165 Erdos23Certificate90H8Core.tags165_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host165 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number165_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host165 = 30131244589276861163963358872555520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host165 Erdos23Certificate90H8Core.tags165_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host165 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number165_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host165 = -859050093792830778238201424407572480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host165 Erdos23Certificate90H8Core.tags165_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host165 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number165_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host165 = -346275035595299600003063645339765760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host165 Erdos23Certificate90H8Core.tags165_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host165 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number165_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host165 = 118415126809131120817791999881932800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host165 Erdos23Certificate90H8Core.tags165_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host165 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number165_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host165 = -301540082864697696772813818072268800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host165 Erdos23Certificate90H8Core.tags165_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host165 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number165_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host165 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host165 = -2008594008053029146685488132919046400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost165
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host165 = -262440379094185928731684036250880 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host165).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked166 : score (matrix 8 0x4231b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host166 = matrix 8 0x4231b13 :=
    Erdos23Certificate90H8.padded_eq 0x4231b13 Erdos23Certificate90H8Core.padding166 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host166 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host166 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags166_2, Erdos23Certificate90H8Core.tagOK166_2, Erdos23Certificate90H8Core.tagLabel166_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host166 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags166_3, Erdos23Certificate90H8Core.tagOK166_3, Erdos23Certificate90H8Core.tagLabel166_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host166 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags166_4, Erdos23Certificate90H8Core.tagOK166_4, Erdos23Certificate90H8Core.tagLabel166_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host166 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags166_5, Erdos23Certificate90H8Core.tagOK166_5, Erdos23Certificate90H8Core.tagLabel166_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host166 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags166_6, Erdos23Certificate90H8Core.tagOK166_6, Erdos23Certificate90H8Core.tagLabel166_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host166 = -942876731787458456862720000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host166 tags4 tags5).trans Erdos23Certificate90H8Core.number166_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host166 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host166 Erdos23Certificate90H8Core.tags166_5 Erdos23Certificate90H8Core.tagOK166_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host166 tags5).trans (hs.trans Erdos23Certificate90H8Core.number166_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host166 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host166 tags6).trans Erdos23Certificate90H8Core.number166_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host166 = -213608507306404882129920000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host166 tags6).trans Erdos23Certificate90H8Core.number166_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host166 = -140195746105936708239360000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host166 tags6).trans Erdos23Certificate90H8Core.number166_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host166 = -79804404561326860800000000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host166 tags6).trans Erdos23Certificate90H8Core.number166_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host166 = 582612390654752676556800000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host166 tags6).trans Erdos23Certificate90H8Core.number166_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host166 = 4374727743059053375564800000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host166 tags6).trans Erdos23Certificate90H8Core.number166_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host166 = 9064707862851757670400000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host166 tags6).trans Erdos23Certificate90H8Core.number166_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host166 = -554444315706421488757343624115148800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host166 Erdos23Certificate90H8Core.tags166_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host166 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number166_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host166 = -296807207252163205873678551936184320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host166 Erdos23Certificate90H8Core.tags166_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host166 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number166_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host166 = -31405817484502475776241046832742400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host166 Erdos23Certificate90H8Core.tags166_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host166 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number166_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host166 = -147161721120393885592027958926848000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host166 Erdos23Certificate90H8Core.tags166_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host166 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number166_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host166 = 655899142849329301620311463701913600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host166 Erdos23Certificate90H8Core.tags166_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host166 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number166_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host166 = -350417189826942688162657820884377600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host166 Erdos23Certificate90H8Core.tags166_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host166 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number166_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host166 = -1991066017206069077878992595733729280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host166 Erdos23Certificate90H8Core.tags166_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host166 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number166_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host166 = -348420473167653178389329798565457920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host166 Erdos23Certificate90H8Core.tags166_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host166 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number166_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host166 = 61927970387358905457571997872896000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host166 Erdos23Certificate90H8Core.tags166_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host166 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number166_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host166 = -50277120400729711746421465132339200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host166 Erdos23Certificate90H8Core.tags166_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host166 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number166_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host166 = -25214343105923258083098970506854400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host166 Erdos23Certificate90H8Core.tags166_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host166 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number166_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host166 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host166 = -512795078122533625176025283454700800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost166
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host166 = -262718341113486597933654513573120 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host166).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked167 : score (matrix 8 0x41b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host167 = matrix 8 0x41b13 :=
    Erdos23Certificate90H8.padded_eq 0x41b13 Erdos23Certificate90H8Core.padding167 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host167 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host167 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags167_2, Erdos23Certificate90H8Core.tagOK167_2, Erdos23Certificate90H8Core.tagLabel167_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host167 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags167_3, Erdos23Certificate90H8Core.tagOK167_3, Erdos23Certificate90H8Core.tagLabel167_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host167 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags167_4, Erdos23Certificate90H8Core.tagOK167_4, Erdos23Certificate90H8Core.tagLabel167_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host167 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags167_5, Erdos23Certificate90H8Core.tagOK167_5, Erdos23Certificate90H8Core.tagLabel167_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host167 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags167_6, Erdos23Certificate90H8Core.tagOK167_6, Erdos23Certificate90H8Core.tagLabel167_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host167 = 456120712199648426692608000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host167 tags4 tags5).trans Erdos23Certificate90H8Core.number167_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host167 = -25899540977535160320000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host167 Erdos23Certificate90H8Core.tags167_5 Erdos23Certificate90H8Core.tagOK167_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host167 tags5).trans (hs.trans Erdos23Certificate90H8Core.number167_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host167 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host167 tags6).trans Erdos23Certificate90H8Core.number167_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host167 = -666981079361569732193280000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host167 tags6).trans Erdos23Certificate90H8Core.number167_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host167 = -566891988073026541918753147656192000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host167 tags6).trans Erdos23Certificate90H8Core.number167_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host167 = -705339657542491469245440000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host167 tags6).trans Erdos23Certificate90H8Core.number167_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host167 = -565209706488456462935040000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host167 tags6).trans Erdos23Certificate90H8Core.number167_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host167 = 61531125610082871536640000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host167 tags6).trans Erdos23Certificate90H8Core.number167_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host167 = -685716770020949836646400000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host167 tags6).trans Erdos23Certificate90H8Core.number167_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host167 = -22854067783860760324084593184296960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host167 Erdos23Certificate90H8Core.tags167_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host167 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number167_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host167 = 188995380488139746673785069632419840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host167 Erdos23Certificate90H8Core.tags167_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host167 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number167_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host167 = 18514720382892370587703974238617600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host167 Erdos23Certificate90H8Core.tags167_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host167 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number167_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host167 = 969035195457393179283820366831226880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host167 Erdos23Certificate90H8Core.tags167_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host167 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number167_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host167 = 177239612489293510123716695304314880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host167 Erdos23Certificate90H8Core.tags167_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host167 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number167_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host167 = 19476307127163946891624929658368000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host167 Erdos23Certificate90H8Core.tags167_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host167 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number167_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host167 = -485140012177971022864602995718512640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host167 Erdos23Certificate90H8Core.tags167_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host167 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number167_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host167 = 471977103193624084424354383243714560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host167 Erdos23Certificate90H8Core.tags167_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host167 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number167_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host167 = -28768237705144409003681046745774080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host167 Erdos23Certificate90H8Core.tags167_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host167 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number167_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host167 = 5603091215226349478402968551475200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host167 Erdos23Certificate90H8Core.tags167_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host167 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number167_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host167 = 274894779661983690693905966520729600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host167 Erdos23Certificate90H8Core.tags167_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host167 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number167_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host167 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host167 = 1109149917760858888636909341845644800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost167
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host167 = -263114544698330427810087478264320 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host167).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked168 : score (matrix 8 0x1041b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host168 = matrix 8 0x1041b13 :=
    Erdos23Certificate90H8.padded_eq 0x1041b13 Erdos23Certificate90H8Core.padding168 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host168 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host168 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags168_2, Erdos23Certificate90H8Core.tagOK168_2, Erdos23Certificate90H8Core.tagLabel168_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host168 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags168_3, Erdos23Certificate90H8Core.tagOK168_3, Erdos23Certificate90H8Core.tagLabel168_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host168 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags168_4, Erdos23Certificate90H8Core.tagOK168_4, Erdos23Certificate90H8Core.tagLabel168_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host168 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags168_5, Erdos23Certificate90H8Core.tagOK168_5, Erdos23Certificate90H8Core.tagLabel168_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host168 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags168_6, Erdos23Certificate90H8Core.tagOK168_6, Erdos23Certificate90H8Core.tagLabel168_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host168 = 482221340194782492767232000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host168 tags4 tags5).trans Erdos23Certificate90H8Core.number168_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host168 = -34532721303380213760000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host168 Erdos23Certificate90H8Core.tags168_5 Erdos23Certificate90H8Core.tagOK168_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host168 tags5).trans (hs.trans Erdos23Certificate90H8Core.number168_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host168 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host168 tags6).trans Erdos23Certificate90H8Core.number168_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host168 = -479276292195704942991360000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host168 tags6).trans Erdos23Certificate90H8Core.number168_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host168 = 163600034378210162923095899997696000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host168 tags6).trans Erdos23Certificate90H8Core.number168_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host168 = -78047404607344109414400000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host168 tags6).trans Erdos23Certificate90H8Core.number168_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host168 = -1117459747732770071562240000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host168 tags6).trans Erdos23Certificate90H8Core.number168_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host168 = 82414126569662585026560000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host168 tags6).trans Erdos23Certificate90H8Core.number168_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host168 = -309737057837176658304000000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host168 tags6).trans Erdos23Certificate90H8Core.number168_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host168 = 556876351545294415642273487732797440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host168 Erdos23Certificate90H8Core.tags168_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host168 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number168_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host168 = 240766655544801184969633546638213120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host168 Erdos23Certificate90H8Core.tags168_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host168 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number168_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host168 = -3237579156669844083711643459584000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host168 Erdos23Certificate90H8Core.tags168_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host168 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number168_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host168 = -17519993207309291941443728777564160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host168 Erdos23Certificate90H8Core.tags168_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host168 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number168_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host168 = 163296626505266029158802444293058560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host168 Erdos23Certificate90H8Core.tags168_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host168 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number168_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host168 = 53325965530606137409410708638361600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host168 Erdos23Certificate90H8Core.tags168_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host168 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number168_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host168 = 318291536991582910619682678187130880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host168 Erdos23Certificate90H8Core.tags168_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host168 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number168_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host168 = 401888251945431041644793175709777920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host168 Erdos23Certificate90H8Core.tags168_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host168 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number168_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host168 = -167133140312115550383013226621875200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host168 Erdos23Certificate90H8Core.tags168_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host168 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number168_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host168 = -15348085961752419456685274879385600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host168 Erdos23Certificate90H8Core.tags168_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host168 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number168_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host168 = -342019347910168944544982896420454400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host168 Erdos23Certificate90H8Core.tags168_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host168 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number168_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host168 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host168 = 101367444600708551200012685309856000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost168
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host168 = -263036418046535080340143651971840 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host168).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked169 : score (matrix 8 0x2041b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host169 = matrix 8 0x2041b13 :=
    Erdos23Certificate90H8.padded_eq 0x2041b13 Erdos23Certificate90H8Core.padding169 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host169 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host169 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags169_2, Erdos23Certificate90H8Core.tagOK169_2, Erdos23Certificate90H8Core.tagLabel169_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host169 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags169_3, Erdos23Certificate90H8Core.tagOK169_3, Erdos23Certificate90H8Core.tagLabel169_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host169 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags169_4, Erdos23Certificate90H8Core.tagOK169_4, Erdos23Certificate90H8Core.tagLabel169_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host169 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags169_5, Erdos23Certificate90H8Core.tagOK169_5, Erdos23Certificate90H8Core.tagLabel169_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host169 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags169_6, Erdos23Certificate90H8Core.tagOK169_6, Erdos23Certificate90H8Core.tagLabel169_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host169 = 85294736226542333804544000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host169 tags4 tags5).trans Erdos23Certificate90H8Core.number169_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host169 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host169 Erdos23Certificate90H8Core.tags169_5 Erdos23Certificate90H8Core.tagOK169_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host169 tags5).trans (hs.trans Erdos23Certificate90H8Core.number169_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host169 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host169 tags6).trans Erdos23Certificate90H8Core.number169_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host169 = -261892144020506421058560000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host169 tags6).trans Erdos23Certificate90H8Core.number169_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host169 = 119269908138137484099687020310528000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host169 tags6).trans Erdos23Certificate90H8Core.number169_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host169 = -1668081181362852243778560000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host169 tags6).trans Erdos23Certificate90H8Core.number169_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host169 = 625542067834275910348800000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host169 tags6).trans Erdos23Certificate90H8Core.number169_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host169 = 82414126569662585026560000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host169 tags6).trans Erdos23Certificate90H8Core.number169_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host169 = -75747412108525864734720000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host169 tags6).trans Erdos23Certificate90H8Core.number169_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host169 = -306816635393017341525251074984550400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host169 Erdos23Certificate90H8Core.tags169_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host169 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number169_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host169 = -308849114814927696936022385225502720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host169 Erdos23Certificate90H8Core.tags169_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host169 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number169_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host169 = 78649796613893381150535173387059200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host169 Erdos23Certificate90H8Core.tags169_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host169 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number169_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host169 = 315801662460094549426650226578800640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host169 Erdos23Certificate90H8Core.tags169_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host169 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number169_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host169 = -152654813817890323913598053026160640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host169 Erdos23Certificate90H8Core.tags169_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host169 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number169_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host169 = -3779146144658559452307060671078400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host169 Erdos23Certificate90H8Core.tags169_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host169 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number169_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host169 = -371805387097962225513390403274956800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host169 Erdos23Certificate90H8Core.tags169_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host169 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number169_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host169 = -214165375897322940100334653126533120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host169 Erdos23Certificate90H8Core.tags169_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host169 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number169_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host169 = -41658192054124880002754195786526720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host169 Erdos23Certificate90H8Core.tags169_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host169 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number169_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host169 = 128689207191152371169577196803993600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host169 Erdos23Certificate90H8Core.tags169_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host169 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number169_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host169 = 159049949040866778655304848195584000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host169 Erdos23Certificate90H8Core.tags169_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host169 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number169_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host169 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host169 = 1810475168732354461018335789252902400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost169
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host169 = -262779904808642315503571566440960 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host169).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
