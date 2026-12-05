import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost140Pairs
import Erdos23Certificate90H8CoreHost140Grams
import Erdos23Certificate90H8WideWindow135
import Erdos23Certificate90H8CoreHost141Pairs
import Erdos23Certificate90H8CoreHost141Grams
import Erdos23Certificate90H8CoreHost142Pairs
import Erdos23Certificate90H8CoreHost142Grams
import Erdos23Certificate90H8CoreHost143Pairs
import Erdos23Certificate90H8CoreHost143Grams
import Erdos23Certificate90H8CoreHost144Pairs
import Erdos23Certificate90H8CoreHost144Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked140 : score (matrix 8 0x4110713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host140 = matrix 8 0x4110713 :=
    Erdos23Certificate90H8.padded_eq 0x4110713 Erdos23Certificate90H8Core.padding140 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host140 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host140 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags140_2, Erdos23Certificate90H8Core.tagOK140_2, Erdos23Certificate90H8Core.tagLabel140_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host140 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags140_3, Erdos23Certificate90H8Core.tagOK140_3, Erdos23Certificate90H8Core.tagLabel140_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host140 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags140_4, Erdos23Certificate90H8Core.tagOK140_4, Erdos23Certificate90H8Core.tagLabel140_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host140 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags140_5, Erdos23Certificate90H8Core.tagOK140_5, Erdos23Certificate90H8Core.tagLabel140_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host140 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags140_6, Erdos23Certificate90H8Core.tagOK140_6, Erdos23Certificate90H8Core.tagLabel140_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host140 = -925585637315180160743424000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host140 tags4 tags5).trans Erdos23Certificate90H8Core.number140_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host140 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host140 Erdos23Certificate90H8Core.tags140_5 Erdos23Certificate90H8Core.tagOK140_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host140 tags5).trans (hs.trans Erdos23Certificate90H8Core.number140_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host140 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host140 tags6).trans Erdos23Certificate90H8Core.number140_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host140 = -31473152810899920986926320336384000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host140 tags6).trans Erdos23Certificate90H8Core.number140_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host140 = 565970762826040743734405065800192000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host140 tags6).trans Erdos23Certificate90H8Core.number140_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host140 = 258388185842974680514560000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host140 tags6).trans Erdos23Certificate90H8Core.number140_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host140 = -71236580397006511872000000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host140 tags6).trans Erdos23Certificate90H8Core.number140_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host140 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host140 tags6).trans Erdos23Certificate90H8Core.number140_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host140 = -92356795222745114951046926512128000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host140 tags6).trans Erdos23Certificate90H8Core.number140_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host140 = -39203495870131308725969812586173440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host140 Erdos23Certificate90H8Core.tags140_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host140 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number140_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host140 = -495271636517724183735270977308723200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host140 Erdos23Certificate90H8Core.tags140_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host140 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number140_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host140 = -10747743249634566253050374199705600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host140 Erdos23Certificate90H8Core.tags140_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host140 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number140_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host140 = 132743100439061171132202508639518720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host140 Erdos23Certificate90H8Core.tags140_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host140 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number140_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host140 = -36507874488915731669675905519441920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host140 Erdos23Certificate90H8Core.tags140_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host140 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number140_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host140 = 10571597474302725560460946315468800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host140 Erdos23Certificate90H8Core.tags140_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host140 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number140_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host140 = -93929317619050169888686073758126080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host140 Erdos23Certificate90H8Core.tags140_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host140 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number140_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host140 = 146520145585575418269123131269017600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host140 Erdos23Certificate90H8Core.tags140_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host140 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number140_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host140 = -68891934597589493128483226487667200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host140 Erdos23Certificate90H8Core.tags140_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host140 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number140_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host140 = 41531754618745161508246405420339200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host140 Erdos23Certificate90H8Core.tags140_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host140 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number140_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host140 = 230074544833503376027686819943219200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host140 Erdos23Certificate90H8Core.tags140_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host140 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number140_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host140 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host140 = 479141379058450225061259535203244800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost140
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host140 = -262697410223660146589204117349120 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host140).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked141 : score (matrix 8 0x4510713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host141 = matrix 8 0x4510713 :=
    Erdos23Certificate90H8.padded_eq 0x4510713 Erdos23Certificate90H8Core.padding141 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host141 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host141 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags141_2, Erdos23Certificate90H8Core.tagOK141_2, Erdos23Certificate90H8Core.tagLabel141_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host141 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags141_3, Erdos23Certificate90H8Core.tagOK141_3, Erdos23Certificate90H8Core.tagLabel141_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host141 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags141_4, Erdos23Certificate90H8Core.tagOK141_4, Erdos23Certificate90H8Core.tagLabel141_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host141 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags141_5, Erdos23Certificate90H8Core.tagOK141_5, Erdos23Certificate90H8Core.tagLabel141_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host141 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags141_6, Erdos23Certificate90H8Core.tagOK141_6, Erdos23Certificate90H8Core.tagLabel141_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host141 = -1564473414706568613080064000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host141 tags4 tags5).trans Erdos23Certificate90H8Core.number141_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host141 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host141 Erdos23Certificate90H8Core.tags141_5 Erdos23Certificate90H8Core.tagOK141_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host141 tags5).trans (hs.trans Erdos23Certificate90H8Core.number141_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host141 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host141 tags6).trans Erdos23Certificate90H8Core.number141_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host141 = 102676710218656652777725866588672000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host141 tags6).trans Erdos23Certificate90H8Core.number141_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host141 = 511992324869968088150009089480704000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host141 tags6).trans Erdos23Certificate90H8Core.number141_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host141 = 1239813836906539644488173812765696000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host141 tags6).trans Erdos23Certificate90H8Core.number141_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host141 = -1778594995217615310717185747676672000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host141 tags6).trans Erdos23Certificate90H8Core.number141_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host141 = -648944460306899676057600000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host141 tags6).trans Erdos23Certificate90H8Core.number141_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host141 = -5551825998382293611520000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host141 tags6).trans Erdos23Certificate90H8Core.number141_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host141 = 215171390963883671836337327923814400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host141 Erdos23Certificate90H8Core.tags141_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host141 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number141_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host141 = -1102051271511587496964959248245217280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host141 Erdos23Certificate90H8Core.tags141_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host141 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number141_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host141 = -52462743596736914105007150469939200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host141 Erdos23Certificate90H8Core.tags141_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host141 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number141_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host141 = 651649895180349784433283374648156160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host141 Erdos23Certificate90H8Core.tags141_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host141 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number141_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host141 = -249691549754999345403631045839759360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host141 Erdos23Certificate90H8Core.tags141_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host141 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number141_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host141 = -4360571519734164085114150830643200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host141 Erdos23Certificate90H8Core.tags141_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host141 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number141_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host141 = -317515861462353600358402649582284800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host141 Erdos23Certificate90H8Core.tags141_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host141 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number141_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host141 = 939662025519164088883472307118080000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host141 Erdos23Certificate90H8Core.tags141_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host141 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number141_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host141 = 24963611416211305698233606020085760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host141 Erdos23Certificate90H8Core.tags141_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host141 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number141_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host141 = 92416540606789217721889298993049600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host141 Erdos23Certificate90H8Core.tags141_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host141 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number141_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host141 = 476830195900654335810823722177331200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host141 Erdos23Certificate90H8Core.tags141_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host141 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number141_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host141 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host141 = 1468207385606016136006168361163091200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost141
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host141 = -262776886644488577367225765835520 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host141).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked142 : score (matrix 8 0x4910713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host142 = matrix 8 0x4910713 :=
    Erdos23Certificate90H8.padded_eq 0x4910713 Erdos23Certificate90H8Core.padding142 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host142 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host142 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags142_2, Erdos23Certificate90H8Core.tagOK142_2, Erdos23Certificate90H8Core.tagLabel142_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host142 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags142_3, Erdos23Certificate90H8Core.tagOK142_3, Erdos23Certificate90H8Core.tagLabel142_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host142 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags142_4, Erdos23Certificate90H8Core.tagOK142_4, Erdos23Certificate90H8Core.tagLabel142_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host142 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags142_5, Erdos23Certificate90H8Core.tagOK142_5, Erdos23Certificate90H8Core.tagLabel142_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host142 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags142_6, Erdos23Certificate90H8Core.tagOK142_6, Erdos23Certificate90H8Core.tagLabel142_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host142 = -2236303881183393919586304000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host142 tags4 tags5).trans Erdos23Certificate90H8Core.number142_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host142 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host142 Erdos23Certificate90H8Core.tags142_5 Erdos23Certificate90H8Core.tagOK142_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host142 tags5).trans (hs.trans Erdos23Certificate90H8Core.number142_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host142 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host142 tags6).trans Erdos23Certificate90H8Core.number142_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host142 = -78772134331970343942877122739200000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host142 tags6).trans Erdos23Certificate90H8Core.number142_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host142 = -91301214369978183352320000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host142 tags6).trans Erdos23Certificate90H8Core.number142_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host142 = -169249903390594768896000000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host142 tags6).trans Erdos23Certificate90H8Core.number142_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host142 = 715845191956109994240000000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host142 tags6).trans Erdos23Certificate90H8Core.number142_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host142 = 551261601838357564040251817582592000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host142 tags6).trans Erdos23Certificate90H8Core.number142_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host142 = -33354375146070626672640000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host142 tags6).trans Erdos23Certificate90H8Core.number142_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host142 = 68081624327030992594392986879846400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host142 Erdos23Certificate90H8Core.tags142_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host142 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number142_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host142 = -468630428810646097489288996145387520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host142 Erdos23Certificate90H8Core.tags142_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host142 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number142_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host142 = -11376316783819954847802040816435200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host142 Erdos23Certificate90H8Core.tags142_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host142 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number142_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host142 = -332221766780386542657630832783441920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host142 Erdos23Certificate90H8Core.tags142_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host142 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number142_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host142 = 74984508179046768764314105738383360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host142 Erdos23Certificate90H8Core.tags142_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host142 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number142_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host142 = -51834272528867068022077931115110400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host142 Erdos23Certificate90H8Core.tags142_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host142 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number142_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host142 = 97517899951525529997753676819415040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host142 Erdos23Certificate90H8Core.tags142_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host142 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number142_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host142 = -716387774365268805253190731161108480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host142 Erdos23Certificate90H8Core.tags142_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host142 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number142_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host142 = -39519654828526846986456833023810560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host142 Erdos23Certificate90H8Core.tags142_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host142 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number142_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host142 = 32311843924713618177666150353510400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host142 Erdos23Certificate90H8Core.tags142_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host142 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number142_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host142 = 316372104166162631217522899116032000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host142 Erdos23Certificate90H8Core.tags142_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host142 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number142_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host142 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host142 = 2372314240388229685505501224386182400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost142
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host142 = -262707788346373169185626908532480 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host142).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked143 : score (matrix 8 0x1b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host143 = matrix 8 0x1b13 :=
    Erdos23Certificate90H8.padded_eq 0x1b13 Erdos23Certificate90H8Core.padding143 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host143 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host143 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags143_2, Erdos23Certificate90H8Core.tagOK143_2, Erdos23Certificate90H8Core.tagLabel143_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host143 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags143_3, Erdos23Certificate90H8Core.tagOK143_3, Erdos23Certificate90H8Core.tagLabel143_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host143 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags143_4, Erdos23Certificate90H8Core.tagOK143_4, Erdos23Certificate90H8Core.tagLabel143_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host143 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags143_5, Erdos23Certificate90H8Core.tagOK143_5, Erdos23Certificate90H8Core.tagLabel143_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host143 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags143_6, Erdos23Certificate90H8Core.tagOK143_6, Erdos23Certificate90H8Core.tagLabel143_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host143 = 123475445160377205417984000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host143 tags4 tags5).trans Erdos23Certificate90H8Core.number143_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host143 = -34532721303380213760000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host143 Erdos23Certificate90H8Core.tags143_5 Erdos23Certificate90H8Core.tagOK143_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host143 tags5).trans (hs.trans Erdos23Certificate90H8Core.number143_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host143 = -1476635571860420303861760000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host143 tags6).trans Erdos23Certificate90H8Core.number143_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host143 = -1062435130483089775104000000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host143 tags6).trans Erdos23Certificate90H8Core.number143_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host143 = -863481707703579501250560000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host143 tags6).trans Erdos23Certificate90H8Core.number143_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host143 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host143 tags6).trans Erdos23Certificate90H8Core.number143_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host143 = -91139690189406415011840000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host143 tags6).trans Erdos23Certificate90H8Core.number143_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host143 = 40648124650503158046720000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host143 tags6).trans Erdos23Certificate90H8Core.number143_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host143 = -814032312721575966627840000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host143 tags6).trans Erdos23Certificate90H8Core.number143_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host143 = -533367482341652712377743747861094400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host143 Erdos23Certificate90H8Core.tags143_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host143 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number143_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host143 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host143 Erdos23Certificate90H8Core.tags143_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host143 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number143_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host143 = -43274151087766254891213411867033600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host143 Erdos23Certificate90H8Core.tags143_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host143 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number143_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host143 = 245234634206635488425566611118694400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host143 Erdos23Certificate90H8Core.tags143_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host143 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number143_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host143 = 56170118413726120422560333689651200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host143 Erdos23Certificate90H8Core.tags143_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host143 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number143_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host143 = -96787341260843488686014582896128000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host143 Erdos23Certificate90H8Core.tags143_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host143 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number143_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host143 = -53663377368427736181899855093268480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host143 Erdos23Certificate90H8Core.tags143_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host143 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number143_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host143 = 222195197852850888409244219261706240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host143 Erdos23Certificate90H8Core.tags143_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host143 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number143_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host143 = 128589310235838223393084261555384320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host143 Erdos23Certificate90H8Core.tags143_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host143 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number143_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host143 = 206223359066105591945781298796544000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host143 Erdos23Certificate90H8Core.tags143_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host143 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number143_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host143 = 454789084570134461618711671259136000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host143 Erdos23Certificate90H8Core.tags143_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host143 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number143_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host143 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host143 = 3591761239206509834957306665532774400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost143
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host143 = -262972957461395115912536503633920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host143).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked144 : score (matrix 8 0x8001b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host144 = matrix 8 0x8001b13 :=
    Erdos23Certificate90H8.padded_eq 0x8001b13 Erdos23Certificate90H8Core.padding144 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host144 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host144 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags144_2, Erdos23Certificate90H8Core.tagOK144_2, Erdos23Certificate90H8Core.tagLabel144_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host144 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags144_3, Erdos23Certificate90H8Core.tagOK144_3, Erdos23Certificate90H8Core.tagLabel144_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host144 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags144_4, Erdos23Certificate90H8Core.tagOK144_4, Erdos23Certificate90H8Core.tagLabel144_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host144 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags144_5, Erdos23Certificate90H8Core.tagOK144_5, Erdos23Certificate90H8Core.tagLabel144_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host144 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags144_6, Erdos23Certificate90H8Core.tagOK144_6, Erdos23Certificate90H8Core.tagLabel144_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host144 = -783066033028776739866624000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host144 tags4 tags5).trans Erdos23Certificate90H8Core.number144_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host144 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host144 Erdos23Certificate90H8Core.tags144_5 Erdos23Certificate90H8Core.tagOK144_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host144 tags5).trans (hs.trans Erdos23Certificate90H8Core.number144_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host144 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host144 tags6).trans Erdos23Certificate90H8Core.number144_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host144 = 858392857657218175125700025263104000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host144 tags6).trans Erdos23Certificate90H8Core.number144_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host144 = -217344237168501415526400000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host144 tags6).trans Erdos23Certificate90H8Core.number144_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host144 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host144 tags6).trans Erdos23Certificate90H8Core.number144_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host144 = 297066997938899233720924905858048000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host144 tags6).trans Erdos23Certificate90H8Core.number144_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host144 = 1506543077604313200291840000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host144 tags6).trans Erdos23Certificate90H8Core.number144_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host144 = -150365837887904371138560000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host144 tags6).trans Erdos23Certificate90H8Core.number144_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host144 = -586926814118124695897800639627223040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host144 Erdos23Certificate90H8Core.tags144_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host144 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number144_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host144 = -1290284943178648402945594294085099520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host144 Erdos23Certificate90H8Core.tags144_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host144 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number144_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host144 = -43274151087766254891213411867033600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host144 Erdos23Certificate90H8Core.tags144_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host144 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number144_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host144 = -142210836539317064681815958849617920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host144 Erdos23Certificate90H8Core.tags144_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host144 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number144_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host144 = -278576038732569354704215167379906560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host144 Erdos23Certificate90H8Core.tags144_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host144 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number144_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host144 = -96787341260843488686014582896128000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host144 Erdos23Certificate90H8Core.tags144_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host144 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number144_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host144 = -145196432680251219309256876404019200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host144 Erdos23Certificate90H8Core.tags144_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host144 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number144_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host144 = 372787035173838716083798740340838400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host144 Erdos23Certificate90H8Core.tags144_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host144 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number144_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host144 = -240530115020922179159524481299722240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host144 Erdos23Certificate90H8Core.tags144_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host144 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number144_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host144 = 92760451510727400096988555271884800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host144 Erdos23Certificate90H8Core.tags144_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host144 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number144_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host144 = -342455426531436708683087005414195200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host144 Erdos23Certificate90H8Core.tags144_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host144 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number144_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host144 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host144 = 1189204624251916730931386954131660800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost144
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host144 = -263163098148439239467236957409280 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host144).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
