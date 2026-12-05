import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost025Pairs
import Erdos23Certificate90H8CoreHost025Grams
import Erdos23Certificate90H8WideWindow015
import Erdos23Certificate90H8CoreHost026Pairs
import Erdos23Certificate90H8CoreHost026Grams
import Erdos23Certificate90H8CoreHost027Pairs
import Erdos23Certificate90H8CoreHost027Grams
import Erdos23Certificate90H8CoreHost028Pairs
import Erdos23Certificate90H8CoreHost028Grams
import Erdos23Certificate90H8CoreHost029Pairs
import Erdos23Certificate90H8CoreHost029Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked25 : score (matrix 8 0x1020861) < 0 := by
  have padded : Erdos23Certificate90H8Core.host25 = matrix 8 0x1020861 :=
    Erdos23Certificate90H8.padded_eq 0x1020861 Erdos23Certificate90H8Core.padding25 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host25 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host25 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags25_2, Erdos23Certificate90H8Core.tagOK25_2, Erdos23Certificate90H8Core.tagLabel25_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host25 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags25_3, Erdos23Certificate90H8Core.tagOK25_3, Erdos23Certificate90H8Core.tagLabel25_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host25 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags25_4, Erdos23Certificate90H8Core.tagOK25_4, Erdos23Certificate90H8Core.tagLabel25_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host25 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags25_5, Erdos23Certificate90H8Core.tagOK25_5, Erdos23Certificate90H8Core.tagLabel25_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host25 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags25_6, Erdos23Certificate90H8Core.tagOK25_6, Erdos23Certificate90H8Core.tagLabel25_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host25 = -764898451558673406492672000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host25 tags4 tags5).trans Erdos23Certificate90H8Core.number25_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host25 = 0 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host25 tags5).trans Erdos23Certificate90H8Core.number25_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host25 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host25 tags6).trans Erdos23Certificate90H8Core.number25_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host25 = -2184150933124394445066240000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host25 tags6).trans Erdos23Certificate90H8Core.number25_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host25 = 1831481824163445940916515922952192000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host25 tags6).trans Erdos23Certificate90H8Core.number25_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host25 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host25 tags6).trans Erdos23Certificate90H8Core.number25_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host25 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host25 tags6).trans Erdos23Certificate90H8Core.number25_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host25 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host25 tags6).trans Erdos23Certificate90H8Core.number25_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host25 = -193468681113935316273242505216000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host25 tags6).trans Erdos23Certificate90H8Core.number25_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host25 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host25 symm tags4).trans Erdos23Certificate90H8Core.number25_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host25 = 169829441881233152479043979972280320 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host25 symm tags4).trans Erdos23Certificate90H8Core.number25_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host25 = -28722556387454208104888297599795200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host25 Erdos23Certificate90H8Core.tags25_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host25 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number25_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host25 = 1224215355143328181789242344718827520 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host25 symm tags4).trans Erdos23Certificate90H8Core.number25_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host25 = 0 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host25 symm tags4).trans Erdos23Certificate90H8Core.number25_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host25 = 30123146399688994624648108889702400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host25 Erdos23Certificate90H8Core.tags25_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host25 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number25_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host25 = 69509999345239312271686238809743360 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host25 symm tags4).trans Erdos23Certificate90H8Core.number25_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host25 = 672398389066494256389490070115164160 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host25 symm tags4).trans Erdos23Certificate90H8Core.number25_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host25 = 40741566779050043230287006432829440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host25 Erdos23Certificate90H8Core.tags25_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host25 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number25_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host25 = -228173704168306403155293182606745600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host25 Erdos23Certificate90H8Core.tags25_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host25 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number25_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host25 = 195745380731544517216073793286963200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host25 Erdos23Certificate90H8Core.tags25_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host25 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number25_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host25 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host25 = -1028169533501589853402409019118233600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost25
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host25 = -263543911507852620788276652288000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host25).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked26 : score (matrix 8 0x2020861) < 0 := by
  have padded : Erdos23Certificate90H8Core.host26 = matrix 8 0x2020861 :=
    Erdos23Certificate90H8.padded_eq 0x2020861 Erdos23Certificate90H8Core.padding26 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host26 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host26 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags26_2, Erdos23Certificate90H8Core.tagOK26_2, Erdos23Certificate90H8Core.tagLabel26_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host26 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags26_3, Erdos23Certificate90H8Core.tagOK26_3, Erdos23Certificate90H8Core.tagLabel26_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host26 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags26_4, Erdos23Certificate90H8Core.tagOK26_4, Erdos23Certificate90H8Core.tagLabel26_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host26 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags26_5, Erdos23Certificate90H8Core.tagOK26_5, Erdos23Certificate90H8Core.tagLabel26_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host26 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags26_6, Erdos23Certificate90H8Core.tagOK26_6, Erdos23Certificate90H8Core.tagLabel26_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host26 = -1630107367137095686963200000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host26 tags4 tags5).trans Erdos23Certificate90H8Core.number26_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host26 = 64748852443837900800000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host26 tags5).trans Erdos23Certificate90H8Core.number26_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host26 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host26 tags6).trans Erdos23Certificate90H8Core.number26_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host26 = 2911038821402213261168640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host26 tags6).trans Erdos23Certificate90H8Core.number26_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host26 = 2607508400348162175783051015945216000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host26 tags6).trans Erdos23Certificate90H8Core.number26_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host26 = -1485695028344785007831400280743936000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host26 tags6).trans Erdos23Certificate90H8Core.number26_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host26 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host26 tags6).trans Erdos23Certificate90H8Core.number26_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host26 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host26 tags6).trans Erdos23Certificate90H8Core.number26_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host26 = -927698718999852867480492922343424000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host26 tags6).trans Erdos23Certificate90H8Core.number26_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host26 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host26 symm tags4).trans Erdos23Certificate90H8Core.number26_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host26 = -561896180373675497699480842472509440 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host26 symm tags4).trans Erdos23Certificate90H8Core.number26_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host26 = -31050899432667437981380774074777600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host26 Erdos23Certificate90H8Core.tags26_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host26 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number26_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host26 = -74643818199646854765524857468784640 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host26 symm tags4).trans Erdos23Certificate90H8Core.number26_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host26 = 0 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host26 symm tags4).trans Erdos23Certificate90H8Core.number26_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host26 = -57123014238778058457471866573107200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host26 Erdos23Certificate90H8Core.tags26_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host26 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number26_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host26 = -1561529195557305662729914540356648960 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host26 symm tags4).trans Erdos23Certificate90H8Core.number26_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host26 = 113988103308657658721536283795742720 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host26 symm tags4).trans Erdos23Certificate90H8Core.number26_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host26 = 48422838478195925310903344624394240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host26 Erdos23Certificate90H8Core.tags26_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host26 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number26_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host26 = -78337845646204343447303546996736000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host26 Erdos23Certificate90H8Core.tags26_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host26 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number26_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host26 = 68824298987722819348445628658483200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host26 Erdos23Certificate90H8Core.tags26_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host26 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number26_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host26 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host26 = 593287740131717827074784667332032000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost26
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host26 = -263012829503849148808690674055680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host26).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked27 : score (matrix 8 0x80861) < 0 := by
  have padded : Erdos23Certificate90H8Core.host27 = matrix 8 0x80861 :=
    Erdos23Certificate90H8.padded_eq 0x80861 Erdos23Certificate90H8Core.padding27 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host27 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host27 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags27_2, Erdos23Certificate90H8Core.tagOK27_2, Erdos23Certificate90H8Core.tagLabel27_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host27 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags27_3, Erdos23Certificate90H8Core.tagOK27_3, Erdos23Certificate90H8Core.tagLabel27_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host27 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags27_4, Erdos23Certificate90H8Core.tagOK27_4, Erdos23Certificate90H8Core.tagLabel27_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host27 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags27_5, Erdos23Certificate90H8Core.tagOK27_5, Erdos23Certificate90H8Core.tagLabel27_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host27 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags27_6, Erdos23Certificate90H8Core.tagOK27_6, Erdos23Certificate90H8Core.tagLabel27_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host27 = -1417111456538853297395712000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host27 tags4 tags5).trans Erdos23Certificate90H8Core.number27_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host27 = 146764065539365908480000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host27 tags5).trans Erdos23Certificate90H8Core.number27_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host27 = -1660502842597005725767680000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host27 tags6).trans Erdos23Certificate90H8Core.number27_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host27 = 8426402773949356170670080000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host27 tags6).trans Erdos23Certificate90H8Core.number27_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host27 = 1105732858565786515384320000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host27 tags6).trans Erdos23Certificate90H8Core.number27_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host27 = -827020538314343620900478746905600000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host27 tags6).trans Erdos23Certificate90H8Core.number27_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host27 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host27 tags6).trans Erdos23Certificate90H8Core.number27_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host27 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host27 tags6).trans Erdos23Certificate90H8Core.number27_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host27 = -788007849518290216273920000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host27 tags6).trans Erdos23Certificate90H8Core.number27_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host27 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host27 symm tags4).trans Erdos23Certificate90H8Core.number27_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host27 = -487451428078067199750443506268590080 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host27 symm tags4).trans Erdos23Certificate90H8Core.number27_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host27 = -37220309235421423145484623747481600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host27 Erdos23Certificate90H8Core.tags27_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host27 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number27_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host27 = -1835510799721702609389860831874539520 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host27 symm tags4).trans Erdos23Certificate90H8Core.number27_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host27 = 0 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host27 symm tags4).trans Erdos23Certificate90H8Core.number27_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host27 = -57123014238778058457471866573107200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host27 Erdos23Certificate90H8Core.tags27_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host27 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number27_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host27 = -2165984201075809731856011206959472640 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host27 symm tags4).trans Erdos23Certificate90H8Core.number27_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host27 = -60746234101560925195506798962810880 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host27 symm tags4).trans Erdos23Certificate90H8Core.number27_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host27 = -125462069741752133500271028945960960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host27 Erdos23Certificate90H8Core.tags27_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host27 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number27_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host27 = 70740163458447149313190161157478400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host27 Erdos23Certificate90H8Core.tags27_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host27 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number27_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host27 = -262614590294428252142674698269491200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host27 Erdos23Certificate90H8Core.tags27_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host27 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number27_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host27 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host27 = -25147745883775214154634726948262400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost27
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host27 = -263217826832664082559874297838080 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host27).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked28 : score (matrix 8 0x4080861) < 0 := by
  have padded : Erdos23Certificate90H8Core.host28 = matrix 8 0x4080861 :=
    Erdos23Certificate90H8.padded_eq 0x4080861 Erdos23Certificate90H8Core.padding28 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host28 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host28 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags28_2, Erdos23Certificate90H8Core.tagOK28_2, Erdos23Certificate90H8Core.tagLabel28_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host28 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags28_3, Erdos23Certificate90H8Core.tagOK28_3, Erdos23Certificate90H8Core.tagLabel28_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host28 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags28_4, Erdos23Certificate90H8Core.tagOK28_4, Erdos23Certificate90H8Core.tagLabel28_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host28 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags28_5, Erdos23Certificate90H8Core.tagOK28_5, Erdos23Certificate90H8Core.tagLabel28_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host28 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags28_6, Erdos23Certificate90H8Core.tagOK28_6, Erdos23Certificate90H8Core.tagLabel28_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host28 = -1361198644248797425741824000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host28 tags4 tags5).trans Erdos23Certificate90H8Core.number28_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host28 = 0 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host28 tags5).trans Erdos23Certificate90H8Core.number28_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host28 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host28 tags6).trans Erdos23Certificate90H8Core.number28_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host28 = 1463555341989705036441600000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host28 tags6).trans Erdos23Certificate90H8Core.number28_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host28 = 1589389755997226095503360000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host28 tags6).trans Erdos23Certificate90H8Core.number28_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host28 = 75364189579684465760368412467200000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host28 tags6).trans Erdos23Certificate90H8Core.number28_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host28 = 347105511066814146662400000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host28 tags6).trans Erdos23Certificate90H8Core.number28_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host28 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host28 tags6).trans Erdos23Certificate90H8Core.number28_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host28 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host28 tags6).trans Erdos23Certificate90H8Core.number28_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host28 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host28 symm tags4).trans Erdos23Certificate90H8Core.number28_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host28 = 1001635479962433435774787367764193280 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host28 symm tags4).trans Erdos23Certificate90H8Core.number28_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host28 = -60142739959913655011086753372569600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host28 Erdos23Certificate90H8Core.tags28_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host28 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number28_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host28 = -730293147165024157525804652759654400 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host28 symm tags4).trans Erdos23Certificate90H8Core.number28_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host28 = 0 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host28 symm tags4).trans Erdos23Certificate90H8Core.number28_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host28 = -73166785219214853812377220824473600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host28 Erdos23Certificate90H8Core.tags28_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host28 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number28_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host28 = -1368997615157525213264322279827558400 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host28 symm tags4).trans Erdos23Certificate90H8Core.number28_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host28 = -245215976967976274852119294676152320 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host28 symm tags4).trans Erdos23Certificate90H8Core.number28_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host28 = 259954915302714721250475465194588160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host28 Erdos23Certificate90H8Core.tags28_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host28 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number28_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host28 = -137321977047401812145739751986278400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host28 Erdos23Certificate90H8Core.tags28_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host28 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number28_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host28 = -258116225786064053709499107547545600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host28 Erdos23Certificate90H8Core.tags28_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host28 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number28_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host28 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host28 = -502815677774347342242221888599603200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost28
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host28 = -263595427686886912003704167854080 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host28).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked29 : score (matrix 8 0x1061) < 0 := by
  have padded : Erdos23Certificate90H8Core.host29 = matrix 8 0x1061 :=
    Erdos23Certificate90H8.padded_eq 0x1061 Erdos23Certificate90H8Core.padding29 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host29 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host29 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags29_2, Erdos23Certificate90H8Core.tagOK29_2, Erdos23Certificate90H8Core.tagLabel29_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host29 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags29_3, Erdos23Certificate90H8Core.tagOK29_3, Erdos23Certificate90H8Core.tagLabel29_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host29 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags29_4, Erdos23Certificate90H8Core.tagOK29_4, Erdos23Certificate90H8Core.tagLabel29_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host29 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags29_5, Erdos23Certificate90H8Core.tagOK29_5, Erdos23Certificate90H8Core.tagLabel29_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host29 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags29_6, Erdos23Certificate90H8Core.tagOK29_6, Erdos23Certificate90H8Core.tagLabel29_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host29 = -1708530056512685810933760000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host29 tags4 tags5).trans Erdos23Certificate90H8Core.number29_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host29 = 362593573685492244480000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host29 tags5).trans Erdos23Certificate90H8Core.number29_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host29 = -5235960055719013565091840000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host29 tags6).trans Erdos23Certificate90H8Core.number29_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host29 = 47706845540640310886400000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host29 tags6).trans Erdos23Certificate90H8Core.number29_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host29 = 476323058415208437367321943356416000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host29 tags6).trans Erdos23Certificate90H8Core.number29_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host29 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host29 tags6).trans Erdos23Certificate90H8Core.number29_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host29 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host29 tags6).trans Erdos23Certificate90H8Core.number29_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host29 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host29 tags6).trans Erdos23Certificate90H8Core.number29_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host29 = 5922134797204798995271680000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host29 tags6).trans Erdos23Certificate90H8Core.number29_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host29 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host29 symm tags4).trans Erdos23Certificate90H8Core.number29_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host29 = -504016976314373576594722215384637440 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host29 symm tags4).trans Erdos23Certificate90H8Core.number29_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host29 = 12338819605507970328207699345408000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host29 Erdos23Certificate90H8Core.tags29_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host29 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number29_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host29 = 1652482394601254655022306246345113600 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host29 symm tags4).trans Erdos23Certificate90H8Core.number29_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host29 = 0 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host29 symm tags4).trans Erdos23Certificate90H8Core.number29_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host29 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host29 Erdos23Certificate90H8Core.tags29_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host29 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number29_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host29 = 1617212311329986569097677075528581120 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host29 symm tags4).trans Erdos23Certificate90H8Core.number29_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host29 = 0 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host29 symm tags4).trans Erdos23Certificate90H8Core.number29_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host29 = 351378634931573477312565363010867200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host29 Erdos23Certificate90H8Core.tags29_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host29 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number29_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host29 = 22683582093370071785625886091673600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host29 Erdos23Certificate90H8Core.tags29_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host29 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number29_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host29 = -165037349642624549528551661489356800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host29 Erdos23Certificate90H8Core.tags29_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host29 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number29_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host29 = -2875643617272757692641280000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host29 = 24070726910383003962247737896064000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost29
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host29 = -263311143239459276121925299870720 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host29).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
