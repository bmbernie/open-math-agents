import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreBoost51Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreBoost49Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreBoost47Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreBoost41Proof
import Erdos23Certificate90H8CoreBoost38Proof
import Erdos23Certificate90H8CoreHost280Pairs
import Erdos23Certificate90H8CoreHost280Grams
import Erdos23Certificate90H8WideWindow270
import Erdos23Certificate90H8CoreHost281Pairs
import Erdos23Certificate90H8CoreHost281Grams
import Erdos23Certificate90H8CoreHost282Pairs
import Erdos23Certificate90H8CoreHost282Grams
import Erdos23Certificate90H8CoreHost283Pairs
import Erdos23Certificate90H8CoreHost283Grams
import Erdos23Certificate90H8CoreHost284Pairs
import Erdos23Certificate90H8CoreHost284Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked280 : score (matrix 8 0x1234873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host280 = matrix 8 0x1234873 :=
    Erdos23Certificate90H8.padded_eq 0x1234873 Erdos23Certificate90H8Core.padding280 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host280 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host280 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags280_2, Erdos23Certificate90H8Core.tagOK280_2, Erdos23Certificate90H8Core.tagLabel280_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host280 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags280_3, Erdos23Certificate90H8Core.tagOK280_3, Erdos23Certificate90H8Core.tagLabel280_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host280 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags280_4, Erdos23Certificate90H8Core.tagOK280_4, Erdos23Certificate90H8Core.tagLabel280_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host280 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags280_5, Erdos23Certificate90H8Core.tagOK280_5, Erdos23Certificate90H8Core.tagLabel280_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host280 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags280_6, Erdos23Certificate90H8Core.tagOK280_6, Erdos23Certificate90H8Core.tagLabel280_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host280 = -1109397630027914900563968000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host280 tags4 tags5).trans Erdos23Certificate90H8Core.number280_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host280 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host280 Erdos23Certificate90H8Core.tags280_5 Erdos23Certificate90H8Core.tagOK280_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host280 tags5).trans (hs.trans Erdos23Certificate90H8Core.number280_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host280 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host280 tags6).trans Erdos23Certificate90H8Core.number280_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host280 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host280 tags6).trans Erdos23Certificate90H8Core.number280_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host280 = 111398883922150531660800000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host280 tags6).trans Erdos23Certificate90H8Core.number280_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host280 = -896992770470789221447680000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host280 tags6).trans Erdos23Certificate90H8Core.number280_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host280 = 2384359098413128145971200000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host280 tags6).trans Erdos23Certificate90H8Core.number280_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host280 = 2377405887708692286179328433563648000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host280 tags6).trans Erdos23Certificate90H8Core.number280_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host280 = 4801468032551769168820610451456000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host280 tags6).trans Erdos23Certificate90H8Core.number280_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host280 = -652641214779333554290342453449123840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host280 Erdos23Certificate90H8Core.tags280_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host280 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number280_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host280 = 337760493035956365545717493065011200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host280 Erdos23Certificate90H8Core.tags280_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host280 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number280_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host280 = -82459350269780605040111455833292800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host280 symm Erdos23Certificate90H8Core.tags280_2 Erdos23Certificate90H8Core.tagOK280_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host280 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number280_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host280 = -47289828656653702364031737065758720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host280 Erdos23Certificate90H8Core.tags280_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host280 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number280_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host280 = -571900415873505409646737783706664960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host280 Erdos23Certificate90H8Core.tags280_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host280 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number280_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host280 = -273754525171547765576206316649369600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host280 symm Erdos23Certificate90H8Core.tags280_3 Erdos23Certificate90H8Core.tagOK280_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host280 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number280_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host280 = 112369563835148592360988736366039040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host280 Erdos23Certificate90H8Core.tags280_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host280 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number280_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host280 = -155422636850918160153235009134120960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host280 Erdos23Certificate90H8Core.tags280_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host280 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number280_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host280 = -2524241215727222553746591202216960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host280 Erdos23Certificate90H8Core.tags280_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host280 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number280_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host280 = 118400566137073561704008634450739200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host280 symm Erdos23Certificate90H8Core.tags280_3 Erdos23Certificate90H8Core.tagOK280_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host280 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number280_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host280 = -352056501775267121474208574105190400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host280 symm Erdos23Certificate90H8Core.tags280_3 Erdos23Certificate90H8Core.tagOK280_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host280 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number280_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host280 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host280 = -1302319559488486760363526228933580800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost280
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host280 = -262713495223170882930242182425600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host280).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked281 : score (matrix 8 0x2034873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host281 = matrix 8 0x2034873 :=
    Erdos23Certificate90H8.padded_eq 0x2034873 Erdos23Certificate90H8Core.padding281 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host281 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host281 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags281_2, Erdos23Certificate90H8Core.tagOK281_2, Erdos23Certificate90H8Core.tagLabel281_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host281 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags281_3, Erdos23Certificate90H8Core.tagOK281_3, Erdos23Certificate90H8Core.tagLabel281_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host281 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags281_4, Erdos23Certificate90H8Core.tagOK281_4, Erdos23Certificate90H8Core.tagLabel281_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host281 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags281_5, Erdos23Certificate90H8Core.tagOK281_5, Erdos23Certificate90H8Core.tagLabel281_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host281 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags281_6, Erdos23Certificate90H8Core.tagOK281_6, Erdos23Certificate90H8Core.tagLabel281_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host281 = -1409843252050896197348352000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host281 tags4 tags5).trans Erdos23Certificate90H8Core.number281_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host281 = 30216131140457687040000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host281 Erdos23Certificate90H8Core.tags281_5 Erdos23Certificate90H8Core.tagOK281_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host281 tags5).trans (hs.trans Erdos23Certificate90H8Core.number281_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host281 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host281 tags6).trans Erdos23Certificate90H8Core.number281_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host281 = 91973184337385682186240000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host281 tags6).trans Erdos23Certificate90H8Core.number281_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host281 = 609584012072999849628183491398656000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host281 tags6).trans Erdos23Certificate90H8Core.number281_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host281 = 1642837624007587978680808897430016000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host281 tags6).trans Erdos23Certificate90H8Core.number281_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host281 = 1145736323903205295591503389078016000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host281 tags6).trans Erdos23Certificate90H8Core.number281_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host281 = -462950332355819683482571217166336000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host281 tags6).trans Erdos23Certificate90H8Core.number281_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host281 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host281 tags6).trans Erdos23Certificate90H8Core.number281_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host281 = 239566685486682976897097523599677440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host281 Erdos23Certificate90H8Core.tags281_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host281 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number281_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host281 = 354636821359411643383590214104145920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host281 Erdos23Certificate90H8Core.tags281_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host281 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number281_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host281 = 34811559969860350599490356048691200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host281 symm Erdos23Certificate90H8Core.tags281_2 Erdos23Certificate90H8Core.tagOK281_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host281 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number281_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host281 = -421474133714538894866598461501583360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host281 Erdos23Certificate90H8Core.tags281_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host281 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number281_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host281 = -421733297544999551882327000082186240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host281 Erdos23Certificate90H8Core.tags281_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host281 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number281_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host281 = 23305164244941687632973944625715200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host281 symm Erdos23Certificate90H8Core.tags281_3 Erdos23Certificate90H8Core.tagOK281_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host281 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number281_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host281 = -33174324549578728149327818707968000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host281 Erdos23Certificate90H8Core.tags281_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host281 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number281_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host281 = -191604782542325608037403672280657920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host281 Erdos23Certificate90H8Core.tags281_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host281 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number281_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host281 = -28121346090167362481966167509196800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host281 Erdos23Certificate90H8Core.tags281_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host281 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number281_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host281 = -128216113961094762610587004709222400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host281 symm Erdos23Certificate90H8Core.tags281_3 Erdos23Certificate90H8Core.tagOK281_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host281 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number281_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host281 = -79977945525317873219408806202572800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host281 symm Erdos23Certificate90H8Core.tags281_3 Erdos23Certificate90H8Core.tagOK281_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host281 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number281_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host281 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host281 = -995834730340480250920688364676608000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost281
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host281 = -262752152685761359342696551413760 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host281).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked282 : score (matrix 8 0x2434873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host282 = matrix 8 0x2434873 :=
    Erdos23Certificate90H8.padded_eq 0x2434873 Erdos23Certificate90H8Core.padding282 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host282 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host282 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags282_2, Erdos23Certificate90H8Core.tagOK282_2, Erdos23Certificate90H8Core.tagLabel282_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host282 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags282_3, Erdos23Certificate90H8Core.tagOK282_3, Erdos23Certificate90H8Core.tagLabel282_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host282 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags282_4, Erdos23Certificate90H8Core.tagOK282_4, Erdos23Certificate90H8Core.tagLabel282_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host282 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags282_5, Erdos23Certificate90H8Core.tagOK282_5, Erdos23Certificate90H8Core.tagLabel282_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host282 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags282_6, Erdos23Certificate90H8Core.tagOK282_6, Erdos23Certificate90H8Core.tagLabel282_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host282 = -1528392438258659180089344000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host282 tags4 tags5).trans Erdos23Certificate90H8Core.number282_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host282 = 21582950814612633600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host282 Erdos23Certificate90H8Core.tags282_5 Erdos23Certificate90H8Core.tagOK282_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host282 tags5).trans (hs.trans Erdos23Certificate90H8Core.number282_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host282 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host282 tags6).trans Erdos23Certificate90H8Core.number282_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host282 = 216288079093894846832640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host282 tags6).trans Erdos23Certificate90H8Core.number282_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host282 = 679377903784804967869471264077312000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host282 tags6).trans Erdos23Certificate90H8Core.number282_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host282 = 4548989614745017521192960000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host282 tags6).trans Erdos23Certificate90H8Core.number282_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host282 = -171691815569371755356160000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host282 tags6).trans Erdos23Certificate90H8Core.number282_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host282 = -367658816974096444934974068621312000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host282 tags6).trans Erdos23Certificate90H8Core.number282_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host282 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host282 tags6).trans Erdos23Certificate90H8Core.number282_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host282 = -116798778797483077534263678493593600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host282 Erdos23Certificate90H8Core.tags282_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host282 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number282_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host282 = -920830745716446510644416338020843520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host282 Erdos23Certificate90H8Core.tags282_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host282 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number282_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host282 = -9394344661692520214197243173273600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host282 symm Erdos23Certificate90H8Core.tags282_2 Erdos23Certificate90H8Core.tagOK282_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host282 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number282_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host282 = -194061301806684252976608149532426240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host282 Erdos23Certificate90H8Core.tags282_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host282 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number282_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host282 = -333043009011178826759253979738521600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host282 Erdos23Certificate90H8Core.tags282_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host282 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number282_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host282 = 643249049367830027411073210157670400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host282 symm Erdos23Certificate90H8Core.tags282_3 Erdos23Certificate90H8Core.tagOK282_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host282 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number282_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host282 = -933681734063947644552864973500088320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host282 Erdos23Certificate90H8Core.tags282_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host282 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number282_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host282 = -2363362501329979724816722434563850240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host282 Erdos23Certificate90H8Core.tags282_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host282 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number282_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host282 = -45303444491763244353892481232384000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host282 Erdos23Certificate90H8Core.tags282_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host282 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number282_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host282 = 482191683436142515551869853815808000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host282 symm Erdos23Certificate90H8Core.tags282_3 Erdos23Certificate90H8Core.tagOK282_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host282 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number282_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host282 = -46725535066648278691472124896870400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host282 symm Erdos23Certificate90H8Core.tags282_3 Erdos23Certificate90H8Core.tagOK282_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host282 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number282_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host282 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host282 = 439002346087774154251136028790886400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost282
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host282 = -262838417874794215019114931486720 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host282).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked283 : score (matrix 8 0x2834873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host283 = matrix 8 0x2834873 :=
    Erdos23Certificate90H8.padded_eq 0x2834873 Erdos23Certificate90H8Core.padding283 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host283 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host283 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags283_2, Erdos23Certificate90H8Core.tagOK283_2, Erdos23Certificate90H8Core.tagLabel283_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host283 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags283_3, Erdos23Certificate90H8Core.tagOK283_3, Erdos23Certificate90H8Core.tagLabel283_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host283 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags283_4, Erdos23Certificate90H8Core.tagOK283_4, Erdos23Certificate90H8Core.tagLabel283_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host283 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags283_5, Erdos23Certificate90H8Core.tagOK283_5, Erdos23Certificate90H8Core.tagLabel283_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host283 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags283_6, Erdos23Certificate90H8Core.tagOK283_6, Erdos23Certificate90H8Core.tagLabel283_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host283 = -1721093643977837449807872000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host283 tags4 tags5).trans Erdos23Certificate90H8Core.number283_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host283 = 21582950814612633600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host283 Erdos23Certificate90H8Core.tags283_5 Erdos23Certificate90H8Core.tagOK283_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host283 tags5).trans (hs.trans Erdos23Certificate90H8Core.number283_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host283 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host283 tags6).trans Erdos23Certificate90H8Core.number283_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host283 = -13095385675787987066880000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host283 tags6).trans Erdos23Certificate90H8Core.number283_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host283 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host283 tags6).trans Erdos23Certificate90H8Core.number283_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host283 = 1876694420590996786053120000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host283 tags6).trans Erdos23Certificate90H8Core.number283_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host283 = 57071545932776932085760000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host283 tags6).trans Erdos23Certificate90H8Core.number283_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host283 = -827434778653468307394980337475584000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host283 tags6).trans Erdos23Certificate90H8Core.number283_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host283 = -201411561693445363814400000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host283 tags6).trans Erdos23Certificate90H8Core.number283_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host283 = -10760110865923967093413650679142400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host283 Erdos23Certificate90H8Core.tags283_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host283 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number283_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host283 = 460461559960439263642360954205306880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host283 Erdos23Certificate90H8Core.tags283_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host283 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number283_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host283 = -850320034386871857972460506316800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host283 symm Erdos23Certificate90H8Core.tags283_2 Erdos23Certificate90H8Core.tagOK283_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host283 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number283_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host283 = -752117706787533950137980714822696960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host283 Erdos23Certificate90H8Core.tags283_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host283 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number283_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host283 = -263001927483047677135706335314862080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host283 Erdos23Certificate90H8Core.tags283_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host283 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number283_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host283 = -301243597389321184347469936918732800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host283 symm Erdos23Certificate90H8Core.tags283_3 Erdos23Certificate90H8Core.tagOK283_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host283 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number283_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host283 = 109225171409655285364374020233912320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host283 Erdos23Certificate90H8Core.tags283_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host283 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number283_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host283 = 1173145075907925548787354477157294080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host283 Erdos23Certificate90H8Core.tags283_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host283 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number283_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host283 = 35757290023899180271536033549834240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host283 Erdos23Certificate90H8Core.tags283_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host283 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number283_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host283 = 263209647649794877481188255150233600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host283 symm Erdos23Certificate90H8Core.tags283_3 Erdos23Certificate90H8Core.tagOK283_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host283 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number283_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host283 = -66360624908173646046120508214476800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host283 symm Erdos23Certificate90H8Core.tags283_3 Erdos23Certificate90H8Core.tagOK283_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host283 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number283_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host283 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host283 = 159959259243104402110585490051040000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost283
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host283 = -262735935721495306516713584190720 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host283).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked284 : score (matrix 8 0x4034873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host284 = matrix 8 0x4034873 :=
    Erdos23Certificate90H8.padded_eq 0x4034873 Erdos23Certificate90H8Core.padding284 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host284 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host284 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags284_2, Erdos23Certificate90H8Core.tagOK284_2, Erdos23Certificate90H8Core.tagLabel284_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host284 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags284_3, Erdos23Certificate90H8Core.tagOK284_3, Erdos23Certificate90H8Core.tagLabel284_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host284 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags284_4, Erdos23Certificate90H8Core.tagOK284_4, Erdos23Certificate90H8Core.tagLabel284_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host284 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags284_5, Erdos23Certificate90H8Core.tagOK284_5, Erdos23Certificate90H8Core.tagLabel284_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host284 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags284_6, Erdos23Certificate90H8Core.tagOK284_6, Erdos23Certificate90H8Core.tagLabel284_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host284 = 318362815061691789312000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host284 tags4 tags5).trans Erdos23Certificate90H8Core.number284_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host284 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host284 Erdos23Certificate90H8Core.tags284_5 Erdos23Certificate90H8Core.tagOK284_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host284 tags5).trans (hs.trans Erdos23Certificate90H8Core.number284_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host284 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host284 tags6).trans Erdos23Certificate90H8Core.number284_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host284 = 253720864574114324443347917412864000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host284 tags6).trans Erdos23Certificate90H8Core.number284_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host284 = 534719899393163438959935121314816000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host284 tags6).trans Erdos23Certificate90H8Core.number284_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host284 = 516219151580075969730433050803712000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host284 tags6).trans Erdos23Certificate90H8Core.number284_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host284 = 551224140309862752015360000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host284 tags6).trans Erdos23Certificate90H8Core.number284_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host284 = 1169269340123594126921605775106048000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host284 tags6).trans Erdos23Certificate90H8Core.number284_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host284 = 172871429875695048960000000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host284 tags6).trans Erdos23Certificate90H8Core.number284_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host284 = 1005827262975230067342057697817518080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host284 Erdos23Certificate90H8Core.tags284_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host284 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number284_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host284 = -1380071042344131601109871726653644800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host284 Erdos23Certificate90H8Core.tags284_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host284 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number284_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host284 = 22621797660599025626138242041446400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host284 symm Erdos23Certificate90H8Core.tags284_2 Erdos23Certificate90H8Core.tagOK284_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host284 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number284_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host284 = -373792485809927714101201618174771200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host284 Erdos23Certificate90H8Core.tags284_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host284 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number284_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host284 = 343761296429995670257334252009195520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host284 Erdos23Certificate90H8Core.tags284_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host284 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number284_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host284 = 2300315667639606972103340396851200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host284 symm Erdos23Certificate90H8Core.tags284_3 Erdos23Certificate90H8Core.tagOK284_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host284 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number284_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host284 = 100536176301426331831490050021662720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host284 Erdos23Certificate90H8Core.tags284_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host284 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number284_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host284 = -528271418902061086402997112747909120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host284 Erdos23Certificate90H8Core.tags284_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host284 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number284_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host284 = 71261283577335950170719527974410240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host284 Erdos23Certificate90H8Core.tags284_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host284 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number284_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host284 = -57415645204885972330717352609894400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host284 symm Erdos23Certificate90H8Core.tags284_3 Erdos23Certificate90H8Core.tagOK284_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host284 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number284_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host284 = -612609341482646855130264916996915200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host284 symm Erdos23Certificate90H8Core.tags284_3 Erdos23Certificate90H8Core.tagOK284_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host284 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number284_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host284 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host284 = -1792754066363770828104994858800441600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost284
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host284 = -262678823630052160210611085052160 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host284).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
