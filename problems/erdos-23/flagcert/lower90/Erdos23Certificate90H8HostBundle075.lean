import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost075Pairs
import Erdos23Certificate90H8CoreHost075Grams
import Erdos23Certificate90H8WideWindow075
import Erdos23Certificate90H8CoreHost076Pairs
import Erdos23Certificate90H8CoreHost076Grams
import Erdos23Certificate90H8CoreHost077Pairs
import Erdos23Certificate90H8CoreHost077Grams
import Erdos23Certificate90H8CoreHost078Pairs
import Erdos23Certificate90H8CoreHost078Grams
import Erdos23Certificate90H8CoreHost079Pairs
import Erdos23Certificate90H8CoreHost079Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked75 : score (matrix 8 0x4082113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host75 = matrix 8 0x4082113 :=
    Erdos23Certificate90H8.padded_eq 0x4082113 Erdos23Certificate90H8Core.padding75 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host75 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host75 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags75_2, Erdos23Certificate90H8Core.tagOK75_2, Erdos23Certificate90H8Core.tagLabel75_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host75 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags75_3, Erdos23Certificate90H8Core.tagOK75_3, Erdos23Certificate90H8Core.tagLabel75_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host75 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags75_4, Erdos23Certificate90H8Core.tagOK75_4, Erdos23Certificate90H8Core.tagLabel75_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host75 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags75_5, Erdos23Certificate90H8Core.tagOK75_5, Erdos23Certificate90H8Core.tagLabel75_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host75 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags75_6, Erdos23Certificate90H8Core.tagOK75_6, Erdos23Certificate90H8Core.tagLabel75_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host75 = -1180644693330967373279232000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host75 tags4 tags5).trans Erdos23Certificate90H8Core.number75_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host75 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host75 Erdos23Certificate90H8Core.tags75_5 Erdos23Certificate90H8Core.tagOK75_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host75 tags5).trans (hs.trans Erdos23Certificate90H8Core.number75_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host75 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host75 tags6).trans Erdos23Certificate90H8Core.number75_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host75 = -303464887824820332441600000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host75 tags6).trans Erdos23Certificate90H8Core.number75_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host75 = 2525802894886850603177121531408384000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host75 tags6).trans Erdos23Certificate90H8Core.number75_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host75 = -606032766857256598351629901209600000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host75 tags6).trans Erdos23Certificate90H8Core.number75_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host75 = -102415245717199066122240000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host75 tags6).trans Erdos23Certificate90H8Core.number75_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host75 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host75 tags6).trans Erdos23Certificate90H8Core.number75_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host75 = 547246619218963972566427631616000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host75 tags6).trans Erdos23Certificate90H8Core.number75_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host75 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host75 Erdos23Certificate90H8Core.tags75_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host75 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number75_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host75 = 357664752403786691486611320997969920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host75 Erdos23Certificate90H8Core.tags75_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host75 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number75_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host75 = -105987601408898118742291012622745600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host75 Erdos23Certificate90H8Core.tags75_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host75 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number75_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host75 = -319318079202143757587630573135953920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host75 Erdos23Certificate90H8Core.tags75_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host75 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number75_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host75 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host75 Erdos23Certificate90H8Core.tags75_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host75 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number75_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host75 = -136695670243048548032074678429286400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host75 Erdos23Certificate90H8Core.tags75_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host75 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number75_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host75 = -1059723054658009432825266456748892160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host75 Erdos23Certificate90H8Core.tags75_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host75 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number75_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host75 = 2237541624858029133358525299793920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host75 Erdos23Certificate90H8Core.tags75_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host75 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number75_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host75 = 249862794966282318840712402913280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host75 Erdos23Certificate90H8Core.tags75_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host75 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number75_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host75 = 36607880847059338484748829671014400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host75 Erdos23Certificate90H8Core.tags75_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host75 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number75_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host75 = 147820334421515943802340172496896000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host75 Erdos23Certificate90H8Core.tags75_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host75 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number75_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host75 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host75 = 743088340165001992798273810287206400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost75
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host75 = -263145479085382208103291950684160 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host75).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked76 : score (matrix 8 0xc082113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host76 = matrix 8 0xc082113 :=
    Erdos23Certificate90H8.padded_eq 0xc082113 Erdos23Certificate90H8Core.padding76 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host76 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host76 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags76_2, Erdos23Certificate90H8Core.tagOK76_2, Erdos23Certificate90H8Core.tagLabel76_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host76 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags76_3, Erdos23Certificate90H8Core.tagOK76_3, Erdos23Certificate90H8Core.tagLabel76_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host76 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags76_4, Erdos23Certificate90H8Core.tagOK76_4, Erdos23Certificate90H8Core.tagLabel76_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host76 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags76_5, Erdos23Certificate90H8Core.tagOK76_5, Erdos23Certificate90H8Core.tagLabel76_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host76 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags76_6, Erdos23Certificate90H8Core.tagOK76_6, Erdos23Certificate90H8Core.tagLabel76_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host76 = -2352906111894154061414400000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host76 tags4 tags5).trans Erdos23Certificate90H8Core.number76_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host76 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host76 Erdos23Certificate90H8Core.tags76_5 Erdos23Certificate90H8Core.tagOK76_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host76 tags5).trans (hs.trans Erdos23Certificate90H8Core.number76_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host76 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host76 tags6).trans Erdos23Certificate90H8Core.number76_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host76 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host76 tags6).trans Erdos23Certificate90H8Core.number76_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host76 = 1288289561689852323978734088192000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host76 tags6).trans Erdos23Certificate90H8Core.number76_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host76 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host76 tags6).trans Erdos23Certificate90H8Core.number76_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host76 = 2148964666484154920755200000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host76 tags6).trans Erdos23Certificate90H8Core.number76_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host76 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host76 tags6).trans Erdos23Certificate90H8Core.number76_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host76 = -3950249613651238871542663987200000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host76 tags6).trans Erdos23Certificate90H8Core.number76_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host76 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host76 Erdos23Certificate90H8Core.tags76_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host76 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number76_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host76 = -2212666742936021454655690011635220480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host76 Erdos23Certificate90H8Core.tags76_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host76 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number76_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host76 = -183379445795937854924817037000704000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host76 Erdos23Certificate90H8Core.tags76_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host76 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number76_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host76 = 228830907212994915794031559815168000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host76 Erdos23Certificate90H8Core.tags76_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host76 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number76_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host76 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host76 Erdos23Certificate90H8Core.tags76_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host76 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number76_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host76 = -254115540095334776878789830419251200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host76 Erdos23Certificate90H8Core.tags76_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host76 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number76_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host76 = -1348723331649024089897043530265231360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host76 Erdos23Certificate90H8Core.tags76_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host76 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number76_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host76 = -200121248725463389076012654229749760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host76 Erdos23Certificate90H8Core.tags76_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host76 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number76_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host76 = 124540450646252687696891202358763520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host76 Erdos23Certificate90H8Core.tags76_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host76 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number76_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host76 = 224751368380791783134809292090572800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host76 Erdos23Certificate90H8Core.tags76_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host76 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number76_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host76 = 358893448056047292374690806549708800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host76 Erdos23Certificate90H8Core.tags76_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host76 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number76_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host76 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host76 = 2181328176840412810779073059216076800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost76
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host76 = -264091399080131204865719315066880 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host76).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked77 : score (matrix 8 0xc084033) < 0 := by
  have padded : Erdos23Certificate90H8Core.host77 = matrix 8 0xc084033 :=
    Erdos23Certificate90H8.padded_eq 0xc084033 Erdos23Certificate90H8Core.padding77 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host77 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host77 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags77_2, Erdos23Certificate90H8Core.tagOK77_2, Erdos23Certificate90H8Core.tagLabel77_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host77 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags77_3, Erdos23Certificate90H8Core.tagOK77_3, Erdos23Certificate90H8Core.tagLabel77_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host77 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags77_4, Erdos23Certificate90H8Core.tagOK77_4, Erdos23Certificate90H8Core.tagLabel77_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host77 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags77_5, Erdos23Certificate90H8Core.tagOK77_5, Erdos23Certificate90H8Core.tagLabel77_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host77 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags77_6, Erdos23Certificate90H8Core.tagOK77_6, Erdos23Certificate90H8Core.tagLabel77_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host77 = -938972255305893653053440000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host77 tags4 tags5).trans Erdos23Certificate90H8Core.number77_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host77 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host77 Erdos23Certificate90H8Core.tags77_5 Erdos23Certificate90H8Core.tagOK77_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host77 tags5).trans (hs.trans Erdos23Certificate90H8Core.number77_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host77 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host77 tags6).trans Erdos23Certificate90H8Core.number77_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host77 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host77 tags6).trans Erdos23Certificate90H8Core.number77_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host77 = 1747861747709074322644050290786304000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host77 tags6).trans Erdos23Certificate90H8Core.number77_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host77 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host77 tags6).trans Erdos23Certificate90H8Core.number77_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host77 = -2634142920069829894076855331717120000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host77 tags6).trans Erdos23Certificate90H8Core.number77_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host77 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host77 tags6).trans Erdos23Certificate90H8Core.number77_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host77 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host77 tags6).trans Erdos23Certificate90H8Core.number77_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host77 = 1432042699909070605418017010734694400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host77 Erdos23Certificate90H8Core.tags77_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host77 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number77_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host77 = -4043135618589248007775985096341585920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host77 Erdos23Certificate90H8Core.tags77_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host77 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number77_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host77 = -167807946634908396463624711097548800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host77 Erdos23Certificate90H8Core.tags77_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host77 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number77_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host77 = 1040869284404256050011117440128778240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host77 Erdos23Certificate90H8Core.tags77_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host77 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number77_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host77 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host77 Erdos23Certificate90H8Core.tags77_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host77 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number77_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host77 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host77 Erdos23Certificate90H8Core.tags77_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host77 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number77_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host77 = -19435986005072004608953073078108160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host77 Erdos23Certificate90H8Core.tags77_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host77 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number77_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host77 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host77 Erdos23Certificate90H8Core.tags77_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host77 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number77_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host77 = 23417227516223082015105171180748800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host77 Erdos23Certificate90H8Core.tags77_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host77 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number77_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host77 = 234963330830263621210655630831616000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host77 Erdos23Certificate90H8Core.tags77_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host77 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number77_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host77 = 361085615383225793962936291452518400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host77 Erdos23Certificate90H8Core.tags77_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host77 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number77_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host77 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host77 = 2962991159686493156280280707621273600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost77
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host77 = -263661166345324436695669498429440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host77).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked78 : score (matrix 8 0x182113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host78 = matrix 8 0x182113 :=
    Erdos23Certificate90H8.padded_eq 0x182113 Erdos23Certificate90H8Core.padding78 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host78 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host78 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags78_2, Erdos23Certificate90H8Core.tagOK78_2, Erdos23Certificate90H8Core.tagLabel78_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host78 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags78_3, Erdos23Certificate90H8Core.tagOK78_3, Erdos23Certificate90H8Core.tagLabel78_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host78 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags78_4, Erdos23Certificate90H8Core.tagOK78_4, Erdos23Certificate90H8Core.tagLabel78_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host78 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags78_5, Erdos23Certificate90H8Core.tagOK78_5, Erdos23Certificate90H8Core.tagLabel78_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host78 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags78_6, Erdos23Certificate90H8Core.tagOK78_6, Erdos23Certificate90H8Core.tagLabel78_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host78 = 369431519004588489394176000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host78 tags4 tags5).trans Erdos23Certificate90H8Core.number78_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host78 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host78 Erdos23Certificate90H8Core.tags78_5 Erdos23Certificate90H8Core.tagOK78_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host78 tags5).trans (hs.trans Erdos23Certificate90H8Core.number78_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host78 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host78 tags6).trans Erdos23Certificate90H8Core.number78_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host78 = -350028141096395484011520000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host78 tags6).trans Erdos23Certificate90H8Core.number78_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host78 = -274545015499750541736960000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host78 tags6).trans Erdos23Certificate90H8Core.number78_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host78 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host78 tags6).trans Erdos23Certificate90H8Core.number78_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host78 = 895458817611637369896960000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host78 tags6).trans Erdos23Certificate90H8Core.number78_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host78 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host78 tags6).trans Erdos23Certificate90H8Core.number78_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host78 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host78 tags6).trans Erdos23Certificate90H8Core.number78_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host78 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host78 Erdos23Certificate90H8Core.tags78_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host78 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number78_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host78 = 1472710383264595846075295273599150080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host78 Erdos23Certificate90H8Core.tags78_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host78 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number78_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host78 = -160457015071445623059214907375616000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host78 Erdos23Certificate90H8Core.tags78_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host78 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number78_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host78 = -2255940650691508003908787522520432640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host78 Erdos23Certificate90H8Core.tags78_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host78 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number78_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host78 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host78 Erdos23Certificate90H8Core.tags78_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host78 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number78_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host78 = -222351097583417929768941101616844800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host78 Erdos23Certificate90H8Core.tags78_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host78 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number78_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host78 = -2631843092929087224557714659945512960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host78 Erdos23Certificate90H8Core.tags78_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host78 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number78_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host78 = 723662969671347011629727549016453120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host78 Erdos23Certificate90H8Core.tags78_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host78 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number78_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host78 = 254099047143962035115717820009354240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host78 Erdos23Certificate90H8Core.tags78_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host78 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number78_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host78 = -24664962434694841975135813285939200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host78 Erdos23Certificate90H8Core.tags78_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host78 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number78_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host78 = 427862967461200787259397835833344000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host78 Erdos23Certificate90H8Core.tags78_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host78 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number78_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host78 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host78 = 1776342034782801369143237731554662400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost78
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host78 = -262236366166740503761794731381760 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host78).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked79 : score (matrix 8 0x382113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host79 = matrix 8 0x382113 :=
    Erdos23Certificate90H8.padded_eq 0x382113 Erdos23Certificate90H8Core.padding79 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host79 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host79 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags79_2, Erdos23Certificate90H8Core.tagOK79_2, Erdos23Certificate90H8Core.tagLabel79_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host79 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags79_3, Erdos23Certificate90H8Core.tagOK79_3, Erdos23Certificate90H8Core.tagLabel79_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host79 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags79_4, Erdos23Certificate90H8Core.tagOK79_4, Erdos23Certificate90H8Core.tagLabel79_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host79 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags79_5, Erdos23Certificate90H8Core.tagOK79_5, Erdos23Certificate90H8Core.tagLabel79_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host79 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags79_6, Erdos23Certificate90H8Core.tagOK79_6, Erdos23Certificate90H8Core.tagLabel79_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host79 = -645814457923778381500416000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host79 tags4 tags5).trans Erdos23Certificate90H8Core.number79_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host79 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host79 Erdos23Certificate90H8Core.tags79_5 Erdos23Certificate90H8Core.tagOK79_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host79 tags5).trans (hs.trans Erdos23Certificate90H8Core.number79_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host79 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host79 tags6).trans Erdos23Certificate90H8Core.number79_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host79 = -89256656614775161521019771385856000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host79 tags6).trans Erdos23Certificate90H8Core.number79_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host79 = 23291579847737255466250131600384000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host79 tags6).trans Erdos23Certificate90H8Core.number79_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host79 = 473899729493665352908800000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host79 tags6).trans Erdos23Certificate90H8Core.number79_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host79 = 77182828756261190645760000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host79 tags6).trans Erdos23Certificate90H8Core.number79_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host79 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host79 tags6).trans Erdos23Certificate90H8Core.number79_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host79 = -51931779858443909139233186414592000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host79 tags6).trans Erdos23Certificate90H8Core.number79_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host79 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host79 Erdos23Certificate90H8Core.tags79_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host79 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number79_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host79 = -255599958613660172383219520223744000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host79 Erdos23Certificate90H8Core.tags79_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host79 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number79_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host79 = -96045019857737092520748529444454400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host79 Erdos23Certificate90H8Core.tags79_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host79 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number79_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host79 = -889198775114525675539868628123402240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host79 Erdos23Certificate90H8Core.tags79_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host79 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number79_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host79 = 92253891634645781111107405312204800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host79 Erdos23Certificate90H8Core.tags79_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host79 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number79_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host79 = -136126515742119042826574315466547200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host79 Erdos23Certificate90H8Core.tags79_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host79 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number79_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host79 = -968388895000263778406264112671969280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host79 Erdos23Certificate90H8Core.tags79_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host79 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number79_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host79 = 462210266207691156891078048051118080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host79 Erdos23Certificate90H8Core.tags79_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host79 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number79_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host79 = -20572668515112145587859412176849920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host79 Erdos23Certificate90H8Core.tags79_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host79 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number79_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host79 = 102056327666185075677557064384768000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host79 Erdos23Certificate90H8Core.tags79_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host79 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number79_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host79 = 223127464830803948519575826684313600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host79 Erdos23Certificate90H8Core.tags79_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host79 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number79_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host79 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host79 = 1698649606719914320759909397848934400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost79
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host79 = -263032083511277445165602025692160 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host79).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
