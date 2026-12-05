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
import Erdos23Certificate90H8CoreHost300Pairs
import Erdos23Certificate90H8CoreHost300Grams
import Erdos23Certificate90H8WideWindow300
import Erdos23Certificate90H8CoreHost301Pairs
import Erdos23Certificate90H8CoreHost301Grams
import Erdos23Certificate90H8CoreHost302Pairs
import Erdos23Certificate90H8CoreHost302Grams
import Erdos23Certificate90H8CoreHost303Pairs
import Erdos23Certificate90H8CoreHost303Grams
import Erdos23Certificate90H8CoreHost304Pairs
import Erdos23Certificate90H8CoreHost304Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked300 : score (matrix 8 0x4085b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host300 = matrix 8 0x4085b3 :=
    Erdos23Certificate90H8.padded_eq 0x4085b3 Erdos23Certificate90H8Core.padding300 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host300 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host300 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags300_2, Erdos23Certificate90H8Core.tagOK300_2, Erdos23Certificate90H8Core.tagLabel300_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host300 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags300_3, Erdos23Certificate90H8Core.tagOK300_3, Erdos23Certificate90H8Core.tagLabel300_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host300 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags300_4, Erdos23Certificate90H8Core.tagOK300_4, Erdos23Certificate90H8Core.tagLabel300_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host300 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags300_5, Erdos23Certificate90H8Core.tagOK300_5, Erdos23Certificate90H8Core.tagLabel300_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host300 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags300_6, Erdos23Certificate90H8Core.tagOK300_6, Erdos23Certificate90H8Core.tagLabel300_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host300 = 526924422311792274975744000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host300 tags4 tags5).trans Erdos23Certificate90H8Core.number300_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host300 = -107914754073063168000000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host300 Erdos23Certificate90H8Core.tags300_5 Erdos23Certificate90H8Core.tagOK300_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host300 tags5).trans (hs.trans Erdos23Certificate90H8Core.number300_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host300 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host300 tags6).trans Erdos23Certificate90H8Core.number300_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host300 = -620934309593450246338560000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host300 tags6).trans Erdos23Certificate90H8Core.number300_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host300 = -108200144105935328240640000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host300 tags6).trans Erdos23Certificate90H8Core.number300_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host300 = 1358718246423997045171200000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host300 tags6).trans Erdos23Certificate90H8Core.number300_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host300 = -281126359991211781939200000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host300 tags6).trans Erdos23Certificate90H8Core.number300_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host300 = -109282389079501338624000000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host300 tags6).trans Erdos23Certificate90H8Core.number300_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host300 = 1749989032856444245662720000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host300 tags6).trans Erdos23Certificate90H8Core.number300_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host300 = -129205956377706969903470366123796480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host300 Erdos23Certificate90H8Core.tags300_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host300 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number300_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host300 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host300 Erdos23Certificate90H8Core.tags300_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host300 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number300_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host300 = -38609266069015451601008126489395200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host300 symm Erdos23Certificate90H8Core.tags300_2 Erdos23Certificate90H8Core.tagOK300_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host300 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number300_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host300 = 23335501398424626202594386603909120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host300 Erdos23Certificate90H8Core.tags300_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host300 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number300_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host300 = -480008419148502452969540645580718080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host300 Erdos23Certificate90H8Core.tags300_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host300 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number300_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host300 = -56590318594673789931569416175769600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host300 symm Erdos23Certificate90H8Core.tags300_3 Erdos23Certificate90H8Core.tagOK300_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host300 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number300_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host300 = 1407812753806755834168385041897308160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host300 Erdos23Certificate90H8Core.tags300_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host300 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number300_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host300 = 98162909030119427735398257526272000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host300 Erdos23Certificate90H8Core.tags300_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host300 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number300_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host300 = -49628090606174034814817022116029440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host300 Erdos23Certificate90H8Core.tags300_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host300 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number300_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host300 = -224675671403942632403742942735667200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host300 symm Erdos23Certificate90H8Core.tags300_3 Erdos23Certificate90H8Core.tagOK300_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host300 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number300_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host300 = -538789195906710085087587443677593600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host300 symm Erdos23Certificate90H8Core.tags300_3 Erdos23Certificate90H8Core.tagOK300_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host300 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number300_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host300 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host300 = -2420241099631205787826318058361177600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost300
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host300 = -263108753559613764412335232657920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host300).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked301 : score (matrix 8 0x10085b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host301 = matrix 8 0x10085b3 :=
    Erdos23Certificate90H8.padded_eq 0x10085b3 Erdos23Certificate90H8Core.padding301 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host301 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host301 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags301_2, Erdos23Certificate90H8Core.tagOK301_2, Erdos23Certificate90H8Core.tagLabel301_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host301 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags301_3, Erdos23Certificate90H8Core.tagOK301_3, Erdos23Certificate90H8Core.tagLabel301_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host301 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags301_4, Erdos23Certificate90H8Core.tagOK301_4, Erdos23Certificate90H8Core.tagLabel301_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host301 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags301_5, Erdos23Certificate90H8Core.tagOK301_5, Erdos23Certificate90H8Core.tagLabel301_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host301 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags301_6, Erdos23Certificate90H8Core.tagOK301_6, Erdos23Certificate90H8Core.tagLabel301_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host301 = 342711399590166954074112000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host301 tags4 tags5).trans Erdos23Certificate90H8Core.number301_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host301 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host301 Erdos23Certificate90H8Core.tags301_5 Erdos23Certificate90H8Core.tagOK301_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host301 tags5).trans (hs.trans Erdos23Certificate90H8Core.number301_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host301 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host301 tags6).trans Erdos23Certificate90H8Core.number301_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host301 = -111949131306135037178880000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host301 tags6).trans Erdos23Certificate90H8Core.number301_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host301 = 8420926584696967756800000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host301 tags6).trans Erdos23Certificate90H8Core.number301_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host301 = -133627972155019575045120000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host301 tags6).trans Erdos23Certificate90H8Core.number301_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host301 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host301 tags6).trans Erdos23Certificate90H8Core.number301_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host301 = 147675865619358647746560000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host301 tags6).trans Erdos23Certificate90H8Core.number301_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host301 = 96646082111960813752320000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host301 tags6).trans Erdos23Certificate90H8Core.number301_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host301 = -515846497672071144642957857343959040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host301 Erdos23Certificate90H8Core.tags301_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host301 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number301_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host301 = 28497016271334444477760999811174400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host301 Erdos23Certificate90H8Core.tags301_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host301 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number301_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host301 = 63914682760766729956918234438041600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host301 symm Erdos23Certificate90H8Core.tags301_2 Erdos23Certificate90H8Core.tagOK301_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host301 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number301_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host301 = 118922512970740891034103212814888960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host301 Erdos23Certificate90H8Core.tags301_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host301 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number301_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host301 = -74045863537806444673056887180881920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host301 Erdos23Certificate90H8Core.tags301_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host301 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number301_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host301 = -12719880779493362664366469122969600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host301 symm Erdos23Certificate90H8Core.tags301_3 Erdos23Certificate90H8Core.tagOK301_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host301 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number301_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host301 = -155751200810284452242231881634734080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host301 Erdos23Certificate90H8Core.tags301_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host301 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number301_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host301 = 893862870461905064438621728739819520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host301 Erdos23Certificate90H8Core.tags301_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host301 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number301_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host301 = -218096750931333306007049688581130240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host301 Erdos23Certificate90H8Core.tags301_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host301 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number301_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host301 = -24269535641256638037575535317606400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host301 symm Erdos23Certificate90H8Core.tags301_3 Erdos23Certificate90H8Core.tagOK301_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host301 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number301_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host301 = -160894353522539715279911043799449600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host301 symm Erdos23Certificate90H8Core.tags301_3 Erdos23Certificate90H8Core.tagOK301_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host301 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number301_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host301 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host301 = -332562698768397083564402821788422400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost301
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host301 = -263217287103505618356008965228800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host301).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked302 : score (matrix 8 0x40085b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host302 = matrix 8 0x40085b3 :=
    Erdos23Certificate90H8.padded_eq 0x40085b3 Erdos23Certificate90H8Core.padding302 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host302 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host302 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags302_2, Erdos23Certificate90H8Core.tagOK302_2, Erdos23Certificate90H8Core.tagLabel302_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host302 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags302_3, Erdos23Certificate90H8Core.tagOK302_3, Erdos23Certificate90H8Core.tagLabel302_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host302 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags302_4, Erdos23Certificate90H8Core.tagOK302_4, Erdos23Certificate90H8Core.tagLabel302_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host302 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags302_5, Erdos23Certificate90H8Core.tagOK302_5, Erdos23Certificate90H8Core.tagLabel302_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host302 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags302_6, Erdos23Certificate90H8Core.tagOK302_6, Erdos23Certificate90H8Core.tagLabel302_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host302 = 770714472283873473033216000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host302 tags4 tags5).trans Erdos23Certificate90H8Core.number302_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host302 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host302 Erdos23Certificate90H8Core.tags302_5 Erdos23Certificate90H8Core.tagOK302_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host302 tags5).trans (hs.trans Erdos23Certificate90H8Core.number302_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host302 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host302 tags6).trans Erdos23Certificate90H8Core.number302_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host302 = 1947428799421940331678720000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host302 tags6).trans Erdos23Certificate90H8Core.number302_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host302 = -351524796428781962535960367520256000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host302 tags6).trans Erdos23Certificate90H8Core.number302_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host302 = -1427016259384118088218103744391680000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host302 tags6).trans Erdos23Certificate90H8Core.number302_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host302 = 287949726770880457102976887965696000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host302 tags6).trans Erdos23Certificate90H8Core.number302_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host302 = 680652988556559080832000000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host302 tags6).trans Erdos23Certificate90H8Core.number302_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host302 = -47155495608932706293760000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host302 tags6).trans Erdos23Certificate90H8Core.number302_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host302 = -543850050340754448120522544543211520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host302 Erdos23Certificate90H8Core.tags302_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host302 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number302_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host302 = 24363792164654569606982866582118400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host302 Erdos23Certificate90H8Core.tags302_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host302 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number302_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host302 = 400073447231026486227570342297600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host302 symm Erdos23Certificate90H8Core.tags302_2 Erdos23Certificate90H8Core.tagOK302_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host302 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number302_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host302 = -547607564100898743896916096315985920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host302 Erdos23Certificate90H8Core.tags302_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host302 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number302_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host302 = 108298834629935375999689777928171520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host302 Erdos23Certificate90H8Core.tags302_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host302 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number302_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host302 = -77041084763130283083529476971366400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host302 symm Erdos23Certificate90H8Core.tags302_3 Erdos23Certificate90H8Core.tagOK302_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host302 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number302_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host302 = -229679456471429521035862771423580160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host302 Erdos23Certificate90H8Core.tags302_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host302 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number302_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host302 = 1673326720278198021013861847040000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host302 Erdos23Certificate90H8Core.tags302_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host302 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number302_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host302 = -95425308306438173384162901839324160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host302 Erdos23Certificate90H8Core.tags302_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host302 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number302_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host302 = -133568211101169816233241992174131200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host302 symm Erdos23Certificate90H8Core.tags302_3 Erdos23Certificate90H8Core.tagOK302_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host302 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number302_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host302 = -376394796533321042148142746992640000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host302 symm Erdos23Certificate90H8Core.tags302_3 Erdos23Certificate90H8Core.tagOK302_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host302 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number302_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host302 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host302 = 7517957360295556725437914810675200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost302
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host302 = -263051683326715463937762696176640 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host302).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked303 : score (matrix 8 0x105b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host303 = matrix 8 0x105b3 :=
    Erdos23Certificate90H8.padded_eq 0x105b3 Erdos23Certificate90H8Core.padding303 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host303 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host303 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags303_2, Erdos23Certificate90H8Core.tagOK303_2, Erdos23Certificate90H8Core.tagLabel303_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host303 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags303_3, Erdos23Certificate90H8Core.tagOK303_3, Erdos23Certificate90H8Core.tagLabel303_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host303 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags303_4, Erdos23Certificate90H8Core.tagOK303_4, Erdos23Certificate90H8Core.tagLabel303_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host303 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags303_5, Erdos23Certificate90H8Core.tagOK303_5, Erdos23Certificate90H8Core.tagLabel303_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host303 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags303_6, Erdos23Certificate90H8Core.tagOK303_6, Erdos23Certificate90H8Core.tagLabel303_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host303 = 1083954107014773410110464000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host303 tags4 tags5).trans Erdos23Certificate90H8Core.number303_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host303 = -51799081955070320640000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host303 Erdos23Certificate90H8Core.tags303_5 Erdos23Certificate90H8Core.tagOK303_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host303 tags5).trans (hs.trans Erdos23Certificate90H8Core.number303_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host303 = -1384701936492127592908800000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host303 tags6).trans Erdos23Certificate90H8Core.number303_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host303 = -629401207440770349742080000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host303 tags6).trans Erdos23Certificate90H8Core.number303_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host303 = -682174357067457471937339659916800000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host303 tags6).trans Erdos23Certificate90H8Core.number303_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host303 = -404386585113993954152979999697920000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host303 tags6).trans Erdos23Certificate90H8Core.number303_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host303 = -142966643874737497436160000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host303 tags6).trans Erdos23Certificate90H8Core.number303_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host303 = 104869797281437150448640000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host303 tags6).trans Erdos23Certificate90H8Core.number303_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host303 = 2501126429947986667115520000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host303 tags6).trans Erdos23Certificate90H8Core.number303_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host303 = 15410547114070134792416487047608320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host303 Erdos23Certificate90H8Core.tags303_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host303 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number303_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host303 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host303 Erdos23Certificate90H8Core.tags303_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host303 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number303_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host303 = 37548274394375609754189151272960000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host303 Erdos23Certificate90H8Core.tags303_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host303 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number303_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host303 = -538501127810155612513552045295677440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host303 Erdos23Certificate90H8Core.tags303_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host303 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number303_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host303 = -6833806374712327890085692274145280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host303 Erdos23Certificate90H8Core.tags303_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host303 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number303_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host303 = 105027092286913492765959320979609600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host303 Erdos23Certificate90H8Core.tags303_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host303 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number303_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host303 = 465794203077126814120802737624166400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host303 Erdos23Certificate90H8Core.tags303_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host303 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number303_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host303 = 340370950284294999030087978091806720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host303 Erdos23Certificate90H8Core.tags303_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host303 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number303_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host303 = -174564949668732998437034272793687040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host303 Erdos23Certificate90H8Core.tags303_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host303 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number303_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host303 = 41386495813439074540307778888806400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host303 Erdos23Certificate90H8Core.tags303_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host303 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number303_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host303 = 123103022986334493183229104763699200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host303 Erdos23Certificate90H8Core.tags303_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host303 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number303_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host303 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host303 = -803524332265152850000466768629324800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost303
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host303 = -263107862159129796881879938897920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host303).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked304 : score (matrix 8 0x4105b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host304 = matrix 8 0x4105b3 :=
    Erdos23Certificate90H8.padded_eq 0x4105b3 Erdos23Certificate90H8Core.padding304 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host304 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host304 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags304_2, Erdos23Certificate90H8Core.tagOK304_2, Erdos23Certificate90H8Core.tagLabel304_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host304 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags304_3, Erdos23Certificate90H8Core.tagOK304_3, Erdos23Certificate90H8Core.tagLabel304_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host304 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags304_4, Erdos23Certificate90H8Core.tagOK304_4, Erdos23Certificate90H8Core.tagLabel304_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host304 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags304_5, Erdos23Certificate90H8Core.tagOK304_5, Erdos23Certificate90H8Core.tagLabel304_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host304 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags304_6, Erdos23Certificate90H8Core.tagOK304_6, Erdos23Certificate90H8Core.tagLabel304_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host304 = 867794872768504307472384000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host304 tags4 tags5).trans Erdos23Certificate90H8Core.number304_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host304 = -69065442606760427520000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host304 Erdos23Certificate90H8Core.tags304_5 Erdos23Certificate90H8Core.tagOK304_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host304 tags5).trans (hs.trans Erdos23Certificate90H8Core.number304_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host304 = -1292768301123834881955840000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host304 tags6).trans Erdos23Certificate90H8Core.number304_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host304 = 484609995468069002864640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host304 tags6).trans Erdos23Certificate90H8Core.number304_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host304 = -348373365817357769011200000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host304 tags6).trans Erdos23Certificate90H8Core.number304_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host304 = -1217741417569851694248960000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host304 tags6).trans Erdos23Certificate90H8Core.number304_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host304 = -281126359991211781939200000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host304 tags6).trans Erdos23Certificate90H8Core.number304_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host304 = -54641194539750669312000000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host304 tags6).trans Erdos23Certificate90H8Core.number304_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host304 = 1666914780724726568555520000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host304 tags6).trans Erdos23Certificate90H8Core.number304_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host304 = 333116079043979244054036214411315200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host304 Erdos23Certificate90H8Core.tags304_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host304 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number304_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host304 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host304 Erdos23Certificate90H8Core.tags304_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host304 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number304_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host304 = -50602831697793826146536166083788800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host304 Erdos23Certificate90H8Core.tags304_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host304 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number304_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host304 = -364223190709886692146461977672212480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host304 Erdos23Certificate90H8Core.tags304_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host304 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number304_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host304 = 601680774050931224081743016303431680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host304 Erdos23Certificate90H8Core.tags304_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host304 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number304_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host304 = 241308951923553211852580050200576000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host304 Erdos23Certificate90H8Core.tags304_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host304 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number304_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host304 = -563851866614365224498100880117514240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host304 Erdos23Certificate90H8Core.tags304_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host304 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number304_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host304 = 595509232019263063084751510909952000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host304 Erdos23Certificate90H8Core.tags304_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host304 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number304_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host304 = -312690945606175019104363520674222080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host304 Erdos23Certificate90H8Core.tags304_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host304 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number304_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host304 = -151897130178883483407017398839244800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host304 Erdos23Certificate90H8Core.tags304_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host304 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number304_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host304 = 26365750288774323152406922218700800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host304 Erdos23Certificate90H8Core.tags304_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host304 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number304_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host304 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host304 = -110581539965517229081656484012588800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost304
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host304 = -263150133587753253274713355595520 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host304).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
