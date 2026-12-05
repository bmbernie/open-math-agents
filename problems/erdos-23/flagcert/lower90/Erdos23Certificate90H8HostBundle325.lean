import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost325Pairs
import Erdos23Certificate90H8CoreHost325Grams
import Erdos23Certificate90H8WideWindow315
import Erdos23Certificate90H8CoreHost326Pairs
import Erdos23Certificate90H8CoreHost326Grams
import Erdos23Certificate90H8CoreHost327Pairs
import Erdos23Certificate90H8CoreHost327Grams
import Erdos23Certificate90H8CoreHost328Pairs
import Erdos23Certificate90H8CoreHost328Grams
import Erdos23Certificate90H8CoreHost329Pairs
import Erdos23Certificate90H8CoreHost329Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked325 : score (matrix 8 0x19b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host325 = matrix 8 0x19b3 :=
    Erdos23Certificate90H8.padded_eq 0x19b3 Erdos23Certificate90H8Core.padding325 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host325 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host325 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags325_2, Erdos23Certificate90H8Core.tagOK325_2, Erdos23Certificate90H8Core.tagLabel325_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host325 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags325_3, Erdos23Certificate90H8Core.tagOK325_3, Erdos23Certificate90H8Core.tagLabel325_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host325 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags325_4, Erdos23Certificate90H8Core.tagOK325_4, Erdos23Certificate90H8Core.tagLabel325_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host325 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags325_5, Erdos23Certificate90H8Core.tagOK325_5, Erdos23Certificate90H8Core.tagLabel325_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host325 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags325_6, Erdos23Certificate90H8Core.tagOK325_6, Erdos23Certificate90H8Core.tagLabel325_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host325 = 1237159118706193979670528000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host325 tags4 tags5).trans Erdos23Certificate90H8Core.number325_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host325 = -302161311404576870400000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host325 Erdos23Certificate90H8Core.tags325_5 Erdos23Certificate90H8Core.tagOK325_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host325 tags5).trans (hs.trans Erdos23Certificate90H8Core.number325_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host325 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host325 tags6).trans Erdos23Certificate90H8Core.number325_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host325 = -5567974137727863597711360000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host325 tags6).trans Erdos23Certificate90H8Core.number325_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host325 = -208665379686673161584640000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host325 tags6).trans Erdos23Certificate90H8Core.number325_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host325 = 119322553083007786471009474744320000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host325 tags6).trans Erdos23Certificate90H8Core.number325_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host325 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host325 tags6).trans Erdos23Certificate90H8Core.number325_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host325 = -1647348009635083048799945030000640000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host325 tags6).trans Erdos23Certificate90H8Core.number325_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host325 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host325 tags6).trans Erdos23Certificate90H8Core.number325_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host325 = 2972001275739767372163305209787842560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host325 Erdos23Certificate90H8Core.tags325_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host325 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number325_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host325 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host325 Erdos23Certificate90H8Core.tags325_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host325 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number325_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host325 = -14578042117411436367039142625280000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host325 Erdos23Certificate90H8Core.tags325_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host325 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number325_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host325 = 1361759022955792953142420820820295680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host325 Erdos23Certificate90H8Core.tags325_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host325 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number325_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host325 = -359161575953263784168675230679040000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host325 Erdos23Certificate90H8Core.tags325_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host325 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number325_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host325 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host325 Erdos23Certificate90H8Core.tags325_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host325 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number325_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host325 = -1007451587492684490820543309637222400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host325 Erdos23Certificate90H8Core.tags325_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host325 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number325_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host325 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host325 Erdos23Certificate90H8Core.tags325_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host325 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number325_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host325 = 949467087463827485841828214830059520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host325 Erdos23Certificate90H8Core.tags325_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host325 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number325_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host325 = 539784596025764849790580551902208000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host325 Erdos23Certificate90H8Core.tags325_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host325 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number325_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host325 = 1063385921286715080563977909174272000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host325 Erdos23Certificate90H8Core.tags325_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host325 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number325_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host325 = -3001071720844148402626560000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host325 = 3865268899643288874192813893650329600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost325
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host325 = -263289957346410642298638032855040 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host325).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked326 : score (matrix 8 0x80019b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host326 = matrix 8 0x80019b3 :=
    Erdos23Certificate90H8.padded_eq 0x80019b3 Erdos23Certificate90H8Core.padding326 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host326 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host326 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags326_2, Erdos23Certificate90H8Core.tagOK326_2, Erdos23Certificate90H8Core.tagLabel326_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host326 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags326_3, Erdos23Certificate90H8Core.tagOK326_3, Erdos23Certificate90H8Core.tagLabel326_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host326 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags326_4, Erdos23Certificate90H8Core.tagOK326_4, Erdos23Certificate90H8Core.tagLabel326_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host326 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags326_5, Erdos23Certificate90H8Core.tagOK326_5, Erdos23Certificate90H8Core.tagLabel326_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host326 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags326_6, Erdos23Certificate90H8Core.tagOK326_6, Erdos23Certificate90H8Core.tagLabel326_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host326 = 267314620697766157824000000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host326 tags4 tags5).trans Erdos23Certificate90H8Core.number326_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host326 = 77698622932605480960000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host326 Erdos23Certificate90H8Core.tags326_5 Erdos23Certificate90H8Core.tagOK326_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host326 tags5).trans (hs.trans Erdos23Certificate90H8Core.number326_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host326 = -1292768301123834881955840000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host326 tags6).trans Erdos23Certificate90H8Core.number326_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host326 = -8060231835996544234480148511031296000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host326 tags6).trans Erdos23Certificate90H8Core.number326_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host326 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host326 tags6).trans Erdos23Certificate90H8Core.number326_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host326 = -5737644873152132411083989534326784000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host326 tags6).trans Erdos23Certificate90H8Core.number326_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host326 = 7022643083420986369014898212495360000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host326 tags6).trans Erdos23Certificate90H8Core.number326_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host326 = 7507657254702605209570614969999360000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host326 tags6).trans Erdos23Certificate90H8Core.number326_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host326 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host326 tags6).trans Erdos23Certificate90H8Core.number326_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host326 = 2524238994179653541479167512623349760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host326 Erdos23Certificate90H8Core.tags326_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host326 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number326_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host326 = 920815443235370089418504377806028800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host326 Erdos23Certificate90H8Core.tags326_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host326 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number326_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host326 = -14578042117411436367039142625280000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host326 Erdos23Certificate90H8Core.tags326_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host326 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number326_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host326 = -5950785756873800945514223255480565760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host326 Erdos23Certificate90H8Core.tags326_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host326 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number326_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host326 = 680393723377291475544170601140551680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host326 Erdos23Certificate90H8Core.tags326_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host326 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number326_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host326 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host326 Erdos23Certificate90H8Core.tags326_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host326 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number326_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host326 = 1323812847518788912598281761672929280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host326 Erdos23Certificate90H8Core.tags326_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host326 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number326_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host326 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host326 Erdos23Certificate90H8Core.tags326_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host326 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number326_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host326 = -785830114687863339588337567871938560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host326 Erdos23Certificate90H8Core.tags326_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host326 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number326_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host326 = 251552676395874968987777552832307200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host326 Erdos23Certificate90H8Core.tags326_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host326 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number326_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host326 = -895532594167884704658943529248358400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host326 Erdos23Certificate90H8Core.tags326_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host326 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number326_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host326 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host326 = 2160981417650203013143860343149696000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost326
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host326 = -262834008326735107246208864640000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host326).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked327 : score (matrix 8 0x99b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host327 = matrix 8 0x99b3 :=
    Erdos23Certificate90H8.padded_eq 0x99b3 Erdos23Certificate90H8Core.padding327 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host327 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host327 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags327_2, Erdos23Certificate90H8Core.tagOK327_2, Erdos23Certificate90H8Core.tagLabel327_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host327 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags327_3, Erdos23Certificate90H8Core.tagOK327_3, Erdos23Certificate90H8Core.tagLabel327_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host327 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags327_4, Erdos23Certificate90H8Core.tagOK327_4, Erdos23Certificate90H8Core.tagLabel327_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host327 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags327_5, Erdos23Certificate90H8Core.tagOK327_5, Erdos23Certificate90H8Core.tagLabel327_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host327 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags327_6, Erdos23Certificate90H8Core.tagOK327_6, Erdos23Certificate90H8Core.tagLabel327_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host327 = 1198248133312281277771776000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host327 tags4 tags5).trans Erdos23Certificate90H8Core.number327_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host327 = -69065442606760427520000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host327 Erdos23Certificate90H8Core.tags327_5 Erdos23Certificate90H8Core.tagOK327_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host327 tags5).trans (hs.trans Erdos23Certificate90H8Core.number327_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host327 = -1292768301123834881955840000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host327 tags6).trans Erdos23Certificate90H8Core.number327_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host327 = -1677761613763460507842560000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host327 tags6).trans Erdos23Certificate90H8Core.number327_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host327 = -424282544227374135579058979750400000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host327 tags6).trans Erdos23Certificate90H8Core.number327_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host327 = 624469670586613761210586327730688000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host327 tags6).trans Erdos23Certificate90H8Core.number327_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host327 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host327 tags6).trans Erdos23Certificate90H8Core.number327_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host327 = -1326424618055395112173572623781888000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host327 tags6).trans Erdos23Certificate90H8Core.number327_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host327 = -225085126122915856680960000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host327 tags6).trans Erdos23Certificate90H8Core.number327_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host327 = 1418274304886176288990397641125273600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host327 Erdos23Certificate90H8Core.tags327_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host327 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number327_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host327 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host327 Erdos23Certificate90H8Core.tags327_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host327 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number327_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host327 = 20520095535502630246293925257216000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host327 Erdos23Certificate90H8Core.tags327_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host327 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number327_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host327 = -123314568645716271516653851442872320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host327 Erdos23Certificate90H8Core.tags327_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host327 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number327_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host327 = -196290749167222637771728316434759680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host327 Erdos23Certificate90H8Core.tags327_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host327 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number327_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host327 = 43173201457674876927843075240345600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host327 Erdos23Certificate90H8Core.tags327_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host327 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number327_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host327 = 1464410722429984366252969071767285760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host327 Erdos23Certificate90H8Core.tags327_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host327 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number327_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host327 = 5114388703956033265694343024353280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host327 Erdos23Certificate90H8Core.tags327_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host327 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number327_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host327 = -274323822633552619430587178930626560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host327 Erdos23Certificate90H8Core.tags327_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host327 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number327_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host327 = 129424813798193435701008202612377600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host327 Erdos23Certificate90H8Core.tags327_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host327 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number327_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host327 = -106378594613396057448055988925235200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host327 Erdos23Certificate90H8Core.tags327_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host327 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number327_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host327 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host327 = 811797037159866879522018487702694400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost327
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host327 = -263013089378958030429864805547520 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host327).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked328 : score (matrix 8 0x2099b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host328 = matrix 8 0x2099b3 :=
    Erdos23Certificate90H8.padded_eq 0x2099b3 Erdos23Certificate90H8Core.padding328 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host328 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host328 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags328_2, Erdos23Certificate90H8Core.tagOK328_2, Erdos23Certificate90H8Core.tagLabel328_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host328 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags328_3, Erdos23Certificate90H8Core.tagOK328_3, Erdos23Certificate90H8Core.tagLabel328_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host328 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags328_4, Erdos23Certificate90H8Core.tagOK328_4, Erdos23Certificate90H8Core.tagLabel328_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host328 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags328_5, Erdos23Certificate90H8Core.tagOK328_5, Erdos23Certificate90H8Core.tagLabel328_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host328 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags328_6, Erdos23Certificate90H8Core.tagOK328_6, Erdos23Certificate90H8Core.tagLabel328_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host328 = 498464439984770963945472000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host328 tags4 tags5).trans Erdos23Certificate90H8Core.number328_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host328 = -116547934398908221440000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host328 Erdos23Certificate90H8Core.tags328_5 Erdos23Certificate90H8Core.tagOK328_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host328 tags5).trans (hs.trans Erdos23Certificate90H8Core.number328_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host328 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host328 tags6).trans Erdos23Certificate90H8Core.number328_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host328 = -1331585363538805851463680000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host328 tags6).trans Erdos23Certificate90H8Core.number328_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host328 = -310870767559657344399360000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host328 tags6).trans Erdos23Certificate90H8Core.number328_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host328 = 5945730699675124995264935227210752000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host328 tags6).trans Erdos23Certificate90H8Core.number328_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host328 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host328 tags6).trans Erdos23Certificate90H8Core.number328_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host328 = -1861035278755868593193219657121792000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host328 tags6).trans Erdos23Certificate90H8Core.number328_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host328 = -327075424215258082129920000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host328 tags6).trans Erdos23Certificate90H8Core.number328_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host328 = 2356135250259658413423738151820390400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host328 Erdos23Certificate90H8Core.tags328_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host328 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number328_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host328 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host328 Erdos23Certificate90H8Core.tags328_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host328 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number328_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host328 = -98434048238532377568366656539852800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host328 Erdos23Certificate90H8Core.tags328_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host328 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number328_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host328 = 678644855721755862152353831978721280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host328 Erdos23Certificate90H8Core.tags328_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host328 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number328_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host328 = -468349588433532167070626629710028800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host328 Erdos23Certificate90H8Core.tags328_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host328 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number328_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host328 = -127962220394091132297992722490265600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host328 Erdos23Certificate90H8Core.tags328_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host328 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number328_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host328 = -182093101584213342397188577257308160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host328 Erdos23Certificate90H8Core.tags328_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host328 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number328_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host328 = -1774703184907696430789302440538521600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host328 Erdos23Certificate90H8Core.tags328_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host328 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number328_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host328 = -138697644334668488803368359526574080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host328 Erdos23Certificate90H8Core.tags328_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host328 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number328_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host328 = -96512059145723542130132259587481600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host328 Erdos23Certificate90H8Core.tags328_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host328 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number328_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host328 = -1008883934209991349974878751077171200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host328 Erdos23Certificate90H8Core.tags328_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host328 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number328_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host328 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host328 = -1636487710177633384093220872946764800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost328
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host328 = -263014253270072964757715785896960 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host328).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked329 : score (matrix 8 0x4099b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host329 = matrix 8 0x4099b3 :=
    Erdos23Certificate90H8.padded_eq 0x4099b3 Erdos23Certificate90H8Core.padding329 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host329 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host329 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags329_2, Erdos23Certificate90H8Core.tagOK329_2, Erdos23Certificate90H8Core.tagLabel329_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host329 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags329_3, Erdos23Certificate90H8Core.tagOK329_3, Erdos23Certificate90H8Core.tagLabel329_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host329 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags329_4, Erdos23Certificate90H8Core.tagOK329_4, Erdos23Certificate90H8Core.tagLabel329_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host329 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags329_5, Erdos23Certificate90H8Core.tagOK329_5, Erdos23Certificate90H8Core.tagLabel329_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host329 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags329_6, Erdos23Certificate90H8Core.tagOK329_6, Erdos23Certificate90H8Core.tagLabel329_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host329 = 653129469444350420121600000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host329 tags4 tags5).trans Erdos23Certificate90H8Core.number329_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host329 = -86331803258450534400000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host329 Erdos23Certificate90H8Core.tags329_5 Erdos23Certificate90H8Core.tagOK329_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host329 tags5).trans (hs.trans Erdos23Certificate90H8Core.number329_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host329 = -1200834665755542171002880000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host329 tags6).trans Erdos23Certificate90H8Core.number329_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host329 = -487921853487605808015360000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host329 tags6).trans Erdos23Certificate90H8Core.number329_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host329 = 568183118044236501058560000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host329 tags6).trans Erdos23Certificate90H8Core.number329_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host329 = -187897002051212394544122831696384000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host329 tags6).trans Erdos23Certificate90H8Core.number329_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host329 = -149372883784136446156800000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host329 tags6).trans Erdos23Certificate90H8Core.number329_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host329 = -1743459707088999692968922614264320000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host329 tags6).trans Erdos23Certificate90H8Core.number329_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host329 = 1075166443443229849958400000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host329 tags6).trans Erdos23Certificate90H8Core.number329_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host329 = -648043707505202718704486428491878400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host329 Erdos23Certificate90H8Core.tags329_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host329 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number329_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host329 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host329 Erdos23Certificate90H8Core.tags329_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host329 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number329_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host329 = -11705652187410968460757716059750400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host329 Erdos23Certificate90H8Core.tags329_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host329 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number329_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host329 = 430860854705724229400682367884963840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host329 Erdos23Certificate90H8Core.tags329_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host329 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number329_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host329 = 266820757146903080511014509555292160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host329 Erdos23Certificate90H8Core.tags329_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host329 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number329_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host329 = 90410157459103710463651423261900800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host329 Erdos23Certificate90H8Core.tags329_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host329 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number329_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host329 = 292606696317513975784225550089297920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host329 Erdos23Certificate90H8Core.tags329_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host329 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number329_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host329 = -209804916125089730050877050053120000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host329 Erdos23Certificate90H8Core.tags329_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host329 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number329_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host329 = -361732153492244251280781492236881920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host329 Erdos23Certificate90H8Core.tags329_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host329 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number329_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host329 = -42050797383239834828923169086924800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host329 Erdos23Certificate90H8Core.tags329_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host329 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number329_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host329 = -153599855776709313217881552932044800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host329 Erdos23Certificate90H8Core.tags329_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host329 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number329_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host329 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host329 = 1905314719506674966593517433468556800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost329
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host329 = -262781828107129740141570561292800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host329).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
