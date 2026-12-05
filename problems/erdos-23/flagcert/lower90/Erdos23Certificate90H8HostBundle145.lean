import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost145Pairs
import Erdos23Certificate90H8CoreHost145Grams
import Erdos23Certificate90H8WideWindow135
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
import Erdos23Certificate90H8CoreHost146Pairs
import Erdos23Certificate90H8CoreHost146Grams
import Erdos23Certificate90H8CoreHost147Pairs
import Erdos23Certificate90H8CoreHost147Grams
import Erdos23Certificate90H8CoreHost148Pairs
import Erdos23Certificate90H8CoreHost148Grams
import Erdos23Certificate90H8CoreHost149Pairs
import Erdos23Certificate90H8CoreHost149Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked145 : score (matrix 8 0x9b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host145 = matrix 8 0x9b13 :=
    Erdos23Certificate90H8.padded_eq 0x9b13 Erdos23Certificate90H8Core.padding145 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host145 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host145 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags145_2, Erdos23Certificate90H8Core.tagOK145_2, Erdos23Certificate90H8Core.tagLabel145_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host145 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags145_3, Erdos23Certificate90H8Core.tagOK145_3, Erdos23Certificate90H8Core.tagLabel145_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host145 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags145_4, Erdos23Certificate90H8Core.tagOK145_4, Erdos23Certificate90H8Core.tagLabel145_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host145 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags145_5, Erdos23Certificate90H8Core.tagOK145_5, Erdos23Certificate90H8Core.tagLabel145_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host145 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags145_6, Erdos23Certificate90H8Core.tagOK145_6, Erdos23Certificate90H8Core.tagLabel145_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host145 = 287792309055079059517440000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host145 tags4 tags5).trans Erdos23Certificate90H8Core.number145_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host145 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host145 Erdos23Certificate90H8Core.tags145_5 Erdos23Certificate90H8Core.tagOK145_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host145 tags5).trans (hs.trans Erdos23Certificate90H8Core.number145_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host145 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host145 tags6).trans Erdos23Certificate90H8Core.number145_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host145 = -677882617174469362360320000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host145 tags6).trans Erdos23Certificate90H8Core.number145_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host145 = -759041310499090514058240000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host145 tags6).trans Erdos23Certificate90H8Core.number145_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host145 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host145 tags6).trans Erdos23Certificate90H8Core.number145_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host145 = -354391072229170271877120000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host145 tags6).trans Erdos23Certificate90H8Core.number145_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host145 = 975518072228693790720000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host145 tags6).trans Erdos23Certificate90H8Core.number145_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host145 = -253012828054673366507520000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host145 tags6).trans Erdos23Certificate90H8Core.number145_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host145 = -44312186167109855963611180408442880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host145 Erdos23Certificate90H8Core.tags145_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host145 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number145_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host145 = 41880003371161576477735588699207680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host145 Erdos23Certificate90H8Core.tags145_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host145 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number145_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host145 = 13310894472691621403197814435020800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host145 Erdos23Certificate90H8Core.tags145_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host145 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number145_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host145 = -133094052270318893217691912652943360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host145 Erdos23Certificate90H8Core.tags145_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host145 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number145_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host145 = -52347010495524519422593172508610560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host145 Erdos23Certificate90H8Core.tags145_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host145 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number145_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host145 = 12884890338878132670175952776396800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host145 Erdos23Certificate90H8Core.tags145_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host145 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number145_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host145 = -42226468223329033856372664264499200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host145 Erdos23Certificate90H8Core.tags145_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host145 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number145_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host145 = 481899770660382859116153331132170240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host145 Erdos23Certificate90H8Core.tags145_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host145 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number145_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host145 = -70783461554018547910411305580830720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host145 Erdos23Certificate90H8Core.tags145_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host145 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number145_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host145 = 47920008020119178969751708478003200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host145 Erdos23Certificate90H8Core.tags145_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host145 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number145_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host145 = 129219835195804564484324203157913600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host145 Erdos23Certificate90H8Core.tags145_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host145 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number145_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host145 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host145 = 1370944961549748114963098080921228800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost145
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host145 = -262815931610563781283555815385600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host145).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked146 : score (matrix 8 0x209b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host146 = matrix 8 0x209b13 :=
    Erdos23Certificate90H8.padded_eq 0x209b13 Erdos23Certificate90H8Core.padding146 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host146 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host146 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags146_2, Erdos23Certificate90H8Core.tagOK146_2, Erdos23Certificate90H8Core.tagLabel146_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host146 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags146_3, Erdos23Certificate90H8Core.tagOK146_3, Erdos23Certificate90H8Core.tagLabel146_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host146 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags146_4, Erdos23Certificate90H8Core.tagOK146_4, Erdos23Certificate90H8Core.tagLabel146_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host146 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags146_5, Erdos23Certificate90H8Core.tagOK146_5, Erdos23Certificate90H8Core.tagLabel146_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host146 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags146_6, Erdos23Certificate90H8Core.tagOK146_6, Erdos23Certificate90H8Core.tagLabel146_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host146 = 34455465890858273716224000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host146 tags4 tags5).trans Erdos23Certificate90H8Core.number146_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host146 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host146 Erdos23Certificate90H8Core.tags146_5 Erdos23Certificate90H8Core.tagOK146_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host146 tags5).trans (hs.trans Erdos23Certificate90H8Core.number146_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host146 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host146 tags6).trans Erdos23Certificate90H8Core.number146_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host146 = -130085880288990016849920000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host146 tags6).trans Erdos23Certificate90H8Core.number146_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host146 = -642057189344255444981760000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host146 tags6).trans Erdos23Certificate90H8Core.number146_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host146 = 2548690246217411982766080000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host146 tags6).trans Erdos23Certificate90H8Core.number146_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host146 = -621843609062650221434880000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host146 tags6).trans Erdos23Certificate90H8Core.number146_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host146 = -38697088506045770465280000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host146 tags6).trans Erdos23Certificate90H8Core.number146_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host146 = -74977763362471166883840000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host146 tags6).trans Erdos23Certificate90H8Core.number146_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host146 = -2565451445026383550122256744176107520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host146 Erdos23Certificate90H8Core.tags146_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host146 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number146_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host146 = -192700609168144054407392837242368000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host146 Erdos23Certificate90H8Core.tags146_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host146 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number146_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host146 = -19304187752985729176518895606169600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host146 symm Erdos23Certificate90H8Core.tags146_2 Erdos23Certificate90H8Core.tagOK146_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host146 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number146_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host146 = 766848651000886689163864273358254080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host146 Erdos23Certificate90H8Core.tags146_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host146 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number146_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host146 = -28980016506477998816596157381898240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host146 Erdos23Certificate90H8Core.tags146_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host146 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number146_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host146 = -106315571518647247185728116369305600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host146 symm Erdos23Certificate90H8Core.tags146_3 Erdos23Certificate90H8Core.tagOK146_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host146 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number146_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host146 = 296294195215489002907055516727091200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host146 Erdos23Certificate90H8Core.tags146_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host146 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number146_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host146 = 170068048723999692300813288377978880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host146 Erdos23Certificate90H8Core.tags146_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host146 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number146_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host146 = 96442849031942978875200213312675840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host146 Erdos23Certificate90H8Core.tags146_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host146 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number146_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host146 = -14126663605595548634869783135795200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host146 symm Erdos23Certificate90H8Core.tags146_3 Erdos23Certificate90H8Core.tagOK146_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host146 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number146_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host146 = -34003416979666698144893522303385600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host146 symm Erdos23Certificate90H8Core.tags146_3 Erdos23Certificate90H8Core.tagOK146_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host146 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number146_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host146 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host146 = 555481300382956278153322056778636800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost146
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host146 = -262684658768549221376707660392960 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host146).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked147 : score (matrix 8 0x409b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host147 = matrix 8 0x409b13 :=
    Erdos23Certificate90H8.padded_eq 0x409b13 Erdos23Certificate90H8Core.padding147 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host147 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host147 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags147_2, Erdos23Certificate90H8Core.tagOK147_2, Erdos23Certificate90H8Core.tagLabel147_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host147 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags147_3, Erdos23Certificate90H8Core.tagOK147_3, Erdos23Certificate90H8Core.tagLabel147_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host147 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags147_4, Erdos23Certificate90H8Core.tagOK147_4, Erdos23Certificate90H8Core.tagLabel147_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host147 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags147_5, Erdos23Certificate90H8Core.tagOK147_5, Erdos23Certificate90H8Core.tagLabel147_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host147 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags147_6, Erdos23Certificate90H8Core.tagOK147_6, Erdos23Certificate90H8Core.tagLabel147_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host147 = 454261609345582730216448000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host147 tags4 tags5).trans Erdos23Certificate90H8Core.number147_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host147 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host147 Erdos23Certificate90H8Core.tags147_5 Erdos23Certificate90H8Core.tagOK147_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host147 tags5).trans (hs.trans Erdos23Certificate90H8Core.number147_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host147 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host147 tags6).trans Erdos23Certificate90H8Core.number147_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host147 = -647211330417208244244480000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host147 tags6).trans Erdos23Certificate90H8Core.number147_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host147 = -299352287616903253877760000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host147 tags6).trans Erdos23Certificate90H8Core.number147_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host147 = -573498845985206142650880000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host147 tags6).trans Erdos23Certificate90H8Core.number147_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host147 = -20602376268193889326080000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host147 tags6).trans Erdos23Certificate90H8Core.number147_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host147 = -38697088506045770465280000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host147 tags6).trans Erdos23Certificate90H8Core.number147_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host147 = -111407279344101676615680000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host147 tags6).trans Erdos23Certificate90H8Core.number147_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host147 = -77557513040548939198161146264371200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host147 Erdos23Certificate90H8Core.tags147_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host147 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number147_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host147 = 128561966760762252832999499375523840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host147 Erdos23Certificate90H8Core.tags147_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host147 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number147_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host147 = 13336317323961294827018456211456000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host147 symm Erdos23Certificate90H8Core.tags147_2 Erdos23Certificate90H8Core.tagOK147_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host147 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number147_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host147 = 110956099902605153678490291281940480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host147 Erdos23Certificate90H8Core.tags147_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host147 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number147_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host147 = -143226301228176067758938475228764160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host147 Erdos23Certificate90H8Core.tags147_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host147 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number147_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host147 = 22751863687248622191005140918425600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host147 symm Erdos23Certificate90H8Core.tags147_3 Erdos23Certificate90H8Core.tagOK147_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host147 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number147_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host147 = -6937165483818597146360099958865920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host147 Erdos23Certificate90H8Core.tags147_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host147 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number147_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host147 = 343271500989763541769954671624847360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host147 Erdos23Certificate90H8Core.tags147_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host147 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number147_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host147 = 44027093915835950837936014883927040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host147 Erdos23Certificate90H8Core.tags147_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host147 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number147_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host147 = 68762581279052074768053864299520000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host147 symm Erdos23Certificate90H8Core.tags147_3 Erdos23Certificate90H8Core.tagOK147_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host147 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number147_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host147 = 30168508612202347541260017932697600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host147 symm Erdos23Certificate90H8Core.tags147_3 Erdos23Certificate90H8Core.tagOK147_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host147 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number147_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host147 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host147 = 702129896756608402634492574862905600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost147
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host147 = -262749316580209985961190060757760 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host147).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked148 : score (matrix 8 0x1009b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host148 = matrix 8 0x1009b13 :=
    Erdos23Certificate90H8.padded_eq 0x1009b13 Erdos23Certificate90H8Core.padding148 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host148 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host148 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags148_2, Erdos23Certificate90H8Core.tagOK148_2, Erdos23Certificate90H8Core.tagLabel148_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host148 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags148_3, Erdos23Certificate90H8Core.tagOK148_3, Erdos23Certificate90H8Core.tagLabel148_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host148 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags148_4, Erdos23Certificate90H8Core.tagOK148_4, Erdos23Certificate90H8Core.tagLabel148_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host148 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags148_5, Erdos23Certificate90H8Core.tagOK148_5, Erdos23Certificate90H8Core.tagLabel148_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host148 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags148_6, Erdos23Certificate90H8Core.tagOK148_6, Erdos23Certificate90H8Core.tagLabel148_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host148 = -271205015560021172754432000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host148 tags4 tags5).trans Erdos23Certificate90H8Core.number148_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host148 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host148 Erdos23Certificate90H8Core.tags148_5 Erdos23Certificate90H8Core.tagOK148_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host148 tags5).trans (hs.trans Erdos23Certificate90H8Core.number148_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host148 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host148 tags6).trans Erdos23Certificate90H8Core.number148_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host148 = -130946072010253210529280000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host148 tags6).trans Erdos23Certificate90H8Core.number148_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host148 = -19763876515986242196480000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host148 tags6).trans Erdos23Certificate90H8Core.number148_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host148 = -430602056115742778319360000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host148 tags6).trans Erdos23Certificate90H8Core.number148_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host148 = -933186275500033755002880000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host148 tags6).trans Erdos23Certificate90H8Core.number148_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host148 = 21858519031808407280640000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host148 tags6).trans Erdos23Certificate90H8Core.number148_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host148 = -11982874904686869843658982151168000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host148 tags6).trans Erdos23Certificate90H8Core.number148_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host148 = 38331849456322151947800498725483520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host148 Erdos23Certificate90H8Core.tags148_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host148 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number148_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host148 = 378446226003812548809973311687475200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host148 Erdos23Certificate90H8Core.tags148_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host148 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number148_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host148 = 75440993565486172653843005045145600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host148 symm Erdos23Certificate90H8Core.tags148_2 Erdos23Certificate90H8Core.tagOK148_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host148 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number148_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host148 = 341732895818799344967157777653104640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host148 Erdos23Certificate90H8Core.tags148_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host148 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number148_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host148 = 4560155167657258181519309931448320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host148 Erdos23Certificate90H8Core.tags148_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host148 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number148_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host148 = 61295980927674135602025565799731200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host148 symm Erdos23Certificate90H8Core.tags148_3 Erdos23Certificate90H8Core.tagOK148_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host148 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number148_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host148 = 357595049030036487252400072428687360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host148 Erdos23Certificate90H8Core.tags148_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host148 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number148_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host148 = 324451838139336276197014565718958080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host148 Erdos23Certificate90H8Core.tags148_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host148 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number148_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host148 = -2838988681250717656852749504038400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host148 Erdos23Certificate90H8Core.tags148_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host148 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number148_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host148 = 131725814601622749367737477209702400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host148 symm Erdos23Certificate90H8Core.tags148_3 Erdos23Certificate90H8Core.tagOK148_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host148 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number148_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host148 = -48271042806211288839363160198348800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host148 symm Erdos23Certificate90H8Core.tags148_3 Erdos23Certificate90H8Core.tagOK148_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host148 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number148_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host148 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host148 = 113093951175863733587074561622131200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost148
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host148 = -262929175766769295120746031687680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host148).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked149 : score (matrix 8 0x4009b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host149 = matrix 8 0x4009b13 :=
    Erdos23Certificate90H8.padded_eq 0x4009b13 Erdos23Certificate90H8Core.padding149 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host149 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host149 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags149_2, Erdos23Certificate90H8Core.tagOK149_2, Erdos23Certificate90H8Core.tagLabel149_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host149 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags149_3, Erdos23Certificate90H8Core.tagOK149_3, Erdos23Certificate90H8Core.tagLabel149_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host149 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags149_4, Erdos23Certificate90H8Core.tagOK149_4, Erdos23Certificate90H8Core.tagLabel149_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host149 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags149_5, Erdos23Certificate90H8Core.tagOK149_5, Erdos23Certificate90H8Core.tagLabel149_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host149 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags149_6, Erdos23Certificate90H8Core.tagOK149_6, Erdos23Certificate90H8Core.tagLabel149_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host149 = -930597623548080637298688000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host149 tags4 tags5).trans Erdos23Certificate90H8Core.number149_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host149 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host149 Erdos23Certificate90H8Core.tags149_5 Erdos23Certificate90H8Core.tagOK149_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host149 tags5).trans (hs.trans Erdos23Certificate90H8Core.number149_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host149 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host149 tags6).trans Erdos23Certificate90H8Core.number149_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host149 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host149 tags6).trans Erdos23Certificate90H8Core.number149_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host149 = -1282509911610243901347840000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host149 tags6).trans Erdos23Certificate90H8Core.number149_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host149 = -843636772434166614652211593675776000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host149 tags6).trans Erdos23Certificate90H8Core.number149_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host149 = -579263117387099800596480000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host149 tags6).trans Erdos23Certificate90H8Core.number149_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host149 = -38697088506045770465280000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host149 tags6).trans Erdos23Certificate90H8Core.number149_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host149 = -134259356814822654750720000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host149 tags6).trans Erdos23Certificate90H8Core.number149_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host149 = 2454555924755961358684619021830225920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host149 Erdos23Certificate90H8Core.tags149_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host149 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number149_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host149 = 276318796727554594161524111936471040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host149 Erdos23Certificate90H8Core.tags149_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host149 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number149_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host149 = 70705194643017174786187959101030400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host149 symm Erdos23Certificate90H8Core.tags149_2 Erdos23Certificate90H8Core.tagOK149_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host149 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number149_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host149 = 82271954559341340640640618436648960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host149 Erdos23Certificate90H8Core.tags149_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host149 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number149_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host149 = -33078875527616684709858971493212160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host149 Erdos23Certificate90H8Core.tags149_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host149 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number149_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host149 = 230706332202045370230390771163238400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host149 symm Erdos23Certificate90H8Core.tags149_3 Erdos23Certificate90H8Core.tagOK149_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host149 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number149_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host149 = 79827829572619667511702473529139200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host149 Erdos23Certificate90H8Core.tags149_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host149 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number149_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host149 = 59021700932225740296073278269030400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host149 Erdos23Certificate90H8Core.tags149_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host149 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number149_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host149 = 17560018408939314802862869031731200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host149 Erdos23Certificate90H8Core.tags149_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host149 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number149_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host149 = 273339615846512639684486112606720000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host149 symm Erdos23Certificate90H8Core.tags149_3 Erdos23Certificate90H8Core.tagOK149_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host149 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number149_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host149 = -34118396367979580484572704967884800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host149 symm Erdos23Certificate90H8Core.tags149_3 Erdos23Certificate90H8Core.tagOK149_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host149 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number149_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host149 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host149 = 331591126150944390904763457750220800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost149
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host149 = -262648396894052602400596482416640 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host149).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
