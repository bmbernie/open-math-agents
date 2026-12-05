import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost390Pairs
import Erdos23Certificate90H8CoreHost390Grams
import Erdos23Certificate90H8WideWindow390
import Erdos23Certificate90H8CoreHost391Pairs
import Erdos23Certificate90H8CoreHost391Grams
import Erdos23Certificate90H8CoreHost392Pairs
import Erdos23Certificate90H8CoreHost392Grams
import Erdos23Certificate90H8CoreHost393Pairs
import Erdos23Certificate90H8CoreHost393Grams
import Erdos23Certificate90H8CoreHost394Pairs
import Erdos23Certificate90H8CoreHost394Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked390 : score (matrix 8 0x900e5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host390 = matrix 8 0x900e5b3 :=
    Erdos23Certificate90H8.padded_eq 0x900e5b3 Erdos23Certificate90H8Core.padding390 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host390 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host390 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags390_2, Erdos23Certificate90H8Core.tagOK390_2, Erdos23Certificate90H8Core.tagLabel390_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host390 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags390_3, Erdos23Certificate90H8Core.tagOK390_3, Erdos23Certificate90H8Core.tagLabel390_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host390 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags390_4, Erdos23Certificate90H8Core.tagOK390_4, Erdos23Certificate90H8Core.tagLabel390_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host390 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags390_5, Erdos23Certificate90H8Core.tagOK390_5, Erdos23Certificate90H8Core.tagLabel390_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host390 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags390_6, Erdos23Certificate90H8Core.tagOK390_6, Erdos23Certificate90H8Core.tagLabel390_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host390 = -3259113975483295144900608000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host390 tags4 tags5).trans Erdos23Certificate90H8Core.number390_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host390 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host390 Erdos23Certificate90H8Core.tags390_5 Erdos23Certificate90H8Core.tagOK390_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host390 tags5).trans (hs.trans Erdos23Certificate90H8Core.number390_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host390 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host390 tags6).trans Erdos23Certificate90H8Core.number390_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host390 = 190264190410673766284048543056896000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host390 tags6).trans Erdos23Certificate90H8Core.number390_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host390 = -61132987081118235064320000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host390 tags6).trans Erdos23Certificate90H8Core.number390_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host390 = 617574729836044224907466321903616000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host390 tags6).trans Erdos23Certificate90H8Core.number390_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host390 = -1871467753665859958568960000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host390 tags6).trans Erdos23Certificate90H8Core.number390_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host390 = 9842361926182551726428160000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host390 tags6).trans Erdos23Certificate90H8Core.number390_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host390 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host390 tags6).trans Erdos23Certificate90H8Core.number390_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host390 = -265267963709810272927850956306974720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host390 Erdos23Certificate90H8Core.tags390_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host390 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number390_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host390 = -351049143912639498971150224086466560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host390 Erdos23Certificate90H8Core.tags390_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host390 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number390_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host390 = 12657424314455548187322233099059200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host390 Erdos23Certificate90H8Core.tags390_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host390 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number390_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host390 = -1391087960571533115711341462502481920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host390 Erdos23Certificate90H8Core.tags390_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host390 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number390_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host390 = 894404537014577832401844449920020480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host390 Erdos23Certificate90H8Core.tags390_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host390 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number390_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host390 = -157435247073592971144099569701785600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host390 Erdos23Certificate90H8Core.tags390_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host390 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number390_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host390 = -530460888049061978959961669230387200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host390 Erdos23Certificate90H8Core.tags390_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host390 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number390_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host390 = -805441528655771694801337261647544320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host390 Erdos23Certificate90H8Core.tags390_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host390 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number390_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host390 = 111402070364167320300172166877788160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host390 Erdos23Certificate90H8Core.tags390_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host390 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number390_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host390 = -69213248021962227216542778978508800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host390 Erdos23Certificate90H8Core.tags390_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host390 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number390_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host390 = 325073952705482501374620538026393600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host390 Erdos23Certificate90H8Core.tags390_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host390 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number390_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host390 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host390 = -3232330518948004775927166218354476800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost390
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host390 = -262384344696954309703887924852480 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host390).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked391 : score (matrix 8 0x365b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host391 = matrix 8 0x365b3 :=
    Erdos23Certificate90H8.padded_eq 0x365b3 Erdos23Certificate90H8Core.padding391 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host391 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host391 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags391_2, Erdos23Certificate90H8Core.tagOK391_2, Erdos23Certificate90H8Core.tagLabel391_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host391 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags391_3, Erdos23Certificate90H8Core.tagOK391_3, Erdos23Certificate90H8Core.tagLabel391_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host391 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags391_4, Erdos23Certificate90H8Core.tagOK391_4, Erdos23Certificate90H8Core.tagLabel391_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host391 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags391_5, Erdos23Certificate90H8Core.tagOK391_5, Erdos23Certificate90H8Core.tagLabel391_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host391 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags391_6, Erdos23Certificate90H8Core.tagOK391_6, Erdos23Certificate90H8Core.tagLabel391_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host391 = -774558904210526770384896000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host391 tags4 tags5).trans Erdos23Certificate90H8Core.number391_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host391 = 21582950814612633600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host391 Erdos23Certificate90H8Core.tags391_5 Erdos23Certificate90H8Core.tagOK391_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host391 tags5).trans (hs.trans Erdos23Certificate90H8Core.number391_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host391 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host391 tags6).trans Erdos23Certificate90H8Core.number391_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host391 = -296371072295957038786560000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host391 tags6).trans Erdos23Certificate90H8Core.number391_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host391 = 123605554619597783040000000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host391 tags6).trans Erdos23Certificate90H8Core.number391_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host391 = -1580869774502525724764208983000064000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host391 tags6).trans Erdos23Certificate90H8Core.number391_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host391 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host391 tags6).trans Erdos23Certificate90H8Core.number391_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host391 = -1286384713299620779218999898065408000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host391 tags6).trans Erdos23Certificate90H8Core.number391_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host391 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host391 tags6).trans Erdos23Certificate90H8Core.number391_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host391 = 1154881055756182239083349802722908160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host391 Erdos23Certificate90H8Core.tags391_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host391 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number391_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host391 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host391 Erdos23Certificate90H8Core.tags391_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host391 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number391_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host391 = 30589734670265643252269574227558400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host391 Erdos23Certificate90H8Core.tags391_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host391 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number391_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host391 = 709396636445831403075934728084049920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host391 Erdos23Certificate90H8Core.tags391_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host391 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number391_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host391 = -201238230462934039822161916483645440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host391 Erdos23Certificate90H8Core.tags391_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host391 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number391_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host391 = -18595098174069040439416614135091200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host391 Erdos23Certificate90H8Core.tags391_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host391 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number391_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host391 = 1833111868574556605243523809099612160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host391 Erdos23Certificate90H8Core.tags391_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host391 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number391_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host391 = -1715255578931064604726096314185195520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host391 Erdos23Certificate90H8Core.tags391_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host391 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number391_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host391 = 18973989842487649223175537038438400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host391 Erdos23Certificate90H8Core.tags391_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host391 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number391_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host391 = -172548153477441742970168780126515200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host391 Erdos23Certificate90H8Core.tags391_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host391 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number391_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host391 = 355623892839083556004345438194892800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host391 Erdos23Certificate90H8Core.tags391_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host391 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number391_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host391 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host391 = -1410574725716161527782645647520966400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost391
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host391 = -3208630567507683756372555264149425920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host391).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked392 : score (matrix 8 0x2365b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host392 = matrix 8 0x2365b3 :=
    Erdos23Certificate90H8.padded_eq 0x2365b3 Erdos23Certificate90H8Core.padding392 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host392 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host392 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags392_2, Erdos23Certificate90H8Core.tagOK392_2, Erdos23Certificate90H8Core.tagLabel392_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host392 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags392_3, Erdos23Certificate90H8Core.tagOK392_3, Erdos23Certificate90H8Core.tagLabel392_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host392 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags392_4, Erdos23Certificate90H8Core.tagOK392_4, Erdos23Certificate90H8Core.tagLabel392_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host392 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags392_5, Erdos23Certificate90H8Core.tagOK392_5, Erdos23Certificate90H8Core.tagLabel392_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host392 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags392_6, Erdos23Certificate90H8Core.tagOK392_6, Erdos23Certificate90H8Core.tagLabel392_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host392 = -759210561842492331500544000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host392 tags4 tags5).trans Erdos23Certificate90H8Core.number392_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host392 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host392 Erdos23Certificate90H8Core.tags392_5 Erdos23Certificate90H8Core.tagOK392_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host392 tags5).trans (hs.trans Erdos23Certificate90H8Core.number392_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host392 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host392 tags6).trans Erdos23Certificate90H8Core.number392_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host392 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host392 tags6).trans Erdos23Certificate90H8Core.number392_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host392 = 8550314880036312176640000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host392 tags6).trans Erdos23Certificate90H8Core.number392_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host392 = -1023583597746281710364077530319872000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host392 tags6).trans Erdos23Certificate90H8Core.number392_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host392 = 47432947892985797345280000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host392 tags6).trans Erdos23Certificate90H8Core.number392_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host392 = 4448522337450742252339301020718592000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host392 tags6).trans Erdos23Certificate90H8Core.number392_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host392 = 24996812655199345551360000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host392 tags6).trans Erdos23Certificate90H8Core.number392_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host392 = 33144246805075591129455183727380480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host392 Erdos23Certificate90H8Core.tags392_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host392 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number392_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host392 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host392 Erdos23Certificate90H8Core.tags392_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host392 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number392_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host392 = -71609454081386603462443340036505600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host392 Erdos23Certificate90H8Core.tags392_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host392 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number392_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host392 = 203789075418087876991456145272995840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host392 Erdos23Certificate90H8Core.tags392_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host392 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number392_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host392 = -415244737087885152111211199970447360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host392 Erdos23Certificate90H8Core.tags392_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host392 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number392_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host392 = -3194202346945253425100328742656000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host392 Erdos23Certificate90H8Core.tags392_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host392 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number392_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host392 = -640886894236830144291168355638497280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host392 Erdos23Certificate90H8Core.tags392_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host392 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number392_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host392 = 249536666536382856717749617556152320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host392 Erdos23Certificate90H8Core.tags392_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host392 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number392_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host392 = -22810865639299087052095381232133120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host392 Erdos23Certificate90H8Core.tags392_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host392 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number392_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host392 = -10366179397979043526542736849152000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host392 Erdos23Certificate90H8Core.tags392_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host392 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number392_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host392 = -191569506282407731727795263635456000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host392 Erdos23Certificate90H8Core.tags392_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host392 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number392_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host392 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host392 = -1877758415552444035420810206954316800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost392
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host392 = -262012575441060630546376103915520 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host392).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked393 : score (matrix 8 0x4365b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host393 = matrix 8 0x4365b3 :=
    Erdos23Certificate90H8.padded_eq 0x4365b3 Erdos23Certificate90H8Core.padding393 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host393 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host393 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags393_2, Erdos23Certificate90H8Core.tagOK393_2, Erdos23Certificate90H8Core.tagLabel393_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host393 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags393_3, Erdos23Certificate90H8Core.tagOK393_3, Erdos23Certificate90H8Core.tagLabel393_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host393 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags393_4, Erdos23Certificate90H8Core.tagOK393_4, Erdos23Certificate90H8Core.tagLabel393_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host393 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags393_5, Erdos23Certificate90H8Core.tagOK393_5, Erdos23Certificate90H8Core.tagLabel393_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host393 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags393_6, Erdos23Certificate90H8Core.tagOK393_6, Erdos23Certificate90H8Core.tagLabel393_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host393 = -1593434437293210987847680000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host393 tags4 tags5).trans Erdos23Certificate90H8Core.number393_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host393 = 12949770488767580160000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host393 Erdos23Certificate90H8Core.tags393_5 Erdos23Certificate90H8Core.tagOK393_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host393 tags5).trans (hs.trans Erdos23Certificate90H8Core.number393_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host393 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host393 tags6).trans Erdos23Certificate90H8Core.number393_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host393 = -23697553607733600967680000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host393 tags6).trans Erdos23Certificate90H8Core.number393_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host393 = 1106533682928720256573440000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host393 tags6).trans Erdos23Certificate90H8Core.number393_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host393 = 3387728506931647980167139682549248000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host393 tags6).trans Erdos23Certificate90H8Core.number393_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host393 = -118872717317016624783360000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host393 tags6).trans Erdos23Certificate90H8Core.number393_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host393 = -1549152386059755541112031652365312000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host393 tags6).trans Erdos23Certificate90H8Core.number393_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host393 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host393 tags6).trans Erdos23Certificate90H8Core.number393_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host393 = 3016507212055887567076709675182080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host393 Erdos23Certificate90H8Core.tags393_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host393 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number393_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host393 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host393 Erdos23Certificate90H8Core.tags393_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host393 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number393_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host393 = -28490443326376677275174693122867200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host393 Erdos23Certificate90H8Core.tags393_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host393 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number393_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host393 = -376592735353773737502616046636113920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host393 Erdos23Certificate90H8Core.tags393_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host393 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number393_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host393 = 631004270769181442842917758303846400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host393 Erdos23Certificate90H8Core.tags393_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host393 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number393_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host393 = 333531093374245776605098454493696000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host393 Erdos23Certificate90H8Core.tags393_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host393 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number393_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host393 = -359448876937259667942994812162723840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host393 Erdos23Certificate90H8Core.tags393_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host393 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number393_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host393 = -775235295779591025137733228717281280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host393 Erdos23Certificate90H8Core.tags393_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host393 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number393_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host393 = -24213238686653207912486667570493440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host393 Erdos23Certificate90H8Core.tags393_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host393 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number393_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host393 = -208477295507958348972266005203302400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host393 Erdos23Certificate90H8Core.tags393_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host393 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number393_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host393 = 266069220006363158437278055229030400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host393 Erdos23Certificate90H8Core.tags393_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host393 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number393_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host393 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host393 = -683480665391828063040360236571321600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost393
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host393 = -262593550175400141432682098412800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host393).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked394 : score (matrix 8 0xc365b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host394 = matrix 8 0xc365b3 :=
    Erdos23Certificate90H8.padded_eq 0xc365b3 Erdos23Certificate90H8Core.padding394 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host394 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host394 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags394_2, Erdos23Certificate90H8Core.tagOK394_2, Erdos23Certificate90H8Core.tagLabel394_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host394 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags394_3, Erdos23Certificate90H8Core.tagOK394_3, Erdos23Certificate90H8Core.tagLabel394_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host394 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags394_4, Erdos23Certificate90H8Core.tagOK394_4, Erdos23Certificate90H8Core.tagLabel394_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host394 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags394_5, Erdos23Certificate90H8Core.tagOK394_5, Erdos23Certificate90H8Core.tagLabel394_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host394 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags394_6, Erdos23Certificate90H8Core.tagOK394_6, Erdos23Certificate90H8Core.tagLabel394_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host394 = -2060507479788564874518528000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host394 tags4 tags5).trans Erdos23Certificate90H8Core.number394_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host394 = 4316590162922526720000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host394 Erdos23Certificate90H8Core.tags394_5 Erdos23Certificate90H8Core.tagOK394_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host394 tags5).trans (hs.trans Erdos23Certificate90H8Core.number394_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host394 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host394 tags6).trans Erdos23Certificate90H8Core.number394_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host394 = 34485228481072772874240000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host394 tags6).trans Erdos23Certificate90H8Core.number394_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host394 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host394 tags6).trans Erdos23Certificate90H8Core.number394_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host394 = 3197867090526692005847040000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host394 tags6).trans Erdos23Certificate90H8Core.number394_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host394 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host394 tags6).trans Erdos23Certificate90H8Core.number394_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host394 = -4968737904214339417029405988606464000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host394 tags6).trans Erdos23Certificate90H8Core.number394_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host394 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host394 tags6).trans Erdos23Certificate90H8Core.number394_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host394 = -955327233073739127717213270173675520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host394 Erdos23Certificate90H8Core.tags394_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host394 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number394_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host394 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host394 Erdos23Certificate90H8Core.tags394_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host394 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number394_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host394 = -16875202520927991037995696173875200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host394 Erdos23Certificate90H8Core.tags394_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host394 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number394_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host394 = 747317991012998660761127018892042240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host394 Erdos23Certificate90H8Core.tags394_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host394 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number394_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host394 = 1495786296493430204461898635241349120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host394 Erdos23Certificate90H8Core.tags394_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host394 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number394_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host394 = 348832976192709086565910985613004800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host394 Erdos23Certificate90H8Core.tags394_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host394 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number394_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host394 = 1977262943868746395517923144337940480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host394 Erdos23Certificate90H8Core.tags394_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host394 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number394_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host394 = 1280626472173342672269072748811059200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host394 Erdos23Certificate90H8Core.tags394_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host394 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number394_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host394 = -67851690690147525348218256021350400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host394 Erdos23Certificate90H8Core.tags394_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host394 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number394_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host394 = 275868520962088756628192223021926400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host394 Erdos23Certificate90H8Core.tags394_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host394 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number394_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host394 = 71923983863566135826779502601830400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host394 Erdos23Certificate90H8Core.tags394_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host394 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number394_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host394 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host394 = -1365251104607663376375634785838060800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost394
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host394 = -262521157813094554811738294273280 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host394).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
