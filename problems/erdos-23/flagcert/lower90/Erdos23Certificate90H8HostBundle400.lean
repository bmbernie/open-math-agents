import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost400Pairs
import Erdos23Certificate90H8CoreHost400Grams
import Erdos23Certificate90H8WideWindow390
import Erdos23Certificate90H8CoreHost401Pairs
import Erdos23Certificate90H8CoreHost401Grams
import Erdos23Certificate90H8CoreHost402Pairs
import Erdos23Certificate90H8CoreHost402Grams
import Erdos23Certificate90H8CoreHost403Pairs
import Erdos23Certificate90H8CoreHost403Grams
import Erdos23Certificate90H8CoreHost404Pairs
import Erdos23Certificate90H8CoreHost404Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked400 : score (matrix 8 0x92365b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host400 = matrix 8 0x92365b3 :=
    Erdos23Certificate90H8.padded_eq 0x92365b3 Erdos23Certificate90H8Core.padding400 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host400 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host400 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags400_2, Erdos23Certificate90H8Core.tagOK400_2, Erdos23Certificate90H8Core.tagLabel400_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host400 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags400_3, Erdos23Certificate90H8Core.tagOK400_3, Erdos23Certificate90H8Core.tagLabel400_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host400 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags400_4, Erdos23Certificate90H8Core.tagOK400_4, Erdos23Certificate90H8Core.tagLabel400_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host400 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags400_5, Erdos23Certificate90H8Core.tagOK400_5, Erdos23Certificate90H8Core.tagLabel400_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host400 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags400_6, Erdos23Certificate90H8Core.tagOK400_6, Erdos23Certificate90H8Core.tagLabel400_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host400 = -4861343371914472633344000000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host400 tags4 tags5).trans Erdos23Certificate90H8Core.number400_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host400 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host400 Erdos23Certificate90H8Core.tags400_5 Erdos23Certificate90H8Core.tagOK400_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host400 tags5).trans (hs.trans Erdos23Certificate90H8Core.number400_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host400 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host400 tags6).trans Erdos23Certificate90H8Core.number400_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host400 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host400 tags6).trans Erdos23Certificate90H8Core.number400_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host400 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host400 tags6).trans Erdos23Certificate90H8Core.number400_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host400 = -695062744945411098009600000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host400 tags6).trans Erdos23Certificate90H8Core.number400_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host400 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host400 tags6).trans Erdos23Certificate90H8Core.number400_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host400 = 10240071747009575286281147660740608000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host400 tags6).trans Erdos23Certificate90H8Core.number400_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host400 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host400 tags6).trans Erdos23Certificate90H8Core.number400_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host400 = -520372102149483927801113095228293120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host400 Erdos23Certificate90H8Core.tags400_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host400 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number400_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host400 = 300536033380779803552962644702412800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host400 Erdos23Certificate90H8Core.tags400_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host400 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number400_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host400 = -176612258244627534770582029133414400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host400 Erdos23Certificate90H8Core.tags400_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host400 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number400_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host400 = 546075011996225490106532710577111040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host400 Erdos23Certificate90H8Core.tags400_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host400 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number400_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host400 = 794698782213110120869704609855651840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host400 Erdos23Certificate90H8Core.tags400_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host400 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number400_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host400 = 191641027827818737651108323962880000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host400 Erdos23Certificate90H8Core.tags400_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host400 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number400_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host400 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host400 Erdos23Certificate90H8Core.tags400_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host400 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number400_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host400 = -790653547804541546207688818140938240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host400 Erdos23Certificate90H8Core.tags400_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host400 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number400_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host400 = 13880161444673403520357497114808320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host400 Erdos23Certificate90H8Core.tags400_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host400 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number400_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host400 = 302817767501376768928970288496844800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host400 Erdos23Certificate90H8Core.tags400_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host400 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number400_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host400 = -32011358225562874903991222521036800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host400 Erdos23Certificate90H8Core.tags400_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host400 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number400_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host400 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host400 = -5313927284754282515290362485799168000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost400
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host400 = -262136664822519416553915372533760 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host400).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked401 : score (matrix 8 0xc0365b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host401 = matrix 8 0xc0365b3 :=
    Erdos23Certificate90H8.padded_eq 0xc0365b3 Erdos23Certificate90H8Core.padding401 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host401 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host401 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags401_2, Erdos23Certificate90H8Core.tagOK401_2, Erdos23Certificate90H8Core.tagLabel401_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host401 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags401_3, Erdos23Certificate90H8Core.tagOK401_3, Erdos23Certificate90H8Core.tagLabel401_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host401 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags401_4, Erdos23Certificate90H8Core.tagOK401_4, Erdos23Certificate90H8Core.tagLabel401_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host401 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags401_5, Erdos23Certificate90H8Core.tagOK401_5, Erdos23Certificate90H8Core.tagLabel401_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host401 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags401_6, Erdos23Certificate90H8Core.tagOK401_6, Erdos23Certificate90H8Core.tagLabel401_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host401 = -2303901921268790489687040000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host401 tags4 tags5).trans Erdos23Certificate90H8Core.number401_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host401 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host401 Erdos23Certificate90H8Core.tags401_5 Erdos23Certificate90H8Core.tagOK401_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host401 tags5).trans (hs.trans Erdos23Certificate90H8Core.number401_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host401 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host401 tags6).trans Erdos23Certificate90H8Core.number401_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host401 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host401 tags6).trans Erdos23Certificate90H8Core.number401_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host401 = -44610558140275468830720000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host401 tags6).trans Erdos23Certificate90H8Core.number401_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host401 = 848381173228588131838847643651072000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host401 tags6).trans Erdos23Certificate90H8Core.number401_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host401 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host401 tags6).trans Erdos23Certificate90H8Core.number401_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host401 = 4461176361252010429716581020718592000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host401 tags6).trans Erdos23Certificate90H8Core.number401_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host401 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host401 tags6).trans Erdos23Certificate90H8Core.number401_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host401 = 54340639121272342252351777503713280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host401 Erdos23Certificate90H8Core.tags401_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host401 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number401_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host401 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host401 Erdos23Certificate90H8Core.tags401_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host401 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number401_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host401 = 22487508703967082422338302802329600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host401 Erdos23Certificate90H8Core.tags401_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host401 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number401_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host401 = -611243298506770327385638697235087360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host401 Erdos23Certificate90H8Core.tags401_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host401 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number401_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host401 = -706202111946507109178075163771863040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host401 Erdos23Certificate90H8Core.tags401_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host401 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number401_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host401 = -176348302320910011865823997898905600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host401 Erdos23Certificate90H8Core.tags401_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host401 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number401_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host401 = -71629799463438753636514802980454400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host401 Erdos23Certificate90H8Core.tags401_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host401 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number401_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host401 = 506495875015250691235134481676206080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host401 Erdos23Certificate90H8Core.tags401_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host401 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number401_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host401 = 2200123333308685165711919948620800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host401 Erdos23Certificate90H8Core.tags401_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host401 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number401_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host401 = -173653635820401206240728943710771200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host401 Erdos23Certificate90H8Core.tags401_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host401 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number401_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host401 = 35947924237145908495145569900953600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host401 Erdos23Certificate90H8Core.tags401_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host401 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number401_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host401 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host401 = -1843702435934284034208277576503705600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost401
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host401 = -262458509834129906708465899299840 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host401).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked402 : score (matrix 8 0xce5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host402 = matrix 8 0xce5b3 :=
    Erdos23Certificate90H8.padded_eq 0xce5b3 Erdos23Certificate90H8Core.padding402 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host402 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host402 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags402_2, Erdos23Certificate90H8Core.tagOK402_2, Erdos23Certificate90H8Core.tagLabel402_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host402 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags402_3, Erdos23Certificate90H8Core.tagOK402_3, Erdos23Certificate90H8Core.tagLabel402_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host402 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags402_4, Erdos23Certificate90H8Core.tagOK402_4, Erdos23Certificate90H8Core.tagLabel402_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host402 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags402_5, Erdos23Certificate90H8Core.tagOK402_5, Erdos23Certificate90H8Core.tagLabel402_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host402 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags402_6, Erdos23Certificate90H8Core.tagOK402_6, Erdos23Certificate90H8Core.tagLabel402_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host402 = -2632358120749416596275200000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host402 tags4 tags5).trans Erdos23Certificate90H8Core.number402_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host402 = 12949770488767580160000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host402 Erdos23Certificate90H8Core.tags402_5 Erdos23Certificate90H8Core.tagOK402_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host402 tags5).trans (hs.trans Erdos23Certificate90H8Core.number402_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host402 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host402 tags6).trans Erdos23Certificate90H8Core.number402_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host402 = -456783031086623201157120000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host402 tags6).trans Erdos23Certificate90H8Core.number402_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host402 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host402 tags6).trans Erdos23Certificate90H8Core.number402_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host402 = -5186922677608373674818457491855360000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host402 tags6).trans Erdos23Certificate90H8Core.number402_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host402 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host402 tags6).trans Erdos23Certificate90H8Core.number402_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host402 = -4456848073668056853623423416811520000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host402 tags6).trans Erdos23Certificate90H8Core.number402_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host402 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host402 tags6).trans Erdos23Certificate90H8Core.number402_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host402 = 3766725238771340173678085157796577280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host402 Erdos23Certificate90H8Core.tags402_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host402 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number402_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host402 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host402 Erdos23Certificate90H8Core.tags402_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host402 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number402_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host402 = 9475276507837490254441360726425600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host402 Erdos23Certificate90H8Core.tags402_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host402 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number402_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host402 = 7655913323783099531196984650814750720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host402 Erdos23Certificate90H8Core.tags402_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host402 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number402_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host402 = 68211659298516447427190267137966080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host402 Erdos23Certificate90H8Core.tags402_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host402 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number402_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host402 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host402 Erdos23Certificate90H8Core.tags402_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host402 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number402_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host402 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host402 Erdos23Certificate90H8Core.tags402_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host402 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number402_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host402 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host402 Erdos23Certificate90H8Core.tags402_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host402 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number402_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host402 = -166603234683269764832106835476172800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host402 Erdos23Certificate90H8Core.tags402_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host402 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number402_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host402 = -319408237568261178901775852173209600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host402 Erdos23Certificate90H8Core.tags402_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host402 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number402_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host402 = 710254105028106336476482884009984000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host402 Erdos23Certificate90H8Core.tags402_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host402 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number402_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host402 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host402 = 995130958715898698506737713457715200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost402
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host402 = -263042770435011908161562372843520 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host402).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked403 : score (matrix 8 0x2ce5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host403 = matrix 8 0x2ce5b3 :=
    Erdos23Certificate90H8.padded_eq 0x2ce5b3 Erdos23Certificate90H8Core.padding403 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host403 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host403 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags403_2, Erdos23Certificate90H8Core.tagOK403_2, Erdos23Certificate90H8Core.tagLabel403_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host403 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags403_3, Erdos23Certificate90H8Core.tagOK403_3, Erdos23Certificate90H8Core.tagLabel403_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host403 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags403_4, Erdos23Certificate90H8Core.tagOK403_4, Erdos23Certificate90H8Core.tagLabel403_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host403 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags403_5, Erdos23Certificate90H8Core.tagOK403_5, Erdos23Certificate90H8Core.tagLabel403_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host403 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags403_6, Erdos23Certificate90H8Core.tagOK403_6, Erdos23Certificate90H8Core.tagLabel403_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host403 = -3528445186958155389370368000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host403 tags4 tags5).trans Erdos23Certificate90H8Core.number403_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host403 = 4316590162922526720000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host403 Erdos23Certificate90H8Core.tags403_5 Erdos23Certificate90H8Core.tagOK403_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host403 tags5).trans (hs.trans Erdos23Certificate90H8Core.number403_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host403 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host403 tags6).trans Erdos23Certificate90H8Core.number403_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host403 = -130176117340075174072320000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host403 tags6).trans Erdos23Certificate90H8Core.number403_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host403 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host403 tags6).trans Erdos23Certificate90H8Core.number403_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host403 = 9078848196426279150228541596450816000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host403 tags6).trans Erdos23Certificate90H8Core.number403_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host403 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host403 tags6).trans Erdos23Certificate90H8Core.number403_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host403 = -3997646262545228675559494684623872000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host403 tags6).trans Erdos23Certificate90H8Core.number403_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host403 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host403 tags6).trans Erdos23Certificate90H8Core.number403_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host403 = -561574919837400207940065001201827840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host403 Erdos23Certificate90H8Core.tags403_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host403 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number403_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host403 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host403 Erdos23Certificate90H8Core.tags403_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host403 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number403_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host403 = -51411155285178050540166561536409600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host403 Erdos23Certificate90H8Core.tags403_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host403 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number403_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host403 = -626088043170424589588005637423185920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host403 Erdos23Certificate90H8Core.tags403_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host403 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number403_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host403 = 502994844150493164778414219572264960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host403 Erdos23Certificate90H8Core.tags403_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host403 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number403_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host403 = 230542074854301033551658881638195200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host403 Erdos23Certificate90H8Core.tags403_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host403 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number403_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host403 = 636106740222165972907589174450995200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host403 Erdos23Certificate90H8Core.tags403_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host403 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number403_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host403 = -108456321816169962057233102831616000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host403 Erdos23Certificate90H8Core.tags403_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host403 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number403_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host403 = -308655703320334267989631779723939840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host403 Erdos23Certificate90H8Core.tags403_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host403 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number403_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host403 = -278373976331207379852667289002905600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host403 Erdos23Certificate90H8Core.tags403_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host403 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number403_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host403 = 318540528695025579440980804770201600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host403 Erdos23Certificate90H8Core.tags403_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host403 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number403_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host403 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host403 = -1180783284728862584652913526082048000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost403
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host403 = -261996821848853995680905543331840 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host403).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked404 : score (matrix 8 0x4ce5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host404 = matrix 8 0x4ce5b3 :=
    Erdos23Certificate90H8.padded_eq 0x4ce5b3 Erdos23Certificate90H8Core.padding404 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host404 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host404 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags404_2, Erdos23Certificate90H8Core.tagOK404_2, Erdos23Certificate90H8Core.tagLabel404_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host404 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags404_3, Erdos23Certificate90H8Core.tagOK404_3, Erdos23Certificate90H8Core.tagLabel404_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host404 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags404_4, Erdos23Certificate90H8Core.tagOK404_4, Erdos23Certificate90H8Core.tagLabel404_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host404 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags404_5, Erdos23Certificate90H8Core.tagOK404_5, Erdos23Certificate90H8Core.tagLabel404_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host404 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags404_6, Erdos23Certificate90H8Core.tagOK404_6, Erdos23Certificate90H8Core.tagLabel404_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host404 = -2139025444157111862223872000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host404 tags4 tags5).trans Erdos23Certificate90H8Core.number404_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host404 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host404 Erdos23Certificate90H8Core.tags404_5 Erdos23Certificate90H8Core.tagOK404_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host404 tags5).trans (hs.trans Erdos23Certificate90H8Core.number404_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host404 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host404 tags6).trans Erdos23Certificate90H8Core.number404_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host404 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host404 tags6).trans Erdos23Certificate90H8Core.number404_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host404 = -44610558140275468830720000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host404 tags6).trans Erdos23Certificate90H8Core.number404_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host404 = -1315813565227694069141397587773440000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host404 tags6).trans Erdos23Certificate90H8Core.number404_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host404 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host404 tags6).trans Erdos23Certificate90H8Core.number404_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host404 = -13726404030173505767218393290657792000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host404 tags6).trans Erdos23Certificate90H8Core.number404_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host404 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host404 tags6).trans Erdos23Certificate90H8Core.number404_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host404 = 4576205916616639667597096069247621120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host404 Erdos23Certificate90H8Core.tags404_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host404 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number404_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host404 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host404 Erdos23Certificate90H8Core.tags404_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host404 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number404_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host404 = -132985549963233761575697004773376000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host404 Erdos23Certificate90H8Core.tags404_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host404 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number404_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host404 = 4301638859668083945847575098406727680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host404 Erdos23Certificate90H8Core.tags404_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host404 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number404_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host404 = 866267850345714001070954465574481920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host404 Erdos23Certificate90H8Core.tags404_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host404 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number404_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host404 = 77533556622594025928946586149427200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host404 Erdos23Certificate90H8Core.tags404_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host404 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number404_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host404 = 569290157493327098399805247228723200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host404 Erdos23Certificate90H8Core.tags404_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host404 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number404_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host404 = 3551223711429666469458184330336849920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host404 Erdos23Certificate90H8Core.tags404_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host404 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number404_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host404 = 121714727675734275928315328730009600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host404 Erdos23Certificate90H8Core.tags404_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host404 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number404_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host404 = -71816755544456876385984159845529600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host404 Erdos23Certificate90H8Core.tags404_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host404 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number404_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host404 = -190190454106689881191783267821158400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host404 Erdos23Certificate90H8Core.tags404_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host404 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number404_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host404 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host404 = -3115909152577935338487519600763142400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost404
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host404 = -6672880730039143540824489785960597760 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host404).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
