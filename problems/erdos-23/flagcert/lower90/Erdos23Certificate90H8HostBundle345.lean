import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost345Pairs
import Erdos23Certificate90H8CoreHost345Grams
import Erdos23Certificate90H8WideWindow345
import Erdos23Certificate90H8CoreHost346Pairs
import Erdos23Certificate90H8CoreHost346Grams
import Erdos23Certificate90H8CoreHost347Pairs
import Erdos23Certificate90H8CoreHost347Grams
import Erdos23Certificate90H8CoreHost348Pairs
import Erdos23Certificate90H8CoreHost348Grams
import Erdos23Certificate90H8CoreHost349Pairs
import Erdos23Certificate90H8CoreHost349Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked345 : score (matrix 8 0x20499b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host345 = matrix 8 0x20499b3 :=
    Erdos23Certificate90H8.padded_eq 0x20499b3 Erdos23Certificate90H8Core.padding345 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host345 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host345 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags345_2, Erdos23Certificate90H8Core.tagOK345_2, Erdos23Certificate90H8Core.tagLabel345_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host345 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags345_3, Erdos23Certificate90H8Core.tagOK345_3, Erdos23Certificate90H8Core.tagLabel345_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host345 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags345_4, Erdos23Certificate90H8Core.tagOK345_4, Erdos23Certificate90H8Core.tagLabel345_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host345 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags345_5, Erdos23Certificate90H8Core.tagOK345_5, Erdos23Certificate90H8Core.tagLabel345_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host345 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags345_6, Erdos23Certificate90H8Core.tagOK345_6, Erdos23Certificate90H8Core.tagLabel345_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host345 = -574605914795714055260160000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host345 tags4 tags5).trans Erdos23Certificate90H8Core.number345_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host345 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host345 Erdos23Certificate90H8Core.tags345_5 Erdos23Certificate90H8Core.tagOK345_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host345 tags5).trans (hs.trans Erdos23Certificate90H8Core.number345_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host345 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host345 tags6).trans Erdos23Certificate90H8Core.number345_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host345 = -213608507306404882129920000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host345 tags6).trans Erdos23Certificate90H8Core.number345_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host345 = -98993894566070780559360000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host345 tags6).trans Erdos23Certificate90H8Core.number345_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host345 = 119628633431221969661415482623488000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host345 tags6).trans Erdos23Certificate90H8Core.number345_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host345 = 3266698957052216447139840000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host345 tags6).trans Erdos23Certificate90H8Core.number345_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host345 = -5464728111420990565823866487284224000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host345 tags6).trans Erdos23Certificate90H8Core.number345_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host345 = 21981916567415512350720000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host345 tags6).trans Erdos23Certificate90H8Core.number345_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host345 = 1014894398497641285036811511024271360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host345 Erdos23Certificate90H8Core.tags345_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host345 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number345_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host345 = 275183486231557467280582608594001920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host345 Erdos23Certificate90H8Core.tags345_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host345 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number345_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host345 = 25711983812017247613753649972838400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host345 Erdos23Certificate90H8Core.tags345_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host345 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number345_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host345 = 1310331160964597958799189817321410560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host345 Erdos23Certificate90H8Core.tags345_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host345 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number345_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host345 = 74517584015371017337930374684487680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host345 Erdos23Certificate90H8Core.tags345_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host345 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number345_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host345 = -44241160286924491003761706852147200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host345 Erdos23Certificate90H8Core.tags345_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host345 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number345_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host345 = 1335465831776095940691252715755540480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host345 Erdos23Certificate90H8Core.tags345_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host345 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number345_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host345 = 778967173430431193120886579790356480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host345 Erdos23Certificate90H8Core.tags345_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host345 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number345_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host345 = 56436662810998335918291547239106560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host345 Erdos23Certificate90H8Core.tags345_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host345 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number345_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host345 = -85674362242130653406291479833753600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host345 Erdos23Certificate90H8Core.tags345_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host345 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number345_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host345 = -428808518190189503396209171877068800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host345 Erdos23Certificate90H8Core.tags345_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host345 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number345_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host345 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host345 = -1369420279590356099173205872240953600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost345
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host345 = -262959809216655802100431082645760 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host345).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked346 : score (matrix 8 0x22499b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host346 = matrix 8 0x22499b3 :=
    Erdos23Certificate90H8.padded_eq 0x22499b3 Erdos23Certificate90H8Core.padding346 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host346 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host346 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags346_2, Erdos23Certificate90H8Core.tagOK346_2, Erdos23Certificate90H8Core.tagLabel346_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host346 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags346_3, Erdos23Certificate90H8Core.tagOK346_3, Erdos23Certificate90H8Core.tagLabel346_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host346 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags346_4, Erdos23Certificate90H8Core.tagOK346_4, Erdos23Certificate90H8Core.tagLabel346_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host346 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags346_5, Erdos23Certificate90H8Core.tagOK346_5, Erdos23Certificate90H8Core.tagLabel346_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host346 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags346_6, Erdos23Certificate90H8Core.tagOK346_6, Erdos23Certificate90H8Core.tagLabel346_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host346 = -1188149701309660980430848000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host346 tags4 tags5).trans Erdos23Certificate90H8Core.number346_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host346 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host346 Erdos23Certificate90H8Core.tags346_5 Erdos23Certificate90H8Core.tagOK346_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host346 tags5).trans (hs.trans Erdos23Certificate90H8Core.number346_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host346 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host346 tags6).trans Erdos23Certificate90H8Core.number346_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host346 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host346 tags6).trans Erdos23Certificate90H8Core.number346_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host346 = 26919506561381258711040000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host346 tags6).trans Erdos23Certificate90H8Core.number346_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host346 = -728052442571120289638400000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host346 tags6).trans Erdos23Certificate90H8Core.number346_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host346 = 194934855147910809845760000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host346 tags6).trans Erdos23Certificate90H8Core.number346_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host346 = 6061960256626240428804270224034816000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host346 tags6).trans Erdos23Certificate90H8Core.number346_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host346 = 11298510871911655096320000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host346 tags6).trans Erdos23Certificate90H8Core.number346_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host346 = 556400828802501758875097528402135040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host346 Erdos23Certificate90H8Core.tags346_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host346 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number346_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host346 = -79290703112350189920231692791664640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host346 Erdos23Certificate90H8Core.tags346_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host346 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number346_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host346 = -116998390153090310154175568638771200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host346 Erdos23Certificate90H8Core.tags346_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host346 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number346_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host346 = -902594974079376310457133666136535040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host346 Erdos23Certificate90H8Core.tags346_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host346 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number346_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host346 = 335709751162979123978685708462120960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host346 Erdos23Certificate90H8Core.tags346_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host346 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number346_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host346 = -347896722563997807315664708772659200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host346 Erdos23Certificate90H8Core.tags346_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host346 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number346_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host346 = 352377217436408416263110368502661120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host346 Erdos23Certificate90H8Core.tags346_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host346 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number346_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host346 = -1836795384437913987340111822414725120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host346 Erdos23Certificate90H8Core.tags346_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host346 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number346_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host346 = 20354453869040627476029258742517760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host346 Erdos23Certificate90H8Core.tags346_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host346 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number346_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host346 = 117290376114285202637959267587993600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host346 Erdos23Certificate90H8Core.tags346_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host346 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number346_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host346 = -398130199124365138916128024313856000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host346 Erdos23Certificate90H8Core.tags346_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host346 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number346_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host346 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host346 = -2079599671860242209252971027606374400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost346
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host346 = -262432619457941737392154942341120 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host346).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked347 : score (matrix 8 0x60499b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host347 = matrix 8 0x60499b3 :=
    Erdos23Certificate90H8.padded_eq 0x60499b3 Erdos23Certificate90H8Core.padding347 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host347 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host347 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags347_2, Erdos23Certificate90H8Core.tagOK347_2, Erdos23Certificate90H8Core.tagLabel347_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host347 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags347_3, Erdos23Certificate90H8Core.tagOK347_3, Erdos23Certificate90H8Core.tagLabel347_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host347 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags347_4, Erdos23Certificate90H8Core.tagOK347_4, Erdos23Certificate90H8Core.tagLabel347_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host347 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags347_5, Erdos23Certificate90H8Core.tagOK347_5, Erdos23Certificate90H8Core.tagLabel347_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host347 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags347_6, Erdos23Certificate90H8Core.tagOK347_6, Erdos23Certificate90H8Core.tagLabel347_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host347 = -3733058482626802996187136000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host347 tags4 tags5).trans Erdos23Certificate90H8Core.number347_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host347 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host347 Erdos23Certificate90H8Core.tags347_5 Erdos23Certificate90H8Core.tagOK347_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host347 tags5).trans (hs.trans Erdos23Certificate90H8Core.number347_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host347 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host347 tags6).trans Erdos23Certificate90H8Core.number347_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host347 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host347 tags6).trans Erdos23Certificate90H8Core.number347_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host347 = -7542336632461690421669248972800000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host347 tags6).trans Erdos23Certificate90H8Core.number347_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host347 = 201888225866102432791639197192192000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host347 tags6).trans Erdos23Certificate90H8Core.number347_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host347 = 7977921143976782233804800000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host347 tags6).trans Erdos23Certificate90H8Core.number347_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host347 = -6426612132200110953846505945193472000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host347 tags6).trans Erdos23Certificate90H8Core.number347_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host347 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host347 tags6).trans Erdos23Certificate90H8Core.number347_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host347 = 111978677796549776716482422393241600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host347 Erdos23Certificate90H8Core.tags347_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host347 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number347_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host347 = -1335577275879948318091696576947118080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host347 Erdos23Certificate90H8Core.tags347_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host347 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number347_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host347 = -4701463026765503812612930614067200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host347 Erdos23Certificate90H8Core.tags347_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host347 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number347_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host347 = 1375639229219100827074353694052720640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host347 Erdos23Certificate90H8Core.tags347_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host347 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number347_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host347 = -611330360265853759131303623353466880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host347 Erdos23Certificate90H8Core.tags347_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host347 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number347_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host347 = 142355647723134795591927015792230400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host347 Erdos23Certificate90H8Core.tags347_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host347 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number347_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host347 = 1272932853097206141171125422474936320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host347 Erdos23Certificate90H8Core.tags347_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host347 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number347_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host347 = 3689865134021202000521479667629424640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host347 Erdos23Certificate90H8Core.tags347_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host347 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number347_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host347 = 101594281551593778107722292250347520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host347 Erdos23Certificate90H8Core.tags347_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host347 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number347_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host347 = -53936035249750402499629441126502400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host347 Erdos23Certificate90H8Core.tags347_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host347 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number347_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host347 = 27577721230799900803329596365209600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host347 Erdos23Certificate90H8Core.tags347_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host347 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number347_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host347 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host347 = -2729257254842093359935931742122252800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost347
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host347 = -262426241315097343626200179376640 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host347).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked348 : score (matrix 8 0x80499b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host348 = matrix 8 0x80499b3 :=
    Erdos23Certificate90H8.padded_eq 0x80499b3 Erdos23Certificate90H8Core.padding348 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host348 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host348 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags348_2, Erdos23Certificate90H8Core.tagOK348_2, Erdos23Certificate90H8Core.tagLabel348_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host348 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags348_3, Erdos23Certificate90H8Core.tagOK348_3, Erdos23Certificate90H8Core.tagLabel348_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host348 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags348_4, Erdos23Certificate90H8Core.tagOK348_4, Erdos23Certificate90H8Core.tagLabel348_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host348 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags348_5, Erdos23Certificate90H8Core.tagOK348_5, Erdos23Certificate90H8Core.tagLabel348_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host348 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags348_6, Erdos23Certificate90H8Core.tagOK348_6, Erdos23Certificate90H8Core.tagLabel348_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host348 = -2900901808806742648664064000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host348 tags4 tags5).trans Erdos23Certificate90H8Core.number348_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host348 = 21582950814612633600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host348 Erdos23Certificate90H8Core.tags348_5 Erdos23Certificate90H8Core.tagOK348_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host348 tags5).trans (hs.trans Erdos23Certificate90H8Core.number348_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host348 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host348 tags6).trans Erdos23Certificate90H8Core.number348_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host348 = -107520614549177670973440000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host348 tags6).trans Erdos23Certificate90H8Core.number348_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host348 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host348 tags6).trans Erdos23Certificate90H8Core.number348_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host348 = 965097076316476091721709757856768000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host348 tags6).trans Erdos23Certificate90H8Core.number348_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host348 = 2612049798297935672436926942189568000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host348 tags6).trans Erdos23Certificate90H8Core.number348_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host348 = -960524336626751774787043457917440000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host348 tags6).trans Erdos23Certificate90H8Core.number348_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host348 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host348 tags6).trans Erdos23Certificate90H8Core.number348_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host348 = 1185301556864410205458934376255590400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host348 Erdos23Certificate90H8Core.tags348_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host348 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number348_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host348 = 45996130830676476242044105475973120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host348 Erdos23Certificate90H8Core.tags348_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host348 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number348_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host348 = 51307300109147038598503827947520000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host348 Erdos23Certificate90H8Core.tags348_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host348 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number348_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host348 = 840179116045243551832568618066657280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host348 Erdos23Certificate90H8Core.tags348_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host348 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number348_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host348 = 392665517424505658899069412470087680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host348 Erdos23Certificate90H8Core.tags348_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host348 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number348_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host348 = 25352739402054168412999312305868800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host348 Erdos23Certificate90H8Core.tags348_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host348 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number348_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host348 = 36805209109311506774090601426001920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host348 Erdos23Certificate90H8Core.tags348_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host348 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number348_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host348 = 175028562046553069408311953232773120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host348 Erdos23Certificate90H8Core.tags348_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host348 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number348_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host348 = 22695211937242837561696267661875200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host348 Erdos23Certificate90H8Core.tags348_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host348 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number348_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host348 = -352744470253054596571152709872384000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host348 Erdos23Certificate90H8Core.tags348_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host348 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number348_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host348 = 137594525554315033746401407913164800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host348 Erdos23Certificate90H8Core.tags348_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host348 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number348_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host348 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host348 = -2190227193906794735835159317800684800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost348
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host348 = -262729390037482137602902788660480 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host348).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked349 : score (matrix 8 0x84499b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host349 = matrix 8 0x84499b3 :=
    Erdos23Certificate90H8.padded_eq 0x84499b3 Erdos23Certificate90H8Core.padding349 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host349 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host349 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags349_2, Erdos23Certificate90H8Core.tagOK349_2, Erdos23Certificate90H8Core.tagLabel349_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host349 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags349_3, Erdos23Certificate90H8Core.tagOK349_3, Erdos23Certificate90H8Core.tagLabel349_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host349 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags349_4, Erdos23Certificate90H8Core.tagOK349_4, Erdos23Certificate90H8Core.tagLabel349_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host349 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags349_5, Erdos23Certificate90H8Core.tagOK349_5, Erdos23Certificate90H8Core.tagLabel349_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host349 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags349_6, Erdos23Certificate90H8Core.tagOK349_6, Erdos23Certificate90H8Core.tagLabel349_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host349 = -2352577860553330863129600000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host349 tags4 tags5).trans Erdos23Certificate90H8Core.number349_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host349 = 12949770488767580160000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host349 Erdos23Certificate90H8Core.tags349_5 Erdos23Certificate90H8Core.tagOK349_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host349 tags5).trans (hs.trans Erdos23Certificate90H8Core.number349_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host349 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host349 tags6).trans Erdos23Certificate90H8Core.number349_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host349 = 70727675265656082938880000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host349 tags6).trans Erdos23Certificate90H8Core.number349_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host349 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host349 tags6).trans Erdos23Certificate90H8Core.number349_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host349 = 4474924751036325971911680000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host349 tags6).trans Erdos23Certificate90H8Core.number349_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host349 = 558283585744777052160000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host349 tags6).trans Erdos23Certificate90H8Core.number349_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host349 = -1294177798176765881062859209165824000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host349 tags6).trans Erdos23Certificate90H8Core.number349_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host349 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host349 tags6).trans Erdos23Certificate90H8Core.number349_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host349 = -315663981007847380181353784941332480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host349 Erdos23Certificate90H8Core.tags349_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host349 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number349_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host349 = 291710879008241231215057800105308160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host349 Erdos23Certificate90H8Core.tags349_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host349 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number349_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host349 = 268585044902220925276558678425600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host349 Erdos23Certificate90H8Core.tags349_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host349 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number349_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host349 = -353385029608475904792586829183569920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host349 Erdos23Certificate90H8Core.tags349_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host349 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number349_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host349 = -30634953248541542094113556747264000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host349 Erdos23Certificate90H8Core.tags349_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host349 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number349_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host349 = 314973328477531613222685500096256000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host349 Erdos23Certificate90H8Core.tags349_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host349 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number349_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host349 = 325162434123217981193172649315246080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host349 Erdos23Certificate90H8Core.tags349_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host349 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number349_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host349 = -1047910290458055746978934445878190080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host349 Erdos23Certificate90H8Core.tags349_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host349 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number349_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host349 = 90269567576617125955342562955079680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host349 Erdos23Certificate90H8Core.tags349_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host349 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number349_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host349 = 244258635283245520925173019817984000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host349 Erdos23Certificate90H8Core.tags349_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host349 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number349_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host349 = 29143503928220661804349763636428800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host349 Erdos23Certificate90H8Core.tags349_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host349 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number349_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host349 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host349 = -460860164583860719282037381230867200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost349
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host349 = -262663818407270217707352542319360 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host349).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
