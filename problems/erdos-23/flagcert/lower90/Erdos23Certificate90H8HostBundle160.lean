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
import Erdos23Certificate90H8CoreHost160Pairs
import Erdos23Certificate90H8CoreHost160Grams
import Erdos23Certificate90H8WideWindow150
import Erdos23Certificate90H8CoreHost161Pairs
import Erdos23Certificate90H8CoreHost161Grams
import Erdos23Certificate90H8CoreHost162Pairs
import Erdos23Certificate90H8CoreHost162Grams
import Erdos23Certificate90H8CoreHost163Pairs
import Erdos23Certificate90H8CoreHost163Grams
import Erdos23Certificate90H8CoreHost164Pairs
import Erdos23Certificate90H8CoreHost164Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked160 : score (matrix 8 0x231b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host160 = matrix 8 0x231b13 :=
    Erdos23Certificate90H8.padded_eq 0x231b13 Erdos23Certificate90H8Core.padding160 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host160 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host160 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags160_2, Erdos23Certificate90H8Core.tagOK160_2, Erdos23Certificate90H8Core.tagLabel160_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host160 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags160_3, Erdos23Certificate90H8Core.tagOK160_3, Erdos23Certificate90H8Core.tagLabel160_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host160 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags160_4, Erdos23Certificate90H8Core.tagOK160_4, Erdos23Certificate90H8Core.tagLabel160_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host160 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags160_5, Erdos23Certificate90H8Core.tagOK160_5, Erdos23Certificate90H8Core.tagLabel160_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host160 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags160_6, Erdos23Certificate90H8Core.tagOK160_6, Erdos23Certificate90H8Core.tagLabel160_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host160 = 416909915780474101708800000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host160 tags4 tags5).trans Erdos23Certificate90H8Core.number160_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host160 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host160 Erdos23Certificate90H8Core.tags160_5 Erdos23Certificate90H8Core.tagOK160_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host160 tags5).trans (hs.trans Erdos23Certificate90H8Core.number160_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host160 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host160 tags6).trans Erdos23Certificate90H8Core.number160_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host160 = -616540043659947126128640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host160 tags6).trans Erdos23Certificate90H8Core.number160_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host160 = 159591188080976968673280000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host160 tags6).trans Erdos23Certificate90H8Core.number160_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host160 = -612835815765099122380800000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host160 tags6).trans Erdos23Certificate90H8Core.number160_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host160 = -434134677951446271528960000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host160 tags6).trans Erdos23Certificate90H8Core.number160_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host160 = 2080297179117974156820480000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host160 tags6).trans Erdos23Certificate90H8Core.number160_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host160 = 232780921438938198036480000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host160 tags6).trans Erdos23Certificate90H8Core.number160_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host160 = -142359701373204781982146244230256640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host160 Erdos23Certificate90H8Core.tags160_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host160 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number160_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host160 = 253859735500289089247244675890718720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host160 Erdos23Certificate90H8Core.tags160_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host160 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number160_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host160 = -2349902956427879887766318004633600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host160 symm Erdos23Certificate90H8Core.tags160_2 Erdos23Certificate90H8Core.tagOK160_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host160 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number160_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host160 = -286393343929903468929038710868951040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host160 Erdos23Certificate90H8Core.tags160_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host160 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number160_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host160 = 46919822033301709247905478210703360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host160 Erdos23Certificate90H8Core.tags160_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host160 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number160_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host160 = -209621348013200297471784312518246400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host160 symm Erdos23Certificate90H8Core.tags160_3 Erdos23Certificate90H8Core.tagOK160_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host160 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number160_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host160 = -274176324720969927630584599533957120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host160 Erdos23Certificate90H8Core.tags160_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host160 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number160_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host160 = -541183637900519625099982228154265600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host160 Erdos23Certificate90H8Core.tags160_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host160 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number160_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host160 = 67893331064472815727069840586045440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host160 Erdos23Certificate90H8Core.tags160_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host160 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number160_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host160 = 19882136761761137860752027716505600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host160 symm Erdos23Certificate90H8Core.tags160_3 Erdos23Certificate90H8Core.tagOK160_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host160 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number160_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host160 = -193391344219180826227312568682086400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host160 symm Erdos23Certificate90H8Core.tags160_3 Erdos23Certificate90H8Core.tagOK160_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host160 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number160_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host160 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host160 = 34589019862508648580983862741772800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost160
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host160 = -262890849202501364019096846650880 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host160).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked161 : score (matrix 8 0x431b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host161 = matrix 8 0x431b13 :=
    Erdos23Certificate90H8.padded_eq 0x431b13 Erdos23Certificate90H8Core.padding161 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host161 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host161 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags161_2, Erdos23Certificate90H8Core.tagOK161_2, Erdos23Certificate90H8Core.tagLabel161_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host161 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags161_3, Erdos23Certificate90H8Core.tagOK161_3, Erdos23Certificate90H8Core.tagLabel161_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host161 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags161_4, Erdos23Certificate90H8Core.tagOK161_4, Erdos23Certificate90H8Core.tagLabel161_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host161 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags161_5, Erdos23Certificate90H8Core.tagOK161_5, Erdos23Certificate90H8Core.tagLabel161_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host161 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags161_6, Erdos23Certificate90H8Core.tagOK161_6, Erdos23Certificate90H8Core.tagLabel161_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host161 = 804213305380119537745920000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host161 tags4 tags5).trans Erdos23Certificate90H8Core.number161_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host161 = -86331803258450534400000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host161 Erdos23Certificate90H8Core.tags161_5 Erdos23Certificate90H8Core.tagOK161_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host161 tags5).trans (hs.trans Erdos23Certificate90H8Core.number161_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host161 = -1200834665755542171002880000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host161 tags6).trans Erdos23Certificate90H8Core.number161_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host161 = 523371091377301893411840000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host161 tags6).trans Erdos23Certificate90H8Core.number161_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host161 = 757553366937640831810560000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host161 tags6).trans Erdos23Certificate90H8Core.number161_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host161 = -323187323009139459763200000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host161 tags6).trans Erdos23Certificate90H8Core.number161_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host161 = -404725442542978442941440000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host161 tags6).trans Erdos23Certificate90H8Core.number161_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host161 = 128224559974164362311680000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host161 tags6).trans Erdos23Certificate90H8Core.number161_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host161 = 411885918069614796487680000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host161 tags6).trans Erdos23Certificate90H8Core.number161_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host161 = -37979013323169390859482328044134400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host161 Erdos23Certificate90H8Core.tags161_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host161 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number161_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host161 = -263841927939273357382590339397632000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host161 Erdos23Certificate90H8Core.tags161_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host161 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number161_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host161 = -55813813827046789465216164475699200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host161 symm Erdos23Certificate90H8Core.tags161_2 Erdos23Certificate90H8Core.tagOK161_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host161 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number161_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host161 = 391567309612644594795547683400335360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host161 Erdos23Certificate90H8Core.tags161_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host161 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number161_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host161 = 236191335586331847326284471793971200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host161 Erdos23Certificate90H8Core.tags161_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host161 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number161_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host161 = -350001613203927446381516438750208000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host161 symm Erdos23Certificate90H8Core.tags161_3 Erdos23Certificate90H8Core.tagOK161_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host161 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number161_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host161 = 1096782818419162763842472877639536640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host161 Erdos23Certificate90H8Core.tags161_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host161 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number161_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host161 = -1664935166672131671981328409476300800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host161 Erdos23Certificate90H8Core.tags161_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host161 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number161_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host161 = -323973604329419159762845589028126720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host161 Erdos23Certificate90H8Core.tags161_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host161 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number161_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host161 = 154072492278018050080571840540928000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host161 symm Erdos23Certificate90H8Core.tags161_3 Erdos23Certificate90H8Core.tagOK161_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host161 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number161_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host161 = -326444015043889814572759100783001600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host161 symm Erdos23Certificate90H8Core.tags161_3 Erdos23Certificate90H8Core.tagOK161_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host161 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number161_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host161 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host161 = 533943635514804423598778803338624000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost161
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host161 = -262555755165137101922693241707520 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host161).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked162 : score (matrix 8 0xc31b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host162 = matrix 8 0xc31b13 :=
    Erdos23Certificate90H8.padded_eq 0xc31b13 Erdos23Certificate90H8Core.padding162 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host162 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host162 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags162_2, Erdos23Certificate90H8Core.tagOK162_2, Erdos23Certificate90H8Core.tagLabel162_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host162 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags162_3, Erdos23Certificate90H8Core.tagOK162_3, Erdos23Certificate90H8Core.tagLabel162_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host162 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags162_4, Erdos23Certificate90H8Core.tagOK162_4, Erdos23Certificate90H8Core.tagLabel162_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host162 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags162_5, Erdos23Certificate90H8Core.tagOK162_5, Erdos23Certificate90H8Core.tagLabel162_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host162 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags162_6, Erdos23Certificate90H8Core.tagOK162_6, Erdos23Certificate90H8Core.tagLabel162_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host162 = 377915018240421325762560000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host162 tags4 tags5).trans Erdos23Certificate90H8Core.number162_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host162 = -103598163910140641280000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host162 Erdos23Certificate90H8Core.tags162_5 Erdos23Certificate90H8Core.tagOK162_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host162 tags5).trans (hs.trans Erdos23Certificate90H8Core.number162_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host162 = -1108901030387249460049920000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host162 tags6).trans Erdos23Certificate90H8Core.number162_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host162 = -1325754163310957074759680000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host162 tags6).trans Erdos23Certificate90H8Core.number162_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host162 = 1764595410882007433748480000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host162 tags6).trans Erdos23Certificate90H8Core.number162_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host162 = -2042583104881708849152000000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host162 tags6).trans Erdos23Certificate90H8Core.number162_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host162 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host162 tags6).trans Erdos23Certificate90H8Core.number162_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host162 = 8423898234433799519281010717279232000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host162 tags6).trans Erdos23Certificate90H8Core.number162_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host162 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host162 tags6).trans Erdos23Certificate90H8Core.number162_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host162 = -171024804333710612265247528873328640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host162 Erdos23Certificate90H8Core.tags162_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host162 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number162_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host162 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host162 Erdos23Certificate90H8Core.tags162_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host162 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number162_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host162 = 12954553896948920618784875937792000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host162 Erdos23Certificate90H8Core.tags162_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host162 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number162_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host162 = 977996259359890167607128589108838400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host162 Erdos23Certificate90H8Core.tags162_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host162 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number162_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host162 = 311553932965542319602895120159211520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host162 Erdos23Certificate90H8Core.tags162_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host162 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number162_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host162 = -1205734918939496443082094307867238400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host162 Erdos23Certificate90H8Core.tags162_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host162 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number162_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host162 = -1677026358890251496235721906304901120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host162 Erdos23Certificate90H8Core.tags162_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host162 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number162_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host162 = -1123861996631411084765489236074086400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host162 Erdos23Certificate90H8Core.tags162_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host162 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number162_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host162 = -942063895973358197966263400679813120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host162 Erdos23Certificate90H8Core.tags162_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host162 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number162_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host162 = 33981107690106765749929381222809600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host162 Erdos23Certificate90H8Core.tags162_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host162 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number162_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host162 = -667456677447137240723260779272601600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host162 Erdos23Certificate90H8Core.tags162_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host162 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number162_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host162 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host162 = -1535151971464224004276333918226611200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost162
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host162 = -262568700928652185222393590696960 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host162).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked163 : score (matrix 8 0x1031b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host163 = matrix 8 0x1031b13 :=
    Erdos23Certificate90H8.padded_eq 0x1031b13 Erdos23Certificate90H8Core.padding163 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host163 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host163 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags163_2, Erdos23Certificate90H8Core.tagOK163_2, Erdos23Certificate90H8Core.tagLabel163_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host163 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags163_3, Erdos23Certificate90H8Core.tagOK163_3, Erdos23Certificate90H8Core.tagLabel163_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host163 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags163_4, Erdos23Certificate90H8Core.tagOK163_4, Erdos23Certificate90H8Core.tagLabel163_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host163 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags163_5, Erdos23Certificate90H8Core.tagOK163_5, Erdos23Certificate90H8Core.tagLabel163_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host163 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags163_6, Erdos23Certificate90H8Core.tagOK163_6, Erdos23Certificate90H8Core.tagLabel163_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host163 = -348789381584778427087872000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host163 tags4 tags5).trans Erdos23Certificate90H8Core.number163_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host163 = -43165901629225267200000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host163 Erdos23Certificate90H8Core.tags163_5 Erdos23Certificate90H8Core.tagOK163_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host163 tags5).trans (hs.trans Erdos23Certificate90H8Core.number163_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host163 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host163 tags6).trans Erdos23Certificate90H8Core.number163_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host163 = 264299269777811598273391340766720000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host163 tags6).trans Erdos23Certificate90H8Core.number163_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host163 = -108410347083274776207360000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host163 tags6).trans Erdos23Certificate90H8Core.number163_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host163 = 5143837003631568025337948322120192000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host163 tags6).trans Erdos23Certificate90H8Core.number163_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host163 = -907347136575848425712640000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host163 tags6).trans Erdos23Certificate90H8Core.number163_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host163 = 309891382587726895549440000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host163 tags6).trans Erdos23Certificate90H8Core.number163_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host163 = -307843854499958822115840000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host163 tags6).trans Erdos23Certificate90H8Core.number163_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host163 = -97750043039417606332565596488990720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host163 Erdos23Certificate90H8Core.tags163_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host163 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number163_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host163 = -1401480868566810703747537675059517440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host163 Erdos23Certificate90H8Core.tags163_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host163 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number163_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host163 = 14924691607966757484027765276672000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host163 Erdos23Certificate90H8Core.tags163_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host163 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number163_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host163 = -549269134574577934856571335335034880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host163 Erdos23Certificate90H8Core.tags163_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host163 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number163_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host163 = 227262266954907104202858913997721600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host163 Erdos23Certificate90H8Core.tags163_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host163 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number163_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host163 = -264466999538072808350191543724083200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host163 Erdos23Certificate90H8Core.tags163_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host163 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number163_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host163 = 95122218727135145468358990005760000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host163 Erdos23Certificate90H8Core.tags163_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host163 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number163_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host163 = -603679496660268589450685905905438720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host163 Erdos23Certificate90H8Core.tags163_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host163 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number163_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host163 = -53661516664697716364208291551155200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host163 Erdos23Certificate90H8Core.tags163_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host163 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number163_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host163 = 188770616070851506419674641874995200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host163 Erdos23Certificate90H8Core.tags163_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host163 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number163_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host163 = -395081365741851203117449262633779200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host163 Erdos23Certificate90H8Core.tags163_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host163 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number163_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host163 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host163 = -1163424220120265288962356133890336000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost163
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host163 = -262816921080536769577770546274560 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host163).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked164 : score (matrix 8 0x1231b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host164 = matrix 8 0x1231b13 :=
    Erdos23Certificate90H8.padded_eq 0x1231b13 Erdos23Certificate90H8Core.padding164 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host164 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host164 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags164_2, Erdos23Certificate90H8Core.tagOK164_2, Erdos23Certificate90H8Core.tagLabel164_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host164 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags164_3, Erdos23Certificate90H8Core.tagOK164_3, Erdos23Certificate90H8Core.tagLabel164_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host164 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags164_4, Erdos23Certificate90H8Core.tagOK164_4, Erdos23Certificate90H8Core.tagLabel164_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host164 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags164_5, Erdos23Certificate90H8Core.tagOK164_5, Erdos23Certificate90H8Core.tagLabel164_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host164 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags164_6, Erdos23Certificate90H8Core.tagOK164_6, Erdos23Certificate90H8Core.tagLabel164_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host164 = -596957456167264864336896000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host164 tags4 tags5).trans Erdos23Certificate90H8Core.number164_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host164 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host164 Erdos23Certificate90H8Core.tags164_5 Erdos23Certificate90H8Core.tagOK164_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host164 tags5).trans (hs.trans Erdos23Certificate90H8Core.number164_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host164 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host164 tags6).trans Erdos23Certificate90H8Core.number164_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host164 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host164 tags6).trans Erdos23Certificate90H8Core.number164_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host164 = 98826280546733734579200000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host164 tags6).trans Erdos23Certificate90H8Core.number164_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host164 = 2168462541387937148766720000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host164 tags6).trans Erdos23Certificate90H8Core.number164_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host164 = -387882592478858724065280000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host164 tags6).trans Erdos23Certificate90H8Core.number164_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host164 = -2655052619086155130155746500902912000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host164 tags6).trans Erdos23Certificate90H8Core.number164_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host164 = -4215374748017033610240000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host164 tags6).trans Erdos23Certificate90H8Core.number164_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host164 = 1194705557628103329484067960787394560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host164 Erdos23Certificate90H8Core.tags164_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host164 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number164_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host164 = -531096668022923997421688632220129280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host164 Erdos23Certificate90H8Core.tags164_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host164 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number164_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host164 = -12412040351192499292928383043174400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host164 Erdos23Certificate90H8Core.tags164_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host164 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number164_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host164 = -244588156955556775231392609110876160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host164 Erdos23Certificate90H8Core.tags164_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host164 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number164_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host164 = -471796543115162353142762518395002880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host164 Erdos23Certificate90H8Core.tags164_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host164 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number164_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host164 = -242893264817793032197873775377459200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host164 Erdos23Certificate90H8Core.tags164_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host164 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number164_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host164 = 836286531136980836739165935352852480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host164 Erdos23Certificate90H8Core.tags164_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host164 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number164_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host164 = 714633521660141879804140476730552320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host164 Erdos23Certificate90H8Core.tags164_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host164 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number164_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host164 = 107174600285515059951923731624673280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host164 Erdos23Certificate90H8Core.tags164_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host164 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number164_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host164 = 104397421270308063371029273735987200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host164 Erdos23Certificate90H8Core.tags164_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host164 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number164_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host164 = -132268394056250919856678841076940800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host164 Erdos23Certificate90H8Core.tags164_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host164 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number164_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host164 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host164 = 54414005459990235520276002896755200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost164
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host164 = -262650423465041094963878998279680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host164).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
