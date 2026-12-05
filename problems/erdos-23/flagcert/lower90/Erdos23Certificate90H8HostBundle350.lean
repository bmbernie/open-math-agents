import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost350Pairs
import Erdos23Certificate90H8CoreHost350Grams
import Erdos23Certificate90H8WideWindow345
import Erdos23Certificate90H8CoreHost351Pairs
import Erdos23Certificate90H8CoreHost351Grams
import Erdos23Certificate90H8CoreHost352Pairs
import Erdos23Certificate90H8CoreHost352Grams
import Erdos23Certificate90H8CoreHost353Pairs
import Erdos23Certificate90H8CoreHost353Grams
import Erdos23Certificate90H8CoreHost354Pairs
import Erdos23Certificate90H8CoreHost354Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked350 : score (matrix 8 0xa0499b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host350 = matrix 8 0xa0499b3 :=
    Erdos23Certificate90H8.padded_eq 0xa0499b3 Erdos23Certificate90H8Core.padding350 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host350 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host350 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags350_2, Erdos23Certificate90H8Core.tagOK350_2, Erdos23Certificate90H8Core.tagLabel350_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host350 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags350_3, Erdos23Certificate90H8Core.tagOK350_3, Erdos23Certificate90H8Core.tagLabel350_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host350 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags350_4, Erdos23Certificate90H8Core.tagOK350_4, Erdos23Certificate90H8Core.tagLabel350_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host350 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags350_5, Erdos23Certificate90H8Core.tagOK350_5, Erdos23Certificate90H8Core.tagLabel350_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host350 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags350_6, Erdos23Certificate90H8Core.tagOK350_6, Erdos23Certificate90H8Core.tagLabel350_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host350 = -2701098020582549898799104000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host350 tags4 tags5).trans Erdos23Certificate90H8Core.number350_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host350 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host350 Erdos23Certificate90H8Core.tags350_5 Erdos23Certificate90H8Core.tagOK350_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host350 tags5).trans (hs.trans Erdos23Certificate90H8Core.number350_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host350 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host350 tags6).trans Erdos23Certificate90H8Core.number350_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host350 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host350 tags6).trans Erdos23Certificate90H8Core.number350_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host350 = -61132987081118235064320000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host350 tags6).trans Erdos23Certificate90H8Core.number350_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host350 = -14930003008179583691113211705856000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host350 tags6).trans Erdos23Certificate90H8Core.number350_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host350 = 2808635231323678064394240000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host350 tags6).trans Erdos23Certificate90H8Core.number350_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host350 = 338267397971893354990213512715776000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host350 tags6).trans Erdos23Certificate90H8Core.number350_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host350 = -16677187573035313336320000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host350 tags6).trans Erdos23Certificate90H8Core.number350_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host350 = 307723853426997320738570045439221760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host350 Erdos23Certificate90H8Core.tags350_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host350 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number350_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host350 = -532890201310983351537715823990906880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host350 Erdos23Certificate90H8Core.tags350_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host350 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number350_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host350 = 22503602192112443221813873100390400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host350 Erdos23Certificate90H8Core.tags350_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host350 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number350_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host350 = 446072784608441615412127590054604800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host350 Erdos23Certificate90H8Core.tags350_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host350 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number350_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host350 = -320025379438067536214300517360476160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host350 Erdos23Certificate90H8Core.tags350_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host350 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number350_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host350 = 122168771864342410819688836004044800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host350 Erdos23Certificate90H8Core.tags350_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host350 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number350_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host350 = -1093427890181364116296264370263511040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host350 Erdos23Certificate90H8Core.tags350_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host350 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number350_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host350 = -97954660508501883140227135851356160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host350 Erdos23Certificate90H8Core.tags350_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host350 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number350_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host350 = -8160298583805270494286180418437120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host350 Erdos23Certificate90H8Core.tags350_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host350 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number350_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host350 = -167182416609714051457714786545408000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host350 Erdos23Certificate90H8Core.tags350_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host350 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number350_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host350 = 410573727798461741239625167994880000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host350 Erdos23Certificate90H8Core.tags350_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host350 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number350_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host350 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host350 = 557270876843664919250129757280800000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost350
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host350 = -262798847727369964957243546233600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host350).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked351 : score (matrix 8 0xe0499b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host351 = matrix 8 0xe0499b3 :=
    Erdos23Certificate90H8.padded_eq 0xe0499b3 Erdos23Certificate90H8Core.padding351 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host351 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host351 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags351_2, Erdos23Certificate90H8Core.tagOK351_2, Erdos23Certificate90H8Core.tagLabel351_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host351 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags351_3, Erdos23Certificate90H8Core.tagOK351_3, Erdos23Certificate90H8Core.tagLabel351_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host351 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags351_4, Erdos23Certificate90H8Core.tagOK351_4, Erdos23Certificate90H8Core.tagLabel351_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host351 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags351_5, Erdos23Certificate90H8Core.tagOK351_5, Erdos23Certificate90H8Core.tagLabel351_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host351 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags351_6, Erdos23Certificate90H8Core.tagOK351_6, Erdos23Certificate90H8Core.tagLabel351_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host351 = -2632498160964293014880256000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host351 tags4 tags5).trans Erdos23Certificate90H8Core.number351_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host351 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host351 Erdos23Certificate90H8Core.tags351_5 Erdos23Certificate90H8Core.tagOK351_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host351 tags5).trans (hs.trans Erdos23Certificate90H8Core.number351_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host351 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host351 tags6).trans Erdos23Certificate90H8Core.number351_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host351 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host351 tags6).trans Erdos23Certificate90H8Core.number351_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host351 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host351 tags6).trans Erdos23Certificate90H8Core.number351_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host351 = -371632403607534807091200000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host351 tags6).trans Erdos23Certificate90H8Core.number351_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host351 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host351 tags6).trans Erdos23Certificate90H8Core.number351_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host351 = 3414636883813364972988694054806528000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host351 tags6).trans Erdos23Certificate90H8Core.number351_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host351 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host351 tags6).trans Erdos23Certificate90H8Core.number351_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host351 = -2133195530258497201631811945581322240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host351 Erdos23Certificate90H8Core.tags351_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host351 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number351_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host351 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host351 Erdos23Certificate90H8Core.tags351_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host351 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number351_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host351 = 73010471282235537826180975460352000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host351 Erdos23Certificate90H8Core.tags351_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host351 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number351_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host351 = -972594466731691000519152306567168000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host351 Erdos23Certificate90H8Core.tags351_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host351 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number351_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host351 = -434056424182293629016436447454330880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host351 Erdos23Certificate90H8Core.tags351_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host351 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number351_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host351 = 313920493581911356562799201940684800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host351 Erdos23Certificate90H8Core.tags351_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host351 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number351_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host351 = 80732944979450230548387307056168960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host351 Erdos23Certificate90H8Core.tags351_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host351 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number351_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host351 = -448300849656943362792441832365588480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host351 Erdos23Certificate90H8Core.tags351_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host351 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number351_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host351 = 28137912479472671426588638945935360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host351 Erdos23Certificate90H8Core.tags351_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host351 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number351_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host351 = -39702854182536197009807727274905600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host351 Erdos23Certificate90H8Core.tags351_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host351 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number351_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host351 = 623453252382244388619246894730444800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host351 Erdos23Certificate90H8Core.tags351_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host351 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number351_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host351 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host351 = 2497825637942843732122976685561792000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost351
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host351 = -263093122266322846232500741409280 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host351).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked352 : score (matrix 8 0x25b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host352 = matrix 8 0x25b3 :=
    Erdos23Certificate90H8.padded_eq 0x25b3 Erdos23Certificate90H8Core.padding352 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host352 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host352 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags352_2, Erdos23Certificate90H8Core.tagOK352_2, Erdos23Certificate90H8Core.tagLabel352_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host352 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags352_3, Erdos23Certificate90H8Core.tagOK352_3, Erdos23Certificate90H8Core.tagLabel352_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host352 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags352_4, Erdos23Certificate90H8Core.tagOK352_4, Erdos23Certificate90H8Core.tagLabel352_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host352 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags352_5, Erdos23Certificate90H8Core.tagOK352_5, Erdos23Certificate90H8Core.tagLabel352_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host352 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags352_6, Erdos23Certificate90H8Core.tagOK352_6, Erdos23Certificate90H8Core.tagLabel352_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host352 = 1802049167026884772491264000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host352 tags4 tags5).trans Erdos23Certificate90H8Core.number352_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host352 = 94964983584295587840000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host352 Erdos23Certificate90H8Core.tags352_5 Erdos23Certificate90H8Core.tagOK352_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host352 tags5).trans (hs.trans Erdos23Certificate90H8Core.number352_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host352 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host352 tags6).trans Erdos23Certificate90H8Core.number352_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host352 = 746065558294791930961920000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host352 tags6).trans Erdos23Certificate90H8Core.number352_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host352 = -893667662156682395136000000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host352 tags6).trans Erdos23Certificate90H8Core.number352_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host352 = 836453214478275717519947968487424000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host352 tags6).trans Erdos23Certificate90H8Core.number352_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host352 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host352 tags6).trans Erdos23Certificate90H8Core.number352_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host352 = -175812538849291342817280000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host352 tags6).trans Erdos23Certificate90H8Core.number352_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host352 = -584797382918190468956160000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host352 tags6).trans Erdos23Certificate90H8Core.number352_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host352 = -739252332541457576938253646805155840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host352 Erdos23Certificate90H8Core.tags352_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host352 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number352_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host352 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host352 Erdos23Certificate90H8Core.tags352_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host352 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number352_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host352 = 31406811834755969101404095466700800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host352 Erdos23Certificate90H8Core.tags352_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host352 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number352_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host352 = 1666630671780618262911684330438082560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host352 Erdos23Certificate90H8Core.tags352_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host352 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number352_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host352 = 331547651442128168281826761971056640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host352 Erdos23Certificate90H8Core.tags352_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host352 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number352_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host352 = -21258764961890156019742581997977600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host352 Erdos23Certificate90H8Core.tags352_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host352 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number352_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host352 = -3177274416502689176202170521105121280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host352 Erdos23Certificate90H8Core.tags352_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host352 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number352_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host352 = 204328605339874090514956447091589120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host352 Erdos23Certificate90H8Core.tags352_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host352 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number352_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host352 = -11860333474840321773683886494330880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host352 Erdos23Certificate90H8Core.tags352_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host352 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number352_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host352 = 363819848729387952384445781552025600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host352 Erdos23Certificate90H8Core.tags352_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host352 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number352_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host352 = 969632721370183654113280795489075200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host352 Erdos23Certificate90H8Core.tags352_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host352 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number352_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host352 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host352 = -1443238975280211322708604831624179200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost352
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host352 = -263172804056654431165287530810880 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host352).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked353 : score (matrix 8 0x80025b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host353 = matrix 8 0x80025b3 :=
    Erdos23Certificate90H8.padded_eq 0x80025b3 Erdos23Certificate90H8Core.padding353 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host353 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host353 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags353_2, Erdos23Certificate90H8Core.tagOK353_2, Erdos23Certificate90H8Core.tagLabel353_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host353 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags353_3, Erdos23Certificate90H8Core.tagOK353_3, Erdos23Certificate90H8Core.tagLabel353_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host353 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags353_4, Erdos23Certificate90H8Core.tagOK353_4, Erdos23Certificate90H8Core.tagLabel353_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host353 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags353_5, Erdos23Certificate90H8Core.tagOK353_5, Erdos23Certificate90H8Core.tagLabel353_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host353 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags353_6, Erdos23Certificate90H8Core.tagOK353_6, Erdos23Certificate90H8Core.tagLabel353_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host353 = 125868451364963839623168000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host353 tags4 tags5).trans Erdos23Certificate90H8Core.number353_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host353 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host353 Erdos23Certificate90H8Core.tags353_5 Erdos23Certificate90H8Core.tagOK353_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host353 tags5).trans (hs.trans Erdos23Certificate90H8Core.number353_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host353 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host353 tags6).trans Erdos23Certificate90H8Core.number353_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host353 = -950281683188222720761876695877632000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host353 tags6).trans Erdos23Certificate90H8Core.number353_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host353 = -260164193005958966968320000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host353 tags6).trans Erdos23Certificate90H8Core.number353_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host353 = 1809237592001213444733900774856704000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host353 tags6).trans Erdos23Certificate90H8Core.number353_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host353 = -1623616951850091219299328318191616000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host353 tags6).trans Erdos23Certificate90H8Core.number353_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host353 = 3689361697319286145597440000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host353 tags6).trans Erdos23Certificate90H8Core.number353_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host353 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host353 tags6).trans Erdos23Certificate90H8Core.number353_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host353 = -1349827033969355716455272730567475200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host353 Erdos23Certificate90H8Core.tags353_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host353 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number353_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host353 = -834506372121465180301739836790538240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host353 Erdos23Certificate90H8Core.tags353_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host353 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number353_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host353 = 31406811834755969101404095466700800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host353 Erdos23Certificate90H8Core.tags353_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host353 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number353_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host353 = 861045496870179181243899079618191360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host353 Erdos23Certificate90H8Core.tags353_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host353 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number353_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host353 = 477875735879948497679583826272583680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host353 Erdos23Certificate90H8Core.tags353_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host353 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number353_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host353 = -21258764961890156019742581997977600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host353 Erdos23Certificate90H8Core.tags353_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host353 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number353_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host353 = 1105779608473013448183432189399121920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host353 Erdos23Certificate90H8Core.tags353_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host353 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number353_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host353 = 75065126067912299557269910993551360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host353 Erdos23Certificate90H8Core.tags353_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host353 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number353_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host353 = -55206273972569888310057199750287360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host353 Erdos23Certificate90H8Core.tags353_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host353 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number353_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host353 = 64688288810037174533444631614668800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host353 Erdos23Certificate90H8Core.tags353_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host353 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number353_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host353 = -1223961281114871198100993815969792000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host353 Erdos23Certificate90H8Core.tags353_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host353 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number353_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host353 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host353 = -1921769406195013085965996197553574400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost353
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host353 = -263151758128131929784868477370880 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host353).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked354 : score (matrix 8 0xa5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host354 = matrix 8 0xa5b3 :=
    Erdos23Certificate90H8.padded_eq 0xa5b3 Erdos23Certificate90H8Core.padding354 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host354 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host354 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags354_2, Erdos23Certificate90H8Core.tagOK354_2, Erdos23Certificate90H8Core.tagLabel354_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host354 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags354_3, Erdos23Certificate90H8Core.tagOK354_3, Erdos23Certificate90H8Core.tagLabel354_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host354 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags354_4, Erdos23Certificate90H8Core.tagOK354_4, Erdos23Certificate90H8Core.tagLabel354_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host354 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags354_5, Erdos23Certificate90H8Core.tagOK354_5, Erdos23Certificate90H8Core.tagLabel354_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host354 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags354_6, Erdos23Certificate90H8Core.tagOK354_6, Erdos23Certificate90H8Core.tagLabel354_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host354 = 1032487820011588923924480000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host354 tags4 tags5).trans Erdos23Certificate90H8Core.number354_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host354 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host354 Erdos23Certificate90H8Core.tags354_5 Erdos23Certificate90H8Core.tagOK354_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host354 tags5).trans (hs.trans Erdos23Certificate90H8Core.number354_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host354 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host354 tags6).trans Erdos23Certificate90H8Core.number354_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host354 = -76288479890534704235520000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host354 tags6).trans Erdos23Certificate90H8Core.number354_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host354 = -255128383387648798396219659916800000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host354 tags6).trans Erdos23Certificate90H8Core.number354_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host354 = -266254210023754469386616152648704000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host354 tags6).trans Erdos23Certificate90H8Core.number354_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host354 = -132799921719030890311680000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host354 tags6).trans Erdos23Certificate90H8Core.number354_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host354 = 21005320365045321338880000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host354 tags6).trans Erdos23Certificate90H8Core.number354_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host354 = 241705621706298189834240000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host354 tags6).trans Erdos23Certificate90H8Core.number354_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host354 = -212047090872637683505103604218050560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host354 Erdos23Certificate90H8Core.tags354_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host354 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number354_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host354 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host354 Erdos23Certificate90H8Core.tags354_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host354 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number354_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host354 = 19578616128738675601461055969689600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host354 Erdos23Certificate90H8Core.tags354_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host354 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number354_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host354 = 741006842102785885438380844083916800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host354 Erdos23Certificate90H8Core.tags354_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host354 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number354_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host354 = 175834307422081582308311967971635200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host354 Erdos23Certificate90H8Core.tags354_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host354 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number354_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host354 = -51133909747677867441077696061235200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host354 Erdos23Certificate90H8Core.tags354_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host354 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number354_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host354 = -237287878497023603675035254869790720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host354 Erdos23Certificate90H8Core.tags354_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host354 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number354_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host354 = 475878705505419456971591958645166080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host354 Erdos23Certificate90H8Core.tags354_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host354 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number354_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host354 = 839873346459359143737059746652160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host354 Erdos23Certificate90H8Core.tags354_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host354 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number354_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host354 = 7889080984734637272405352283136000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host354 Erdos23Certificate90H8Core.tags354_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host354 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number354_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host354 = 112802019568148057845801714561843200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host354 Erdos23Certificate90H8Core.tags354_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host354 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number354_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host354 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host354 = -1637200672567632433809743351427532800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost354
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host354 = -263028098337620601705765880074240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host354).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
