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
import Erdos23Certificate90H8CoreHost260Pairs
import Erdos23Certificate90H8CoreHost260Grams
import Erdos23Certificate90H8WideWindow255
import Erdos23Certificate90H8CoreHost261Pairs
import Erdos23Certificate90H8CoreHost261Grams
import Erdos23Certificate90H8CoreHost262Pairs
import Erdos23Certificate90H8CoreHost262Grams
import Erdos23Certificate90H8CoreHost263Pairs
import Erdos23Certificate90H8CoreHost263Grams
import Erdos23Certificate90H8CoreHost264Pairs
import Erdos23Certificate90H8CoreHost264Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked260 : score (matrix 8 0x8004873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host260 = matrix 8 0x8004873 :=
    Erdos23Certificate90H8.padded_eq 0x8004873 Erdos23Certificate90H8Core.padding260 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host260 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host260 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags260_2, Erdos23Certificate90H8Core.tagOK260_2, Erdos23Certificate90H8Core.tagLabel260_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host260 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags260_3, Erdos23Certificate90H8Core.tagOK260_3, Erdos23Certificate90H8Core.tagLabel260_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host260 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags260_4, Erdos23Certificate90H8Core.tagOK260_4, Erdos23Certificate90H8Core.tagLabel260_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host260 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags260_5, Erdos23Certificate90H8Core.tagOK260_5, Erdos23Certificate90H8Core.tagLabel260_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host260 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags260_6, Erdos23Certificate90H8Core.tagOK260_6, Erdos23Certificate90H8Core.tagLabel260_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host260 = 160813246405042643005440000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host260 tags4 tags5).trans Erdos23Certificate90H8Core.number260_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host260 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host260 Erdos23Certificate90H8Core.tags260_5 Erdos23Certificate90H8Core.tagOK260_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host260 tags5).trans (hs.trans Erdos23Certificate90H8Core.number260_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host260 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host260 tags6).trans Erdos23Certificate90H8Core.number260_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host260 = -147731940576309948324604369330176000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host260 tags6).trans Erdos23Certificate90H8Core.number260_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host260 = 461976181124460469125120000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host260 tags6).trans Erdos23Certificate90H8Core.number260_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host260 = 1270603449732303400440050098790400000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host260 tags6).trans Erdos23Certificate90H8Core.number260_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host260 = 916024783790029013173522622638080000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host260 tags6).trans Erdos23Certificate90H8Core.number260_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host260 = 449566339713175103569920000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host260 tags6).trans Erdos23Certificate90H8Core.number260_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host260 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host260 tags6).trans Erdos23Certificate90H8Core.number260_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host260 = -185458195565388444275076418717962240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host260 Erdos23Certificate90H8Core.tags260_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host260 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number260_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host260 = -559297465538496059125730296383897600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host260 Erdos23Certificate90H8Core.tags260_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host260 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number260_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host260 = -44781155391777667680317446324224000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host260 symm Erdos23Certificate90H8Core.tags260_2 Erdos23Certificate90H8Core.tagOK260_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host260 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number260_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host260 = -349211334496000928609988248947015680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host260 Erdos23Certificate90H8Core.tags260_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host260 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number260_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host260 = 217378119439992854764960413349601280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host260 Erdos23Certificate90H8Core.tags260_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host260 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number260_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host260 = -112683379938273428128744019626598400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host260 symm Erdos23Certificate90H8Core.tags260_3 Erdos23Certificate90H8Core.tagOK260_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host260 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number260_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host260 = 147928156378685515316471013564088320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host260 Erdos23Certificate90H8Core.tags260_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host260 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number260_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host260 = -675259565861694473984875214449336320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host260 Erdos23Certificate90H8Core.tags260_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host260 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number260_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host260 = 153023595645017363595381536684175360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host260 Erdos23Certificate90H8Core.tags260_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host260 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number260_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host260 = 94586002587922917574739638712217600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host260 symm Erdos23Certificate90H8Core.tags260_3 Erdos23Certificate90H8Core.tagOK260_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host260 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number260_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host260 = -883852989585834160782917009650483200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host260 symm Erdos23Certificate90H8Core.tags260_3 Erdos23Certificate90H8Core.tagOK260_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host260 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number260_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host260 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host260 = -913886926278535780485522197937177600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost260
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host260 = -263078415681610832169897628308480 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host260).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked261 : score (matrix 8 0xc873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host261 = matrix 8 0xc873 :=
    Erdos23Certificate90H8.padded_eq 0xc873 Erdos23Certificate90H8Core.padding261 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host261 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host261 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags261_2, Erdos23Certificate90H8Core.tagOK261_2, Erdos23Certificate90H8Core.tagLabel261_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host261 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags261_3, Erdos23Certificate90H8Core.tagOK261_3, Erdos23Certificate90H8Core.tagLabel261_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host261 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags261_4, Erdos23Certificate90H8Core.tagOK261_4, Erdos23Certificate90H8Core.tagLabel261_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host261 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags261_5, Erdos23Certificate90H8Core.tagOK261_5, Erdos23Certificate90H8Core.tagLabel261_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host261 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags261_6, Erdos23Certificate90H8Core.tagOK261_6, Erdos23Certificate90H8Core.tagLabel261_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host261 = 1140199814400104275614720000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host261 tags4 tags5).trans Erdos23Certificate90H8Core.number261_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host261 = 47482491792147793920000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host261 Erdos23Certificate90H8Core.tags261_5 Erdos23Certificate90H8Core.tagOK261_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host261 tags5).trans (hs.trans Erdos23Certificate90H8Core.number261_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host261 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host261 tags6).trans Erdos23Certificate90H8Core.number261_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host261 = 3720493828363772090695680000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host261 tags6).trans Erdos23Certificate90H8Core.number261_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host261 = -818911471912337354664960000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host261 tags6).trans Erdos23Certificate90H8Core.number261_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host261 = -237549146391224719349760000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host261 tags6).trans Erdos23Certificate90H8Core.number261_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host261 = -139085014736449997107200000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host261 tags6).trans Erdos23Certificate90H8Core.number261_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host261 = -375071615727678146749769812601856000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host261 tags6).trans Erdos23Certificate90H8Core.number261_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host261 = -562483234631104738237440000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host261 tags6).trans Erdos23Certificate90H8Core.number261_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host261 = -17699842862371541139223666318755840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host261 Erdos23Certificate90H8Core.tags261_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host261 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number261_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host261 = -57458093284975074079024896829194240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host261 Erdos23Certificate90H8Core.tags261_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host261 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number261_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host261 = -49918376484063719348193067710873600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host261 symm Erdos23Certificate90H8Core.tags261_2 Erdos23Certificate90H8Core.tagOK261_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host261 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number261_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host261 = -156570863500309565423101762235289600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host261 Erdos23Certificate90H8Core.tags261_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host261 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number261_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host261 = 56534141601009112043709643050516480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host261 Erdos23Certificate90H8Core.tags261_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host261 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number261_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host261 = -240935455807522595175048632391628800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host261 symm Erdos23Certificate90H8Core.tags261_3 Erdos23Certificate90H8Core.tagOK261_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host261 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number261_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host261 = 51847923703804907476283153944657920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host261 Erdos23Certificate90H8Core.tags261_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host261 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number261_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host261 = -251427224174989313190425665266524160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host261 Erdos23Certificate90H8Core.tags261_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host261 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number261_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host261 = -81608176631035820157669257182540800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host261 Erdos23Certificate90H8Core.tags261_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host261 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number261_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host261 = -40828610725228169281875089937715200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host261 symm Erdos23Certificate90H8Core.tags261_3 Erdos23Certificate90H8Core.tagOK261_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host261 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number261_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host261 = -176345452531831443817423289234227200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host261 symm Erdos23Certificate90H8Core.tags261_3 Erdos23Certificate90H8Core.tagOK261_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host261 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number261_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host261 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host261 = -1810928444292024461679131689024684800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost261
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host261 = -262823832308479649854031738115840 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host261).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked262 : score (matrix 8 0x20c873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host262 = matrix 8 0x20c873 :=
    Erdos23Certificate90H8.padded_eq 0x20c873 Erdos23Certificate90H8Core.padding262 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host262 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host262 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags262_2, Erdos23Certificate90H8Core.tagOK262_2, Erdos23Certificate90H8Core.tagLabel262_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host262 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags262_3, Erdos23Certificate90H8Core.tagOK262_3, Erdos23Certificate90H8Core.tagLabel262_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host262 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags262_4, Erdos23Certificate90H8Core.tagOK262_4, Erdos23Certificate90H8Core.tagLabel262_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host262 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags262_5, Erdos23Certificate90H8Core.tagOK262_5, Erdos23Certificate90H8Core.tagLabel262_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host262 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags262_6, Erdos23Certificate90H8Core.tagOK262_6, Erdos23Certificate90H8Core.tagLabel262_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host262 = 1078109255386619914106880000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host262 tags4 tags5).trans Erdos23Certificate90H8Core.number262_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host262 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host262 Erdos23Certificate90H8Core.tags262_5 Erdos23Certificate90H8Core.tagOK262_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host262 tags5).trans (hs.trans Erdos23Certificate90H8Core.number262_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host262 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host262 tags6).trans Erdos23Certificate90H8Core.number262_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host262 = 4179687490828864796221440000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host262 tags6).trans Erdos23Certificate90H8Core.number262_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host262 = -1527353661182119463024640000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host262 tags6).trans Erdos23Certificate90H8Core.number262_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host262 = -702339266437316890905600000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host262 tags6).trans Erdos23Certificate90H8Core.number262_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host262 = -273363101714636781281280000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host262 tags6).trans Erdos23Certificate90H8Core.number262_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host262 = -311056158137509830555892878870528000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host262 tags6).trans Erdos23Certificate90H8Core.number262_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host262 = -651589310293351805168640000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host262 tags6).trans Erdos23Certificate90H8Core.number262_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host262 = 73064309586659449630213256664698880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host262 Erdos23Certificate90H8Core.tags262_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host262 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number262_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host262 = -24436270334180687424034417238937600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host262 Erdos23Certificate90H8Core.tags262_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host262 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number262_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host262 = -143083819786413513923491554813542400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host262 symm Erdos23Certificate90H8Core.tags262_2 Erdos23Certificate90H8Core.tagOK262_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host262 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number262_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host262 = -263248572105505799557918198133391360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host262 Erdos23Certificate90H8Core.tags262_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host262 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number262_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host262 = 651245228196841628256165486035128320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host262 Erdos23Certificate90H8Core.tags262_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host262 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number262_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host262 = -239663304887739852105547248051302400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host262 symm Erdos23Certificate90H8Core.tags262_3 Erdos23Certificate90H8Core.tagOK262_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host262 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number262_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host262 = 568215543464697655856784594926223360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host262 Erdos23Certificate90H8Core.tags262_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host262 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number262_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host262 = -1450325756679751976863927573545984000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host262 Erdos23Certificate90H8Core.tags262_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host262 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number262_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host262 = -209134512098491214909534139223633920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host262 Erdos23Certificate90H8Core.tags262_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host262 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number262_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host262 = -160921110926081613777629481439948800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host262 symm Erdos23Certificate90H8Core.tags262_3 Erdos23Certificate90H8Core.tagOK262_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host262 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number262_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host262 = -16495806615484711412313621312307200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host262 symm Erdos23Certificate90H8Core.tags262_3 Erdos23Certificate90H8Core.tagOK262_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host262 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number262_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host262 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host262 = -616423320539400723725195331462720000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost262
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host262 = -262832807998680084161106466245120 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host262).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked263 : score (matrix 8 0x40c873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host263 = matrix 8 0x40c873 :=
    Erdos23Certificate90H8.padded_eq 0x40c873 Erdos23Certificate90H8Core.padding263 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host263 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host263 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags263_2, Erdos23Certificate90H8Core.tagOK263_2, Erdos23Certificate90H8Core.tagLabel263_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host263 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags263_3, Erdos23Certificate90H8Core.tagOK263_3, Erdos23Certificate90H8Core.tagLabel263_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host263 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags263_4, Erdos23Certificate90H8Core.tagOK263_4, Erdos23Certificate90H8Core.tagLabel263_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host263 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags263_5, Erdos23Certificate90H8Core.tagOK263_5, Erdos23Certificate90H8Core.tagLabel263_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host263 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags263_6, Erdos23Certificate90H8Core.tagOK263_6, Erdos23Certificate90H8Core.tagLabel263_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host263 = 867359274006725187545088000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host263 tags4 tags5).trans Erdos23Certificate90H8Core.number263_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host263 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host263 Erdos23Certificate90H8Core.tags263_5 Erdos23Certificate90H8Core.tagOK263_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host263 tags5).trans (hs.trans Erdos23Certificate90H8Core.number263_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host263 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host263 tags6).trans Erdos23Certificate90H8Core.number263_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host263 = 3991006774718003974348800000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host263 tags6).trans Erdos23Certificate90H8Core.number263_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host263 = 364013943468134305167360000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host263 tags6).trans Erdos23Certificate90H8Core.number263_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host263 = -1328984285354357183354880000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host263 tags6).trans Erdos23Certificate90H8Core.number263_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host263 = 282755095328177751121920000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host263 tags6).trans Erdos23Certificate90H8Core.number263_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host263 = -341184709405167901981746371536896000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host263 tags6).trans Erdos23Certificate90H8Core.number263_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host263 = 170403699860925118156800000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host263 tags6).trans Erdos23Certificate90H8Core.number263_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host263 = 1929395578774336228527244111912550400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host263 Erdos23Certificate90H8Core.tags263_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host263 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number263_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host263 = -39915660338625670219098583079546880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host263 Erdos23Certificate90H8Core.tags263_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host263 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number263_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host263 = -96256011111599099802116115107020800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host263 symm Erdos23Certificate90H8Core.tags263_2 Erdos23Certificate90H8Core.tagOK263_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host263 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number263_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host263 = -893418670094148472978583228392243200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host263 Erdos23Certificate90H8Core.tags263_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host263 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number263_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host263 = -235643511507764421408393127254835200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host263 Erdos23Certificate90H8Core.tags263_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host263 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number263_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host263 = -321810805060592095263551428995379200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host263 symm Erdos23Certificate90H8Core.tags263_3 Erdos23Certificate90H8Core.tagOK263_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host263 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number263_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host263 = -1667625435634084396934734482929418240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host263 Erdos23Certificate90H8Core.tags263_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host263 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number263_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host263 = 130715826208784681177467025043701760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host263 Erdos23Certificate90H8Core.tags263_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host263 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number263_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host263 = -2770145523908953502436395080212480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host263 Erdos23Certificate90H8Core.tags263_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host263 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number263_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host263 = -252941142020720914557370846579507200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host263 symm Erdos23Certificate90H8Core.tags263_3 Erdos23Certificate90H8Core.tagOK263_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host263 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number263_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host263 = -477431975532716431463591034598195200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host263 symm Erdos23Certificate90H8Core.tags263_3 Erdos23Certificate90H8Core.tagOK263_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host263 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number263_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host263 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host263 = -2077930830447507234819970455584371200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost263
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host263 = -262989666105530241792932181373440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host263).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked264 : score (matrix 8 0x80c873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host264 = matrix 8 0x80c873 :=
    Erdos23Certificate90H8.padded_eq 0x80c873 Erdos23Certificate90H8Core.padding264 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host264 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host264 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags264_2, Erdos23Certificate90H8Core.tagOK264_2, Erdos23Certificate90H8Core.tagLabel264_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host264 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags264_3, Erdos23Certificate90H8Core.tagOK264_3, Erdos23Certificate90H8Core.tagLabel264_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host264 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags264_4, Erdos23Certificate90H8Core.tagOK264_4, Erdos23Certificate90H8Core.tagLabel264_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host264 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags264_5, Erdos23Certificate90H8Core.tagOK264_5, Erdos23Certificate90H8Core.tagLabel264_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host264 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags264_6, Erdos23Certificate90H8Core.tagOK264_6, Erdos23Certificate90H8Core.tagLabel264_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host264 = 739951009062151582789632000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host264 tags4 tags5).trans Erdos23Certificate90H8Core.number264_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host264 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host264 Erdos23Certificate90H8Core.tags264_5 Erdos23Certificate90H8Core.tagOK264_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host264 tags5).trans (hs.trans Erdos23Certificate90H8Core.number264_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host264 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host264 tags6).trans Erdos23Certificate90H8Core.number264_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host264 = 959951332170759066969600000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host264 tags6).trans Erdos23Certificate90H8Core.number264_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host264 = -706896513623616982364160000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host264 tags6).trans Erdos23Certificate90H8Core.number264_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host264 = 1422985791238521134929920000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host264 tags6).trans Erdos23Certificate90H8Core.number264_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host264 = -294054975932503494804480000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host264 tags6).trans Erdos23Certificate90H8Core.number264_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host264 = -334545631268768018869496489376768000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host264 tags6).trans Erdos23Certificate90H8Core.number264_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host264 = -77981165812853681495040000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host264 tags6).trans Erdos23Certificate90H8Core.number264_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host264 = -953438724801821789302280364620835840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host264 Erdos23Certificate90H8Core.tags264_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host264 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number264_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host264 = 28445501960515963559800761151933440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host264 Erdos23Certificate90H8Core.tags264_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host264 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number264_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host264 = 2683725256290273818261171045990400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host264 symm Erdos23Certificate90H8Core.tags264_2 Erdos23Certificate90H8Core.tagOK264_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host264 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number264_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host264 = 25998623758490801435803868231761920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host264 Erdos23Certificate90H8Core.tags264_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host264 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number264_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host264 = 188297678723808842902600813412935680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host264 Erdos23Certificate90H8Core.tags264_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host264 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number264_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host264 = -53777989517505335014156371863654400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host264 symm Erdos23Certificate90H8Core.tags264_3 Erdos23Certificate90H8Core.tagOK264_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host264 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number264_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host264 = -3092298941507628622476543920455680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host264 Erdos23Certificate90H8Core.tags264_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host264 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number264_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host264 = 460690521544267119390675722868264960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host264 Erdos23Certificate90H8Core.tags264_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host264 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number264_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host264 = -17843399048187453567511987295347200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host264 Erdos23Certificate90H8Core.tags264_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host264 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number264_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host264 = -124921485773938676513903271191193600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host264 symm Erdos23Certificate90H8Core.tags264_3 Erdos23Certificate90H8Core.tagOK264_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host264 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number264_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host264 = -146817934874429562968126729070182400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host264 symm Erdos23Certificate90H8Core.tags264_3 Erdos23Certificate90H8Core.tagOK264_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host264 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number264_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host264 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host264 = -1115896971226347805867565385194956800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost264
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host264 = -262907106675643592902805822507520 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host264).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
