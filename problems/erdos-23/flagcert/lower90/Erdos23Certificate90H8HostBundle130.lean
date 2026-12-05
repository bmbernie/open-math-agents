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
import Erdos23Certificate90H8CoreHost130Pairs
import Erdos23Certificate90H8CoreHost130Grams
import Erdos23Certificate90H8WideWindow120
import Erdos23Certificate90H8CoreHost131Pairs
import Erdos23Certificate90H8CoreHost131Grams
import Erdos23Certificate90H8CoreHost132Pairs
import Erdos23Certificate90H8CoreHost132Grams
import Erdos23Certificate90H8CoreHost133Pairs
import Erdos23Certificate90H8CoreHost133Grams
import Erdos23Certificate90H8CoreHost134Pairs
import Erdos23Certificate90H8CoreHost134Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked130 : score (matrix 8 0x100713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host130 = matrix 8 0x100713 :=
    Erdos23Certificate90H8.padded_eq 0x100713 Erdos23Certificate90H8Core.padding130 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host130 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host130 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags130_2, Erdos23Certificate90H8Core.tagOK130_2, Erdos23Certificate90H8Core.tagLabel130_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host130 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags130_3, Erdos23Certificate90H8Core.tagOK130_3, Erdos23Certificate90H8Core.tagLabel130_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host130 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags130_4, Erdos23Certificate90H8Core.tagOK130_4, Erdos23Certificate90H8Core.tagLabel130_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host130 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags130_5, Erdos23Certificate90H8Core.tagOK130_5, Erdos23Certificate90H8Core.tagLabel130_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host130 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags130_6, Erdos23Certificate90H8Core.tagOK130_6, Erdos23Certificate90H8Core.tagLabel130_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host130 = 228541438398686267796480000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host130 tags4 tags5).trans Erdos23Certificate90H8Core.number130_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host130 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host130 Erdos23Certificate90H8Core.tags130_5 Erdos23Certificate90H8Core.tagOK130_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host130 tags5).trans (hs.trans Erdos23Certificate90H8Core.number130_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host130 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host130 tags6).trans Erdos23Certificate90H8Core.number130_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host130 = -2715397852994713530040320000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host130 tags6).trans Erdos23Certificate90H8Core.number130_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host130 = 5491162395167996574720000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host130 tags6).trans Erdos23Certificate90H8Core.number130_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host130 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host130 tags6).trans Erdos23Certificate90H8Core.number130_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host130 = 68337066773668975349760000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host130 tags6).trans Erdos23Certificate90H8Core.number130_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host130 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host130 tags6).trans Erdos23Certificate90H8Core.number130_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host130 = 63010445238131843557410984999936000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host130 tags6).trans Erdos23Certificate90H8Core.number130_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host130 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host130 Erdos23Certificate90H8Core.tags130_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host130 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number130_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host130 = 187789171659683356057520112537323520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host130 Erdos23Certificate90H8Core.tags130_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host130 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number130_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host130 = -75370877039727661230558483834470400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host130 symm Erdos23Certificate90H8Core.tags130_2 Erdos23Certificate90H8Core.tagOK130_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host130 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number130_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host130 = 535552838048752738324782385729720320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host130 Erdos23Certificate90H8Core.tags130_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host130 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number130_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host130 = 3076319229632554338181772643164160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host130 Erdos23Certificate90H8Core.tags130_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host130 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number130_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host130 = -149695821783083934315944601576192000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host130 symm Erdos23Certificate90H8Core.tags130_3 Erdos23Certificate90H8Core.tagOK130_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host130 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number130_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host130 = 602824041235738906755546725240647680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host130 Erdos23Certificate90H8Core.tags130_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host130 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number130_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host130 = -295509196424672229092881119860183040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host130 Erdos23Certificate90H8Core.tags130_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host130 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number130_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host130 = 141925052937285608642147443637437440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host130 Erdos23Certificate90H8Core.tags130_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host130 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number130_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host130 = -66997224158364274418436873991680000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host130 symm Erdos23Certificate90H8Core.tags130_3 Erdos23Certificate90H8Core.tagOK130_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host130 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number130_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host130 = 77592780820861387389352709244518400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host130 symm Erdos23Certificate90H8Core.tags130_3 Erdos23Certificate90H8Core.tagOK130_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host130 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number130_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host130 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host130 = 1388567513633989557602198498912524800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost130
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host130 = -263142028962436710040446317253120 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host130).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked131 : score (matrix 8 0x4100713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host131 = matrix 8 0x4100713 :=
    Erdos23Certificate90H8.padded_eq 0x4100713 Erdos23Certificate90H8Core.padding131 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host131 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host131 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags131_2, Erdos23Certificate90H8Core.tagOK131_2, Erdos23Certificate90H8Core.tagLabel131_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host131 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags131_3, Erdos23Certificate90H8Core.tagOK131_3, Erdos23Certificate90H8Core.tagLabel131_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host131 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags131_4, Erdos23Certificate90H8Core.tagOK131_4, Erdos23Certificate90H8Core.tagLabel131_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host131 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags131_5, Erdos23Certificate90H8Core.tagOK131_5, Erdos23Certificate90H8Core.tagLabel131_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host131 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags131_6, Erdos23Certificate90H8Core.tagOK131_6, Erdos23Certificate90H8Core.tagLabel131_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host131 = -230487506347902473134080000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host131 tags4 tags5).trans Erdos23Certificate90H8Core.number131_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host131 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host131 Erdos23Certificate90H8Core.tags131_5 Erdos23Certificate90H8Core.tagOK131_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host131 tags5).trans (hs.trans Erdos23Certificate90H8Core.number131_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host131 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host131 tags6).trans Erdos23Certificate90H8Core.number131_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host131 = -87536273172248774162299771385856000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host131 tags6).trans Erdos23Certificate90H8Core.number131_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host131 = -1426774776683134429223986810033152000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host131 tags6).trans Erdos23Certificate90H8Core.number131_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host131 = 2145260389284574836341760000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host131 tags6).trans Erdos23Certificate90H8Core.number131_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host131 = 286516779670810423848960000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host131 tags6).trans Erdos23Certificate90H8Core.number131_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host131 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host131 tags6).trans Erdos23Certificate90H8Core.number131_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host131 = -77916596726229092659648600141824000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host131 tags6).trans Erdos23Certificate90H8Core.number131_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host131 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host131 Erdos23Certificate90H8Core.tags131_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host131 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number131_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host131 = -845820393335904683041737105863761920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host131 Erdos23Certificate90H8Core.tags131_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host131 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number131_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host131 = -12550082918111871170994962296012800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host131 symm Erdos23Certificate90H8Core.tags131_2 Erdos23Certificate90H8Core.tagOK131_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host131 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number131_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host131 = 338182304654937341266208009696747520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host131 Erdos23Certificate90H8Core.tags131_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host131 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number131_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host131 = 185656408771635276638460981289267200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host131 Erdos23Certificate90H8Core.tags131_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host131 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number131_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host131 = -103668140315918444520145794713395200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host131 symm Erdos23Certificate90H8Core.tags131_3 Erdos23Certificate90H8Core.tagOK131_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host131 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number131_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host131 = -93790308541099996475294905817948160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host131 Erdos23Certificate90H8Core.tags131_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host131 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number131_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host131 = -104759351181272235509446694562570240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host131 Erdos23Certificate90H8Core.tags131_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host131 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number131_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host131 = 54604899820052758408127841945753600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host131 Erdos23Certificate90H8Core.tags131_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host131 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number131_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host131 = -81421493475753361471655545785446400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host131 symm Erdos23Certificate90H8Core.tags131_3 Erdos23Certificate90H8Core.tagOK131_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host131 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number131_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host131 = -17055134038533922191176487955660800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host131 symm Erdos23Certificate90H8Core.tags131_3 Erdos23Certificate90H8Core.tagOK131_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host131 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number131_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host131 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host131 = 71296532256634638045531099033542400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost131
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host131 = -262742277464009011418746590316800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host131).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked132 : score (matrix 8 0x8100713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host132 = matrix 8 0x8100713 :=
    Erdos23Certificate90H8.padded_eq 0x8100713 Erdos23Certificate90H8Core.padding132 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host132 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host132 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags132_2, Erdos23Certificate90H8Core.tagOK132_2, Erdos23Certificate90H8Core.tagLabel132_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host132 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags132_3, Erdos23Certificate90H8Core.tagOK132_3, Erdos23Certificate90H8Core.tagLabel132_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host132 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags132_4, Erdos23Certificate90H8Core.tagOK132_4, Erdos23Certificate90H8Core.tagLabel132_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host132 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags132_5, Erdos23Certificate90H8Core.tagOK132_5, Erdos23Certificate90H8Core.tagLabel132_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host132 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags132_6, Erdos23Certificate90H8Core.tagOK132_6, Erdos23Certificate90H8Core.tagLabel132_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host132 = -1455948451557863920419840000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host132 tags4 tags5).trans Erdos23Certificate90H8Core.number132_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host132 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host132 Erdos23Certificate90H8Core.tags132_5 Erdos23Certificate90H8Core.tagOK132_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host132 tags5).trans (hs.trans Erdos23Certificate90H8Core.number132_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host132 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host132 tags6).trans Erdos23Certificate90H8Core.number132_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host132 = -181810283888144330496000000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host132 tags6).trans Erdos23Certificate90H8Core.number132_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host132 = -672816138049074283155367449329664000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host132 tags6).trans Erdos23Certificate90H8Core.number132_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host132 = 236949864746832676454400000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host132 tags6).trans Erdos23Certificate90H8Core.number132_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host132 = 1558976000533981971701760000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host132 tags6).trans Erdos23Certificate90H8Core.number132_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host132 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host132 tags6).trans Erdos23Certificate90H8Core.number132_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host132 = -70994287650824825801647343164416000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host132 tags6).trans Erdos23Certificate90H8Core.number132_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host132 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host132 Erdos23Certificate90H8Core.tags132_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host132 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number132_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host132 = -86743855732561770166611537790218240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host132 Erdos23Certificate90H8Core.tags132_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host132 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number132_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host132 = -99350265158556457921104604122316800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host132 symm Erdos23Certificate90H8Core.tags132_2 Erdos23Certificate90H8Core.tagOK132_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host132 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number132_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host132 = -110852749615076294175727757344419840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host132 Erdos23Certificate90H8Core.tags132_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host132 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number132_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host132 = -63925676365206770241425000618065920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host132 Erdos23Certificate90H8Core.tags132_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host132 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number132_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host132 = -183481120756582048028837120419584000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host132 symm Erdos23Certificate90H8Core.tags132_3 Erdos23Certificate90H8Core.tagOK132_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host132 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number132_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host132 = -379228969436220096254759454576906240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host132 Erdos23Certificate90H8Core.tags132_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host132 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number132_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host132 = 177311407852690073182342454165729280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host132 Erdos23Certificate90H8Core.tags132_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host132 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number132_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host132 = -35915753471322412558173399297653760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host132 Erdos23Certificate90H8Core.tags132_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host132 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number132_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host132 = 117949162759624435871786403323289600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host132 symm Erdos23Certificate90H8Core.tags132_3 Erdos23Certificate90H8Core.tagOK132_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host132 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number132_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host132 = 362312239809564330485948348660121600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host132 symm Erdos23Certificate90H8Core.tags132_3 Erdos23Certificate90H8Core.tagOK132_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host132 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number132_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host132 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host132 = 887305855479877348927013189862489600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost132
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host132 = -263020498862372596243270651614720 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host132).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked133 : score (matrix 8 0x110713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host133 = matrix 8 0x110713 :=
    Erdos23Certificate90H8.padded_eq 0x110713 Erdos23Certificate90H8Core.padding133 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host133 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host133 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags133_2, Erdos23Certificate90H8Core.tagOK133_2, Erdos23Certificate90H8Core.tagLabel133_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host133 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags133_3, Erdos23Certificate90H8Core.tagOK133_3, Erdos23Certificate90H8Core.tagLabel133_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host133 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags133_4, Erdos23Certificate90H8Core.tagOK133_4, Erdos23Certificate90H8Core.tagLabel133_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host133 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags133_5, Erdos23Certificate90H8Core.tagOK133_5, Erdos23Certificate90H8Core.tagLabel133_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host133 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags133_6, Erdos23Certificate90H8Core.tagOK133_6, Erdos23Certificate90H8Core.tagLabel133_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host133 = 706294754533830105262080000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host133 tags4 tags5).trans Erdos23Certificate90H8Core.number133_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host133 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host133 Erdos23Certificate90H8Core.tags133_5 Erdos23Certificate90H8Core.tagOK133_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host133 tags5).trans (hs.trans Erdos23Certificate90H8Core.number133_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host133 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host133 tags6).trans Erdos23Certificate90H8Core.number133_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host133 = 949988242080312185963520000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host133 tags6).trans Erdos23Certificate90H8Core.number133_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host133 = -570373383047743969757419610935296000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host133 tags6).trans Erdos23Certificate90H8Core.number133_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host133 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host133 tags6).trans Erdos23Certificate90H8Core.number133_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host133 = -509050840920793608729600000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host133 tags6).trans Erdos23Certificate90H8Core.number133_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host133 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host133 tags6).trans Erdos23Certificate90H8Core.number133_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host133 = -157250030356991260846080000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host133 tags6).trans Erdos23Certificate90H8Core.number133_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host133 = 56067827952928410814251583572756480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host133 Erdos23Certificate90H8Core.tags133_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host133 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number133_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host133 = -64420491313382695749538957711964160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host133 Erdos23Certificate90H8Core.tags133_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host133 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number133_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host133 = -70725996688358473831947387130675200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host133 symm Erdos23Certificate90H8Core.tags133_2 Erdos23Certificate90H8Core.tagOK133_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host133 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number133_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host133 = -513551309673040359080697926230118400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host133 Erdos23Certificate90H8Core.tags133_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host133 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number133_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host133 = -25989562617186398587553978816348160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host133 Erdos23Certificate90H8Core.tags133_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host133 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number133_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host133 = -122940127981682488487037378477772800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host133 symm Erdos23Certificate90H8Core.tags133_3 Erdos23Certificate90H8Core.tagOK133_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host133 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number133_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host133 = -730849612971742767153174172423864320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host133 Erdos23Certificate90H8Core.tags133_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host133 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number133_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host133 = -443426665137397816464303478682480640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host133 Erdos23Certificate90H8Core.tags133_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host133 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number133_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host133 = -49046526292035983351079082267008000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host133 Erdos23Certificate90H8Core.tags133_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host133 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number133_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host133 = -69302540921490655883094205690675200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host133 symm Erdos23Certificate90H8Core.tags133_3 Erdos23Certificate90H8Core.tagOK133_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host133 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number133_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host133 = 353933070206593533894160607423692800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host133 symm Erdos23Certificate90H8Core.tags133_3 Erdos23Certificate90H8Core.tagOK133_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host133 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number133_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host133 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host133 = 1260380349335707407674755071122016000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost133
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host133 = -262843812474834312758916247737600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host133).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked134 : score (matrix 8 0x310713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host134 = matrix 8 0x310713 :=
    Erdos23Certificate90H8.padded_eq 0x310713 Erdos23Certificate90H8Core.padding134 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host134 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host134 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags134_2, Erdos23Certificate90H8Core.tagOK134_2, Erdos23Certificate90H8Core.tagLabel134_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host134 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags134_3, Erdos23Certificate90H8Core.tagOK134_3, Erdos23Certificate90H8Core.tagLabel134_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host134 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags134_4, Erdos23Certificate90H8Core.tagOK134_4, Erdos23Certificate90H8Core.tagLabel134_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host134 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags134_5, Erdos23Certificate90H8Core.tagOK134_5, Erdos23Certificate90H8Core.tagLabel134_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host134 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags134_6, Erdos23Certificate90H8Core.tagOK134_6, Erdos23Certificate90H8Core.tagLabel134_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host134 = -44305523098648496391168000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host134 tags4 tags5).trans Erdos23Certificate90H8Core.number134_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host134 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host134 Erdos23Certificate90H8Core.tags134_5 Erdos23Certificate90H8Core.tagOK134_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host134 tags5).trans (hs.trans Erdos23Certificate90H8Core.number134_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host134 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host134 tags6).trans Erdos23Certificate90H8Core.number134_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host134 = 974574591432233359518720000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host134 tags6).trans Erdos23Certificate90H8Core.number134_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host134 = -853573030550241281280000000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host134 tags6).trans Erdos23Certificate90H8Core.number134_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host134 = -51840407068440388231680000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host134 tags6).trans Erdos23Certificate90H8Core.number134_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host134 = -514055468445909489792000000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host134 tags6).trans Erdos23Certificate90H8Core.number134_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host134 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host134 tags6).trans Erdos23Certificate90H8Core.number134_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host134 = -29101780925675251154832897119232000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host134 tags6).trans Erdos23Certificate90H8Core.number134_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host134 = 113003272584162287127073178134225920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host134 Erdos23Certificate90H8Core.tags134_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host134 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number134_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host134 = -963826598226444099401886246427760640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host134 Erdos23Certificate90H8Core.tags134_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host134 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number134_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host134 = -73584572760978056282951521483161600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host134 symm Erdos23Certificate90H8Core.tags134_2 Erdos23Certificate90H8Core.tagOK134_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host134 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number134_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host134 = -78440116492196199270084416126791680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host134 Erdos23Certificate90H8Core.tags134_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host134 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number134_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host134 = -27378216749496686887727155715235840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host134 Erdos23Certificate90H8Core.tags134_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host134 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number134_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host134 = -115837994672360064331481180921702400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host134 symm Erdos23Certificate90H8Core.tags134_3 Erdos23Certificate90H8Core.tagOK134_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host134 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number134_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host134 = -197734340284922352652285892199874560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host134 Erdos23Certificate90H8Core.tags134_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host134 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number134_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host134 = 37365718901727047819783640824770560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host134 Erdos23Certificate90H8Core.tags134_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host134 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number134_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host134 = 1520987962748380550999286512908800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host134 Erdos23Certificate90H8Core.tags134_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host134 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number134_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host134 = -11198481012009796782028653361152000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host134 symm Erdos23Certificate90H8Core.tags134_3 Erdos23Certificate90H8Core.tagOK134_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host134 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number134_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host134 = 317602865939082571924246518482534400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host134 symm Erdos23Certificate90H8Core.tags134_3 Erdos23Certificate90H8Core.tagOK134_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host134 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number134_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host134 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host134 = 1516546329671493520332098408215142400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost134
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host134 = -262763795874995185204931185328640 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host134).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
