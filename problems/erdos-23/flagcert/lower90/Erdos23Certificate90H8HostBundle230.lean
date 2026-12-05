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
import Erdos23Certificate90H8CoreHost230Pairs
import Erdos23Certificate90H8CoreHost230Grams
import Erdos23Certificate90H8WideWindow225
import Erdos23Certificate90H8CoreHost231Pairs
import Erdos23Certificate90H8CoreHost231Grams
import Erdos23Certificate90H8CoreHost232Pairs
import Erdos23Certificate90H8CoreHost232Grams
import Erdos23Certificate90H8CoreHost233Pairs
import Erdos23Certificate90H8CoreHost233Grams
import Erdos23Certificate90H8CoreHost234Pairs
import Erdos23Certificate90H8CoreHost234Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked230 : score (matrix 8 0x8080473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host230 = matrix 8 0x8080473 :=
    Erdos23Certificate90H8.padded_eq 0x8080473 Erdos23Certificate90H8Core.padding230 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host230 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host230 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags230_2, Erdos23Certificate90H8Core.tagOK230_2, Erdos23Certificate90H8Core.tagLabel230_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host230 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags230_3, Erdos23Certificate90H8Core.tagOK230_3, Erdos23Certificate90H8Core.tagLabel230_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host230 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags230_4, Erdos23Certificate90H8Core.tagOK230_4, Erdos23Certificate90H8Core.tagLabel230_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host230 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags230_5, Erdos23Certificate90H8Core.tagOK230_5, Erdos23Certificate90H8Core.tagLabel230_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host230 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags230_6, Erdos23Certificate90H8Core.tagOK230_6, Erdos23Certificate90H8Core.tagLabel230_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host230 = 534785317544079833527296000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host230 tags4 tags5).trans Erdos23Certificate90H8Core.number230_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host230 = 47482491792147793920000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host230 Erdos23Certificate90H8Core.tags230_5 Erdos23Certificate90H8Core.tagOK230_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host230 tags5).trans (hs.trans Erdos23Certificate90H8Core.number230_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host230 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host230 tags6).trans Erdos23Certificate90H8Core.number230_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host230 = -2012452243761796829387189394259968000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host230 tags6).trans Erdos23Certificate90H8Core.number230_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host230 = -925116553597101793793175918440448000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host230 tags6).trans Erdos23Certificate90H8Core.number230_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host230 = 518070313335452425067520000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host230 tags6).trans Erdos23Certificate90H8Core.number230_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host230 = 464381363155600104063261376656384000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host230 tags6).trans Erdos23Certificate90H8Core.number230_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host230 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host230 tags6).trans Erdos23Certificate90H8Core.number230_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host230 = -648186143305477232870857725714432000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host230 tags6).trans Erdos23Certificate90H8Core.number230_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host230 = 384407702262901095508837861191567360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host230 Erdos23Certificate90H8Core.tags230_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host230 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number230_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host230 = 34473012499861551392919002634977280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host230 Erdos23Certificate90H8Core.tags230_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host230 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number230_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host230 = -66823631473098950817769031609548800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host230 symm Erdos23Certificate90H8Core.tags230_2 Erdos23Certificate90H8Core.tagOK230_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host230 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number230_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host230 = -280386451580809252191077083981271040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host230 Erdos23Certificate90H8Core.tags230_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host230 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number230_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host230 = -144136283122690961123196956780482560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host230 Erdos23Certificate90H8Core.tags230_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host230 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number230_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host230 = -95426134500074185581506369896089600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host230 symm Erdos23Certificate90H8Core.tags230_3 Erdos23Certificate90H8Core.tagOK230_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host230 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number230_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host230 = 722903319915333478597809564183244800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host230 Erdos23Certificate90H8Core.tags230_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host230 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number230_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host230 = 211345589240766646374819286202019840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host230 Erdos23Certificate90H8Core.tags230_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host230 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number230_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host230 = 6963047834831291114911695154314240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host230 Erdos23Certificate90H8Core.tags230_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host230 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number230_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host230 = 57251901257668159781069757852518400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host230 symm Erdos23Certificate90H8Core.tags230_3 Erdos23Certificate90H8Core.tagOK230_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host230 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number230_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host230 = 240856259266558641287175425350041600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host230 symm Erdos23Certificate90H8Core.tags230_3 Erdos23Certificate90H8Core.tagOK230_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host230 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number230_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host230 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host230 = 949344200124750512038093696445779200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost230
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host230 = -262923111097673091058815011393280 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host230).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked231 : score (matrix 8 0x180473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host231 = matrix 8 0x180473 :=
    Erdos23Certificate90H8.padded_eq 0x180473 Erdos23Certificate90H8Core.padding231 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host231 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host231 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags231_2, Erdos23Certificate90H8Core.tagOK231_2, Erdos23Certificate90H8Core.tagLabel231_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host231 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags231_3, Erdos23Certificate90H8Core.tagOK231_3, Erdos23Certificate90H8Core.tagLabel231_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host231 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags231_4, Erdos23Certificate90H8Core.tagOK231_4, Erdos23Certificate90H8Core.tagLabel231_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host231 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags231_5, Erdos23Certificate90H8Core.tagOK231_5, Erdos23Certificate90H8Core.tagLabel231_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host231 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags231_6, Erdos23Certificate90H8Core.tagOK231_6, Erdos23Certificate90H8Core.tagLabel231_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host231 = 1421679678958514545016832000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host231 tags4 tags5).trans Erdos23Certificate90H8Core.number231_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host231 = 47482491792147793920000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host231 Erdos23Certificate90H8Core.tags231_5 Erdos23Certificate90H8Core.tagOK231_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host231 tags5).trans (hs.trans Erdos23Certificate90H8Core.number231_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host231 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host231 tags6).trans Erdos23Certificate90H8Core.number231_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host231 = -2900018196695997006981120000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host231 tags6).trans Erdos23Certificate90H8Core.number231_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host231 = 2731521074896413203889835754224128000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host231 tags6).trans Erdos23Certificate90H8Core.number231_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host231 = -218075246969946688143360000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host231 tags6).trans Erdos23Certificate90H8Core.number231_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host231 = -400495631369408190443520000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host231 tags6).trans Erdos23Certificate90H8Core.number231_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host231 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host231 tags6).trans Erdos23Certificate90H8Core.number231_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host231 = -715076964125476973475840000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host231 tags6).trans Erdos23Certificate90H8Core.number231_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host231 = -917009377242458473731953275451965440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host231 Erdos23Certificate90H8Core.tags231_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host231 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number231_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host231 = -646644593640270521341965116835348480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host231 Erdos23Certificate90H8Core.tags231_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host231 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number231_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host231 = -101436239563958347727762679024844800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host231 symm Erdos23Certificate90H8Core.tags231_2 Erdos23Certificate90H8Core.tagOK231_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host231 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number231_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host231 = 1084079797752584743390021498875740160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host231 Erdos23Certificate90H8Core.tags231_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host231 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number231_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host231 = 133713705320129973348840264491581440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host231 Erdos23Certificate90H8Core.tags231_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host231 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number231_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host231 = -217293014903819110458116577559142400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host231 symm Erdos23Certificate90H8Core.tags231_3 Erdos23Certificate90H8Core.tagOK231_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host231 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number231_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host231 = 234013023744623797357615002587873280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host231 Erdos23Certificate90H8Core.tags231_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host231 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number231_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host231 = -95505957897681433774723466309959680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host231 Erdos23Certificate90H8Core.tags231_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host231 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number231_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host231 = 329128342720449691065524877763061760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host231 Erdos23Certificate90H8Core.tags231_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host231 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number231_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host231 = 119739487616758045380202680161894400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host231 symm Erdos23Certificate90H8Core.tags231_3 Erdos23Certificate90H8Core.tagOK231_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host231 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number231_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host231 = -83721021417777985619241088253952000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host231 symm Erdos23Certificate90H8Core.tags231_3 Erdos23Certificate90H8Core.tagOK231_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host231 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number231_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host231 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host231 = 193655239178412788890470736106112000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost231
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host231 = -263401846760149438259389224821760 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host231).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked232 : score (matrix 8 0x380473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host232 = matrix 8 0x380473 :=
    Erdos23Certificate90H8.padded_eq 0x380473 Erdos23Certificate90H8Core.padding232 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host232 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host232 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags232_2, Erdos23Certificate90H8Core.tagOK232_2, Erdos23Certificate90H8Core.tagLabel232_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host232 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags232_3, Erdos23Certificate90H8Core.tagOK232_3, Erdos23Certificate90H8Core.tagLabel232_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host232 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags232_4, Erdos23Certificate90H8Core.tagOK232_4, Erdos23Certificate90H8Core.tagLabel232_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host232 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags232_5, Erdos23Certificate90H8Core.tagOK232_5, Erdos23Certificate90H8Core.tagLabel232_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host232 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags232_6, Erdos23Certificate90H8Core.tagOK232_6, Erdos23Certificate90H8Core.tagLabel232_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host232 = 1249622183683579557519360000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host232 tags4 tags5).trans Erdos23Certificate90H8Core.number232_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host232 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host232 Erdos23Certificate90H8Core.tags232_5 Erdos23Certificate90H8Core.tagOK232_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host232 tags5).trans (hs.trans Erdos23Certificate90H8Core.number232_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host232 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host232 tags6).trans Erdos23Certificate90H8Core.number232_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host232 = -2635100308137942375413760000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host232 tags6).trans Erdos23Certificate90H8Core.number232_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host232 = -1502663223775063365083005023905280000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host232 tags6).trans Erdos23Certificate90H8Core.number232_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host232 = 512702383657215721052160000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host232 tags6).trans Erdos23Certificate90H8Core.number232_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host232 = -520823351052018089349120000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host232 tags6).trans Erdos23Certificate90H8Core.number232_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host232 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host232 tags6).trans Erdos23Certificate90H8Core.number232_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host232 = -583064813693738125854720000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host232 tags6).trans Erdos23Certificate90H8Core.number232_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host232 = -15616591309294588030705525180293120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host232 Erdos23Certificate90H8Core.tags232_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host232 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number232_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host232 = -356009359421732663494302145539932160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host232 Erdos23Certificate90H8Core.tags232_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host232 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number232_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host232 = -136679871652285346524538871142809600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host232 symm Erdos23Certificate90H8Core.tags232_2 Erdos23Certificate90H8Core.tagOK232_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host232 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number232_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host232 = 416015953734983001548446614479708160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host232 Erdos23Certificate90H8Core.tags232_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host232 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number232_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host232 = 242831050236137568615970281445785600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host232 Erdos23Certificate90H8Core.tags232_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host232 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number232_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host232 = -62427845597342440090273433996083200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host232 symm Erdos23Certificate90H8Core.tags232_3 Erdos23Certificate90H8Core.tagOK232_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host232 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number232_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host232 = 1015925050135255557871875521365770240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host232 Erdos23Certificate90H8Core.tags232_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host232 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number232_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host232 = 154066550016805135889926091304960000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host232 Erdos23Certificate90H8Core.tags232_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host232 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number232_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host232 = -141405823693576307886489563488880640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host232 Erdos23Certificate90H8Core.tags232_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host232 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number232_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host232 = 107058740763569972640622117852262400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host232 symm Erdos23Certificate90H8Core.tags232_3 Erdos23Certificate90H8Core.tagOK232_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host232 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number232_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host232 = 267337600073081851782775771319500800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host232 symm Erdos23Certificate90H8Core.tags232_3 Erdos23Certificate90H8Core.tagOK232_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host232 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number232_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host232 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host232 = 1949119354019140257316732942931251200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost232
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host232 = -263010546921937009045222554040320 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host232).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked233 : score (matrix 8 0x580473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host233 = matrix 8 0x580473 :=
    Erdos23Certificate90H8.padded_eq 0x580473 Erdos23Certificate90H8Core.padding233 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host233 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host233 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags233_2, Erdos23Certificate90H8Core.tagOK233_2, Erdos23Certificate90H8Core.tagLabel233_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host233 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags233_3, Erdos23Certificate90H8Core.tagOK233_3, Erdos23Certificate90H8Core.tagLabel233_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host233 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags233_4, Erdos23Certificate90H8Core.tagOK233_4, Erdos23Certificate90H8Core.tagLabel233_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host233 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags233_5, Erdos23Certificate90H8Core.tagOK233_5, Erdos23Certificate90H8Core.tagLabel233_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host233 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags233_6, Erdos23Certificate90H8Core.tagOK233_6, Erdos23Certificate90H8Core.tagLabel233_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host233 = 197877303989340617714688000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host233 tags4 tags5).trans Erdos23Certificate90H8Core.number233_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host233 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host233 Erdos23Certificate90H8Core.tags233_5 Erdos23Certificate90H8Core.tagOK233_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host233 tags5).trans (hs.trans Erdos23Certificate90H8Core.number233_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host233 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host233 tags6).trans Erdos23Certificate90H8Core.number233_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host233 = 974574591432233359518720000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host233 tags6).trans Erdos23Certificate90H8Core.number233_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host233 = -68081110314454269439323732135936000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host233 tags6).trans Erdos23Certificate90H8Core.number233_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host233 = -836711665620087518553600000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host233 tags6).trans Erdos23Certificate90H8Core.number233_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host233 = 271664044681795228108800000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host233 tags6).trans Erdos23Certificate90H8Core.number233_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host233 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host233 tags6).trans Erdos23Certificate90H8Core.number233_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host233 = -34367015479100795080825945780224000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host233 tags6).trans Erdos23Certificate90H8Core.number233_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host233 = 83698428756457351630447970871582720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host233 Erdos23Certificate90H8Core.tags233_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host233 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number233_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host233 = -468752257094006899266926978241699840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host233 Erdos23Certificate90H8Core.tags233_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host233 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number233_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host233 = -50446751096616945384584730584678400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host233 symm Erdos23Certificate90H8Core.tags233_2 Erdos23Certificate90H8Core.tagOK233_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host233 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number233_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host233 = -761247475192559033553423227601162240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host233 Erdos23Certificate90H8Core.tags233_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host233 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number233_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host233 = 180742780221134018399677642562426880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host233 Erdos23Certificate90H8Core.tags233_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host233 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number233_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host233 = -90590571782602784163079730091878400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host233 symm Erdos23Certificate90H8Core.tags233_3 Erdos23Certificate90H8Core.tagOK233_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host233 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number233_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host233 = 394924686744667193835635363567247360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host233 Erdos23Certificate90H8Core.tags233_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host233 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number233_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host233 = -161155104173260981113056888303493120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host233 Erdos23Certificate90H8Core.tags233_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host233 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number233_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host233 = -26100675375688224525082624192926720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host233 Erdos23Certificate90H8Core.tags233_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host233 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number233_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host233 = 11798628809762622183702887581286400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host233 symm Erdos23Certificate90H8Core.tags233_3 Erdos23Certificate90H8Core.tagOK233_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host233 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number233_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host233 = -266041791841174419847531903097241600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host233 symm Erdos23Certificate90H8Core.tags233_3 Erdos23Certificate90H8Core.tagOK233_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host233 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number233_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host233 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host233 = 647951031119651834154909220759929600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost233
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host233 = -262922214509645380854674686767360 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host233).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked234 : score (matrix 8 0xd80473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host234 = matrix 8 0xd80473 :=
    Erdos23Certificate90H8.padded_eq 0xd80473 Erdos23Certificate90H8Core.padding234 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host234 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host234 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags234_2, Erdos23Certificate90H8Core.tagOK234_2, Erdos23Certificate90H8Core.tagLabel234_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host234 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags234_3, Erdos23Certificate90H8Core.tagOK234_3, Erdos23Certificate90H8Core.tagLabel234_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host234 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags234_4, Erdos23Certificate90H8Core.tagOK234_4, Erdos23Certificate90H8Core.tagLabel234_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host234 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags234_5, Erdos23Certificate90H8Core.tagOK234_5, Erdos23Certificate90H8Core.tagLabel234_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host234 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags234_6, Erdos23Certificate90H8Core.tagOK234_6, Erdos23Certificate90H8Core.tagLabel234_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host234 = -1530772830152762746023936000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host234 tags4 tags5).trans Erdos23Certificate90H8Core.number234_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host234 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host234 Erdos23Certificate90H8Core.tags234_5 Erdos23Certificate90H8Core.tagOK234_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host234 tags5).trans (hs.trans Erdos23Certificate90H8Core.number234_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host234 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host234 tags6).trans Erdos23Certificate90H8Core.number234_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host234 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host234 tags6).trans Erdos23Certificate90H8Core.number234_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host234 = 1682163586460060352711184842897408000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host234 tags6).trans Erdos23Certificate90H8Core.number234_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host234 = -987772278373497954007061125819392000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host234 tags6).trans Erdos23Certificate90H8Core.number234_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host234 = -942679661957012374001526990292992000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host234 tags6).trans Erdos23Certificate90H8Core.number234_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host234 = -3047283051494766948864000000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host234 tags6).trans Erdos23Certificate90H8Core.number234_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host234 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host234 tags6).trans Erdos23Certificate90H8Core.number234_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host234 = 1275878738637469111072010663663677440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host234 Erdos23Certificate90H8Core.tags234_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host234 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number234_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host234 = -506054640087666487336828975695912960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host234 Erdos23Certificate90H8Core.tags234_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host234 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number234_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host234 = -59964609928994370992472374181888000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host234 symm Erdos23Certificate90H8Core.tags234_2 Erdos23Certificate90H8Core.tagOK234_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host234 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number234_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host234 = 517369187193312201417770500088156160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host234 Erdos23Certificate90H8Core.tags234_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host234 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number234_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host234 = 131751748429376392991179867090329600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host234 Erdos23Certificate90H8Core.tags234_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host234 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number234_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host234 = 34888024013189774516762902580736000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host234 symm Erdos23Certificate90H8Core.tags234_3 Erdos23Certificate90H8Core.tagOK234_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host234 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number234_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host234 = 452516896488566251766905793301749760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host234 Erdos23Certificate90H8Core.tags234_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host234 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number234_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host234 = 553693014064205794541981625995427840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host234 Erdos23Certificate90H8Core.tags234_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host234 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number234_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host234 = 29541030241679334451223217880243200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host234 Erdos23Certificate90H8Core.tags234_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host234 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number234_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host234 = 73591882550052591840625465401600000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host234 symm Erdos23Certificate90H8Core.tags234_3 Erdos23Certificate90H8Core.tagOK234_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host234 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number234_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host234 = -61806026930608729532634553692979200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host234 symm Erdos23Certificate90H8Core.tags234_3 Erdos23Certificate90H8Core.tagOK234_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host234 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number234_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host234 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host234 = 2384676008026849334824657725874348800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost234
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host234 = -262982820548470624157414909487360 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host234).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
