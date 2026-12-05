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
import Erdos23Certificate90H8CoreHost235Pairs
import Erdos23Certificate90H8CoreHost235Grams
import Erdos23Certificate90H8WideWindow225
import Erdos23Certificate90H8CoreHost236Pairs
import Erdos23Certificate90H8CoreHost236Grams
import Erdos23Certificate90H8CoreHost237Pairs
import Erdos23Certificate90H8CoreHost237Grams
import Erdos23Certificate90H8CoreHost238Pairs
import Erdos23Certificate90H8CoreHost238Grams
import Erdos23Certificate90H8CoreHost239Pairs
import Erdos23Certificate90H8CoreHost239Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked235 : score (matrix 8 0x1180473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host235 = matrix 8 0x1180473 :=
    Erdos23Certificate90H8.padded_eq 0x1180473 Erdos23Certificate90H8Core.padding235 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host235 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host235 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags235_2, Erdos23Certificate90H8Core.tagOK235_2, Erdos23Certificate90H8Core.tagLabel235_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host235 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags235_3, Erdos23Certificate90H8Core.tagOK235_3, Erdos23Certificate90H8Core.tagLabel235_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host235 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags235_4, Erdos23Certificate90H8Core.tagOK235_4, Erdos23Certificate90H8Core.tagLabel235_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host235 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags235_5, Erdos23Certificate90H8Core.tagOK235_5, Erdos23Certificate90H8Core.tagLabel235_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host235 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags235_6, Erdos23Certificate90H8Core.tagOK235_6, Erdos23Certificate90H8Core.tagLabel235_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host235 = -26822397901959871174656000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host235 tags4 tags5).trans Erdos23Certificate90H8Core.number235_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host235 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host235 Erdos23Certificate90H8Core.tags235_5 Erdos23Certificate90H8Core.tagOK235_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host235 tags5).trans (hs.trans Erdos23Certificate90H8Core.number235_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host235 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host235 tags6).trans Erdos23Certificate90H8Core.number235_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host235 = -1571519905801490505951474233794560000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host235 tags6).trans Erdos23Certificate90H8Core.number235_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host235 = -1184888287978659033318529434026496000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host235 tags6).trans Erdos23Certificate90H8Core.number235_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host235 = -271112980717533691376640000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host235 tags6).trans Erdos23Certificate90H8Core.number235_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host235 = 1596493261113661105035254293017600000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host235 tags6).trans Erdos23Certificate90H8Core.number235_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host235 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host235 tags6).trans Erdos23Certificate90H8Core.number235_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host235 = -346289847857799632962560000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host235 tags6).trans Erdos23Certificate90H8Core.number235_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host235 = -168422529095080568811749953120296960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host235 Erdos23Certificate90H8Core.tags235_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host235 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number235_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host235 = 1445480790635199771701217348570132480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host235 Erdos23Certificate90H8Core.tags235_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host235 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number235_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host235 = -35458607262417165988721253163008000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host235 symm Erdos23Certificate90H8Core.tags235_2 Erdos23Certificate90H8Core.tagOK235_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host235 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number235_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host235 = -518461232513347195743225290649661440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host235 Erdos23Certificate90H8Core.tags235_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host235 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number235_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host235 = 205659126889008115304957350800015360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host235 Erdos23Certificate90H8Core.tags235_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host235 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number235_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host235 = -30152878046569698191193244128768000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host235 symm Erdos23Certificate90H8Core.tags235_3 Erdos23Certificate90H8Core.tagOK235_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host235 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number235_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host235 = 384472411892726183005136240365793280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host235 Erdos23Certificate90H8Core.tags235_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host235 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number235_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host235 = -416482806016825160371372867862568960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host235 Erdos23Certificate90H8Core.tags235_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host235 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number235_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host235 = 2548998363427187464575945667169280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host235 Erdos23Certificate90H8Core.tags235_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host235 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number235_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host235 = 249170791526076158081823691978905600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host235 symm Erdos23Certificate90H8Core.tags235_3 Erdos23Certificate90H8Core.tagOK235_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host235 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number235_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host235 = 86685628649956502357673107619840000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host235 symm Erdos23Certificate90H8Core.tags235_3 Erdos23Certificate90H8Core.tagOK235_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host235 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number235_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host235 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host235 = 559988281369008362893082354264678400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost235
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host235 = -262871286316397566401944461224960 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host235).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked236 : score (matrix 8 0x1380473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host236 = matrix 8 0x1380473 :=
    Erdos23Certificate90H8.padded_eq 0x1380473 Erdos23Certificate90H8Core.padding236 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host236 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host236 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags236_2, Erdos23Certificate90H8Core.tagOK236_2, Erdos23Certificate90H8Core.tagLabel236_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host236 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags236_3, Erdos23Certificate90H8Core.tagOK236_3, Erdos23Certificate90H8Core.tagLabel236_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host236 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags236_4, Erdos23Certificate90H8Core.tagOK236_4, Erdos23Certificate90H8Core.tagLabel236_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host236 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags236_5, Erdos23Certificate90H8Core.tagOK236_5, Erdos23Certificate90H8Core.tagLabel236_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host236 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags236_6, Erdos23Certificate90H8Core.tagOK236_6, Erdos23Certificate90H8Core.tagLabel236_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host236 = -150803730681474985196544000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host236 tags4 tags5).trans Erdos23Certificate90H8Core.number236_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host236 = 30216131140457687040000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host236 Erdos23Certificate90H8Core.tags236_5 Erdos23Certificate90H8Core.tagOK236_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host236 tags5).trans (hs.trans Erdos23Certificate90H8Core.number236_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host236 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host236 tags6).trans Erdos23Certificate90H8Core.number236_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host236 = 46997962206861946130592647786496000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host236 tags6).trans Erdos23Certificate90H8Core.number236_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host236 = -2826880082404490109157431230615040000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host236 tags6).trans Erdos23Certificate90H8Core.number236_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host236 = 2302968338864557254845142374495232000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host236 tags6).trans Erdos23Certificate90H8Core.number236_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host236 = -766933532580740088453120000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host236 tags6).trans Erdos23Certificate90H8Core.number236_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host236 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host236 tags6).trans Erdos23Certificate90H8Core.number236_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host236 = -296185098133530906854400000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host236 tags6).trans Erdos23Certificate90H8Core.number236_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host236 = -391295337750530041369161270470768640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host236 Erdos23Certificate90H8Core.tags236_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host236 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number236_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host236 = -197917901025879377839528714883604480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host236 Erdos23Certificate90H8Core.tags236_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host236 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number236_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host236 = -64003207298467736113650555155251200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host236 symm Erdos23Certificate90H8Core.tags236_2 Erdos23Certificate90H8Core.tagOK236_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host236 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number236_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host236 = 1133212430767090484795724686119219200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host236 Erdos23Certificate90H8Core.tags236_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host236 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number236_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host236 = -824069655869514085357918336983490560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host236 Erdos23Certificate90H8Core.tags236_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host236 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number236_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host236 = 460967510209068546633059065472563200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host236 symm Erdos23Certificate90H8Core.tags236_3 Erdos23Certificate90H8Core.tagOK236_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host236 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number236_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host236 = -592136053893261941181753984657960960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host236 Erdos23Certificate90H8Core.tags236_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host236 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number236_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host236 = -106471893065982488923660458075463680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host236 Erdos23Certificate90H8Core.tags236_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host236 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number236_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host236 = -36795263121583311873543746819235840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host236 Erdos23Certificate90H8Core.tags236_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host236 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number236_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host236 = 743221872988895394987369092914636800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host236 symm Erdos23Certificate90H8Core.tags236_3 Erdos23Certificate90H8Core.tagOK236_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host236 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number236_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host236 = -19455986485170330979627534358937600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host236 symm Erdos23Certificate90H8Core.tags236_3 Erdos23Certificate90H8Core.tagOK236_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host236 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number236_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host236 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host236 = 1555100648827451823193328221195852800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost236
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host236 = -262847306242265675123744035752960 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host236).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked237 : score (matrix 8 0x2580473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host237 = matrix 8 0x2580473 :=
    Erdos23Certificate90H8.padded_eq 0x2580473 Erdos23Certificate90H8Core.padding237 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host237 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host237 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags237_2, Erdos23Certificate90H8Core.tagOK237_2, Erdos23Certificate90H8Core.tagLabel237_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host237 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags237_3, Erdos23Certificate90H8Core.tagOK237_3, Erdos23Certificate90H8Core.tagLabel237_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host237 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags237_4, Erdos23Certificate90H8Core.tagOK237_4, Erdos23Certificate90H8Core.tagLabel237_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host237 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags237_5, Erdos23Certificate90H8Core.tagOK237_5, Erdos23Certificate90H8Core.tagLabel237_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host237 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags237_6, Erdos23Certificate90H8Core.tagOK237_6, Erdos23Certificate90H8Core.tagLabel237_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host237 = -1220313377443889642360832000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host237 tags4 tags5).trans Erdos23Certificate90H8Core.number237_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host237 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host237 Erdos23Certificate90H8Core.tags237_5 Erdos23Certificate90H8Core.tagOK237_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host237 tags5).trans (hs.trans Erdos23Certificate90H8Core.number237_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host237 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host237 tags6).trans Erdos23Certificate90H8Core.number237_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host237 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host237 tags6).trans Erdos23Certificate90H8Core.number237_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host237 = 199611771062404494505791388345344000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host237 tags6).trans Erdos23Certificate90H8Core.number237_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host237 = -432799954714548219617280000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host237 tags6).trans Erdos23Certificate90H8Core.number237_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host237 = 2570775031708271718865920000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host237 tags6).trans Erdos23Certificate90H8Core.number237_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host237 = 1078087012256849023862287021246464000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host237 tags6).trans Erdos23Certificate90H8Core.number237_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host237 = -956478414894883033924579995648000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host237 tags6).trans Erdos23Certificate90H8Core.number237_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host237 = -1582748305491059901455208048037601280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host237 Erdos23Certificate90H8Core.tags237_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host237 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number237_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host237 = -690597038152664395393550207869992960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host237 Erdos23Certificate90H8Core.tags237_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host237 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number237_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host237 = -63534297092312087561053367569612800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host237 Erdos23Certificate90H8Core.tags237_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host237 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number237_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host237 = 309083951644207848270744550292459520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host237 Erdos23Certificate90H8Core.tags237_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host237 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number237_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host237 = 160138023317644304260188556897259520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host237 Erdos23Certificate90H8Core.tags237_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host237 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number237_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host237 = -133374114657969145736363471813529600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host237 Erdos23Certificate90H8Core.tags237_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host237 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number237_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host237 = -339959138680968364568923966144143360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host237 Erdos23Certificate90H8Core.tags237_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host237 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number237_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host237 = 157493152865943822082128129533583360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host237 Erdos23Certificate90H8Core.tags237_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host237 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number237_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host237 = 60655475915500045497379089689994240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host237 Erdos23Certificate90H8Core.tags237_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host237 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number237_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host237 = 14566847782993450453378383265382400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host237 Erdos23Certificate90H8Core.tags237_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host237 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number237_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host237 = -178386432813741865866813356123750400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host237 Erdos23Certificate90H8Core.tags237_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host237 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number237_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host237 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host237 = 91995111768620994666810449297587200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost237
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host237 = -262759139612803129321428986204160 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host237).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked238 : score (matrix 8 0x873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host238 = matrix 8 0x873 :=
    Erdos23Certificate90H8.padded_eq 0x873 Erdos23Certificate90H8Core.padding238 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host238 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host238 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags238_2, Erdos23Certificate90H8Core.tagOK238_2, Erdos23Certificate90H8Core.tagLabel238_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host238 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags238_3, Erdos23Certificate90H8Core.tagOK238_3, Erdos23Certificate90H8Core.tagLabel238_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host238 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags238_4, Erdos23Certificate90H8Core.tagOK238_4, Erdos23Certificate90H8Core.tagLabel238_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host238 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags238_5, Erdos23Certificate90H8Core.tagOK238_5, Erdos23Certificate90H8Core.tagLabel238_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host238 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags238_6, Erdos23Certificate90H8Core.tagOK238_6, Erdos23Certificate90H8Core.tagLabel238_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host238 = 336742652307741675190272000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host238 tags4 tags5).trans Erdos23Certificate90H8Core.number238_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host238 = -34532721303380213760000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host238 Erdos23Certificate90H8Core.tags238_5 Erdos23Certificate90H8Core.tagOK238_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host238 tags5).trans (hs.trans Erdos23Certificate90H8Core.number238_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host238 = 4839200532214647859814400000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host238 tags6).trans Erdos23Certificate90H8Core.number238_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host238 = 552466267851206683054080000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host238 tags6).trans Erdos23Certificate90H8Core.number238_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host238 = -147858617130582211983360000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host238 tags6).trans Erdos23Certificate90H8Core.number238_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host238 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host238 tags6).trans Erdos23Certificate90H8Core.number238_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host238 = -93175682613358682050560000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host238 tags6).trans Erdos23Certificate90H8Core.number238_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host238 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host238 tags6).trans Erdos23Certificate90H8Core.number238_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host238 = -931582103311021496463360000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host238 tags6).trans Erdos23Certificate90H8Core.number238_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host238 = -113696608297787623370041380927406080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host238 Erdos23Certificate90H8Core.tags238_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host238 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number238_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host238 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host238 Erdos23Certificate90H8Core.tags238_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host238 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number238_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host238 = 38645532148174396722729584610508800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host238 Erdos23Certificate90H8Core.tags238_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host238 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number238_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host238 = -1273251847168354606312220044480512000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host238 Erdos23Certificate90H8Core.tags238_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host238 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number238_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host238 = -268889877291563459335025849450065920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host238 Erdos23Certificate90H8Core.tags238_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host238 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number238_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host238 = 98865481619343469204317214058803200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host238 Erdos23Certificate90H8Core.tags238_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host238 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number238_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host238 = -1399882339489213235029698268187443200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host238 Erdos23Certificate90H8Core.tags238_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host238 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number238_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host238 = -997224831046163738987699554273443840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host238 Erdos23Certificate90H8Core.tags238_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host238 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number238_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host238 = -19586004684930399488702995972515840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host238 Erdos23Certificate90H8Core.tags238_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host238 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number238_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host238 = 203352817456757024950253798733926400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host238 Erdos23Certificate90H8Core.tags238_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host238 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number238_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host238 = 448561524566727061209856129558118400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host238 Erdos23Certificate90H8Core.tags238_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host238 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number238_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host238 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host238 = -1238417535056691978731309063324889600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost238
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host238 = -263359228449475366068429654919680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host238).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked239 : score (matrix 8 0x20873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host239 = matrix 8 0x20873 :=
    Erdos23Certificate90H8.padded_eq 0x20873 Erdos23Certificate90H8Core.padding239 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host239 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host239 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags239_2, Erdos23Certificate90H8Core.tagOK239_2, Erdos23Certificate90H8Core.tagLabel239_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host239 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags239_3, Erdos23Certificate90H8Core.tagOK239_3, Erdos23Certificate90H8Core.tagLabel239_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host239 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags239_4, Erdos23Certificate90H8Core.tagOK239_4, Erdos23Certificate90H8Core.tagLabel239_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host239 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags239_5, Erdos23Certificate90H8Core.tagOK239_5, Erdos23Certificate90H8Core.tagLabel239_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host239 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags239_6, Erdos23Certificate90H8Core.tagOK239_6, Erdos23Certificate90H8Core.tagLabel239_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host239 = 642145234823478060466176000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host239 tags4 tags5).trans Erdos23Certificate90H8Core.number239_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host239 = -34532721303380213760000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host239 Erdos23Certificate90H8Core.tags239_5 Erdos23Certificate90H8Core.tagOK239_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host239 tags5).trans (hs.trans Erdos23Certificate90H8Core.number239_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host239 = -1476635571860420303861760000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host239 tags6).trans Erdos23Certificate90H8Core.number239_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host239 = -245804380432429156208640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host239 tags6).trans Erdos23Certificate90H8Core.number239_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host239 = -144680324691114176025600000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host239 tags6).trans Erdos23Certificate90H8Core.number239_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host239 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host239 tags6).trans Erdos23Certificate90H8Core.number239_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host239 = -180066272209298257305600000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host239 tags6).trans Erdos23Certificate90H8Core.number239_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host239 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host239 tags6).trans Erdos23Certificate90H8Core.number239_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host239 = 3367675110806080231449600000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host239 tags6).trans Erdos23Certificate90H8Core.number239_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host239 = -178013611521302448133995579154944000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host239 Erdos23Certificate90H8Core.tags239_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host239 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number239_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host239 = 118618225349388065128739182587402240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host239 Erdos23Certificate90H8Core.tags239_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host239 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number239_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host239 = 99744142664032781899132242881740800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host239 Erdos23Certificate90H8Core.tags239_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host239 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number239_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host239 = -502458451384078947183012494538301440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host239 Erdos23Certificate90H8Core.tags239_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host239 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number239_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host239 = -305421233808761061535300608658329600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host239 Erdos23Certificate90H8Core.tags239_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host239 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number239_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host239 = 243335880173993867380657407254630400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host239 Erdos23Certificate90H8Core.tags239_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host239 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number239_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host239 = -748424690829118856774000082587074560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host239 Erdos23Certificate90H8Core.tags239_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host239 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number239_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host239 = -344778665938788994460318065307443200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host239 Erdos23Certificate90H8Core.tags239_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host239 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number239_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host239 = 13815712151301951105360317931601920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host239 Erdos23Certificate90H8Core.tags239_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host239 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number239_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host239 = 117638295200434153798172638946150400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host239 Erdos23Certificate90H8Core.tags239_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host239 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number239_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host239 = 236512942110433020398650858222387200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host239 Erdos23Certificate90H8Core.tags239_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host239 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number239_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host239 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host239 = -678932728856166265004832814030694400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost239
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host239 = -263109555716548626570996452874240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host239).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
