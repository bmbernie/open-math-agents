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
import Erdos23Certificate90H8CoreHost270Pairs
import Erdos23Certificate90H8CoreHost270Grams
import Erdos23Certificate90H8WideWindow270
import Erdos23Certificate90H8CoreHost271Pairs
import Erdos23Certificate90H8CoreHost271Grams
import Erdos23Certificate90H8CoreHost272Pairs
import Erdos23Certificate90H8CoreHost272Grams
import Erdos23Certificate90H8CoreHost273Pairs
import Erdos23Certificate90H8CoreHost273Grams
import Erdos23Certificate90H8CoreHost274Pairs
import Erdos23Certificate90H8CoreHost274Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked270 : score (matrix 8 0x1024873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host270 = matrix 8 0x1024873 :=
    Erdos23Certificate90H8.padded_eq 0x1024873 Erdos23Certificate90H8Core.padding270 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host270 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host270 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags270_2, Erdos23Certificate90H8Core.tagOK270_2, Erdos23Certificate90H8Core.tagLabel270_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host270 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags270_3, Erdos23Certificate90H8Core.tagOK270_3, Erdos23Certificate90H8Core.tagLabel270_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host270 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags270_4, Erdos23Certificate90H8Core.tagOK270_4, Erdos23Certificate90H8Core.tagLabel270_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host270 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags270_5, Erdos23Certificate90H8Core.tagOK270_5, Erdos23Certificate90H8Core.tagLabel270_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host270 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags270_6, Erdos23Certificate90H8Core.tagOK270_6, Erdos23Certificate90H8Core.tagLabel270_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host270 = 478914589300265266046976000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host270 tags4 tags5).trans Erdos23Certificate90H8Core.number270_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host270 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host270 Erdos23Certificate90H8Core.tags270_5 Erdos23Certificate90H8Core.tagOK270_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host270 tags5).trans (hs.trans Erdos23Certificate90H8Core.number270_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host270 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host270 tags6).trans Erdos23Certificate90H8Core.number270_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host270 = -263612527463032808417280000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host270 tags6).trans Erdos23Certificate90H8Core.number270_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host270 = -926403206684725507941272979689472000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host270 tags6).trans Erdos23Certificate90H8Core.number270_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host270 = -212126545582878777016320000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host270 tags6).trans Erdos23Certificate90H8Core.number270_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host270 = 1864815004183123990609920000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host270 tags6).trans Erdos23Certificate90H8Core.number270_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host270 = -331099792765034885377724257837056000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host270 tags6).trans Erdos23Certificate90H8Core.number270_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host270 = -88750637178210464854938662854656000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host270 tags6).trans Erdos23Certificate90H8Core.number270_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host270 = 574334259709839240641576491482531840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host270 Erdos23Certificate90H8Core.tags270_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host270 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number270_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host270 = 253881009793969327160921232718202880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host270 Erdos23Certificate90H8Core.tags270_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host270 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number270_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host270 = 73458156563214619788828737903001600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host270 symm Erdos23Certificate90H8Core.tags270_2 Erdos23Certificate90H8Core.tagOK270_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host270 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number270_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host270 = 434500540279695976661012587969290240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host270 Erdos23Certificate90H8Core.tags270_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host270 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number270_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host270 = 107654454001719446366040902437785600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host270 Erdos23Certificate90H8Core.tags270_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host270 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number270_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host270 = 185613590490237594828700975898726400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host270 symm Erdos23Certificate90H8Core.tags270_3 Erdos23Certificate90H8Core.tagOK270_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host270 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number270_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host270 = -994925646305073230835406638775357440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host270 Erdos23Certificate90H8Core.tags270_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host270 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number270_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host270 = -617917708483411968682344493585182720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host270 Erdos23Certificate90H8Core.tags270_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host270 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number270_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host270 = 48266175546776621929164693463587840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host270 Erdos23Certificate90H8Core.tags270_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host270 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number270_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host270 = 4618712546583989832565498695168000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host270 symm Erdos23Certificate90H8Core.tags270_3 Erdos23Certificate90H8Core.tagOK270_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host270 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number270_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host270 = 55124766250497152183668753524326400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host270 symm Erdos23Certificate90H8Core.tags270_3 Erdos23Certificate90H8Core.tagOK270_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host270 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number270_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host270 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host270 = -646607764388095831097933069887142400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost270
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host270 = -262570184540248173844228536245760 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host270).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked271 : score (matrix 8 0x2024873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host271 = matrix 8 0x2024873 :=
    Erdos23Certificate90H8.padded_eq 0x2024873 Erdos23Certificate90H8Core.padding271 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host271 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host271 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags271_2, Erdos23Certificate90H8Core.tagOK271_2, Erdos23Certificate90H8Core.tagLabel271_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host271 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags271_3, Erdos23Certificate90H8Core.tagOK271_3, Erdos23Certificate90H8Core.tagLabel271_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host271 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags271_4, Erdos23Certificate90H8Core.tagOK271_4, Erdos23Certificate90H8Core.tagLabel271_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host271 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags271_5, Erdos23Certificate90H8Core.tagOK271_5, Erdos23Certificate90H8Core.tagLabel271_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host271 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags271_6, Erdos23Certificate90H8Core.tagOK271_6, Erdos23Certificate90H8Core.tagLabel271_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host271 = -535542219905578670518272000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host271 tags4 tags5).trans Erdos23Certificate90H8Core.number271_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host271 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host271 Erdos23Certificate90H8Core.tags271_5 Erdos23Certificate90H8Core.tagOK271_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host271 tags5).trans (hs.trans Erdos23Certificate90H8Core.number271_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host271 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host271 tags6).trans Erdos23Certificate90H8Core.number271_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host271 = 424974052193235910041600000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host271 tags6).trans Erdos23Certificate90H8Core.number271_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host271 = 420658351869210084302128622369280000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host271 tags6).trans Erdos23Certificate90H8Core.number271_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host271 = 304649826103070584012800000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host271 tags6).trans Erdos23Certificate90H8Core.number271_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host271 = -82344811159890323573760000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host271 tags6).trans Erdos23Certificate90H8Core.number271_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host271 = -322327535558834966760388182417408000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host271 tags6).trans Erdos23Certificate90H8Core.number271_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host271 = -178743900234210252790452645888000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host271 tags6).trans Erdos23Certificate90H8Core.number271_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host271 = 19249837563393079674452141847920640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host271 Erdos23Certificate90H8Core.tags271_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host271 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number271_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host271 = 629894957229399264099019614423982080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host271 Erdos23Certificate90H8Core.tags271_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host271 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number271_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host271 = 75579978790603986021766038719692800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host271 symm Erdos23Certificate90H8Core.tags271_2 Erdos23Certificate90H8Core.tagOK271_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host271 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number271_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host271 = -405904505858403662701986036464148480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host271 Erdos23Certificate90H8Core.tags271_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host271 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number271_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host271 = 27851856582865772913959858797854720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host271 Erdos23Certificate90H8Core.tags271_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host271 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number271_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host271 = 138758516064783196911082042497331200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host271 symm Erdos23Certificate90H8Core.tags271_3 Erdos23Certificate90H8Core.tagOK271_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host271 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number271_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host271 = 681981844736195237017729107071078400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host271 Erdos23Certificate90H8Core.tags271_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host271 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number271_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host271 = -75480038611903732775182334921687040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host271 Erdos23Certificate90H8Core.tags271_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host271 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number271_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host271 = 136846164623838402410897199018931200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host271 Erdos23Certificate90H8Core.tags271_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host271 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number271_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host271 = -169305904903943454243816309356851200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host271 symm Erdos23Certificate90H8Core.tags271_3 Erdos23Certificate90H8Core.tagOK271_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host271 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number271_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host271 = -193778291656694227663440398263910400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host271 symm Erdos23Certificate90H8Core.tags271_3 Erdos23Certificate90H8Core.tagOK271_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host271 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number271_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host271 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host271 = -1114695531979207088554218437568921600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost271
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host271 = -262886311792079158419526892743680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host271).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked272 : score (matrix 8 0x4024873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host272 = matrix 8 0x4024873 :=
    Erdos23Certificate90H8.padded_eq 0x4024873 Erdos23Certificate90H8Core.padding272 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host272 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host272 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags272_2, Erdos23Certificate90H8Core.tagOK272_2, Erdos23Certificate90H8Core.tagLabel272_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host272 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags272_3, Erdos23Certificate90H8Core.tagOK272_3, Erdos23Certificate90H8Core.tagLabel272_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host272 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags272_4, Erdos23Certificate90H8Core.tagOK272_4, Erdos23Certificate90H8Core.tagLabel272_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host272 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags272_5, Erdos23Certificate90H8Core.tagOK272_5, Erdos23Certificate90H8Core.tagLabel272_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host272 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags272_6, Erdos23Certificate90H8Core.tagOK272_6, Erdos23Certificate90H8Core.tagLabel272_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host272 = 781807445501761224032256000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host272 tags4 tags5).trans Erdos23Certificate90H8Core.number272_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host272 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host272 Erdos23Certificate90H8Core.tags272_5 Erdos23Certificate90H8Core.tagOK272_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host272 tags5).trans (hs.trans Erdos23Certificate90H8Core.number272_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host272 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host272 tags6).trans Erdos23Certificate90H8Core.number272_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host272 = 319592361838845450218989151093760000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host272 tags6).trans Erdos23Certificate90H8Core.number272_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host272 = 957647527164691503952876749425664000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host272 tags6).trans Erdos23Certificate90H8Core.number272_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host272 = -212126545582878777016320000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host272 tags6).trans Erdos23Certificate90H8Core.number272_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host272 = 469050486066486127964160000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host272 tags6).trans Erdos23Certificate90H8Core.number272_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host272 = -331099792765034885377724257837056000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host272 tags6).trans Erdos23Certificate90H8Core.number272_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host272 = 117366434273508442767360000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host272 tags6).trans Erdos23Certificate90H8Core.number272_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host272 = -15664066357819505258428700996044800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host272 Erdos23Certificate90H8Core.tags272_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host272 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number272_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host272 = 1037945728499991416710013552618280960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host272 Erdos23Certificate90H8Core.tags272_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host272 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number272_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host272 = 74985152437276409159791615505203200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host272 symm Erdos23Certificate90H8Core.tags272_2 Erdos23Certificate90H8Core.tagOK272_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host272 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number272_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host272 = 113195926198508934709312554059366400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host272 Erdos23Certificate90H8Core.tags272_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host272 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number272_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host272 = 209148875146359982654155719730339840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host272 Erdos23Certificate90H8Core.tags272_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host272 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number272_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host272 = 118525308323730210840790793196748800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host272 symm Erdos23Certificate90H8Core.tags272_3 Erdos23Certificate90H8Core.tagOK272_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host272 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number272_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host272 = 299676720473147789760212158016839680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host272 Erdos23Certificate90H8Core.tags272_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host272 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number272_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host272 = -824020589714010767943962951298170880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host272 Erdos23Certificate90H8Core.tags272_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host272 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number272_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host272 = -59165786898513473481182105338506240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host272 Erdos23Certificate90H8Core.tags272_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host272 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number272_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host272 = -141720599357091853237908271570636800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host272 symm Erdos23Certificate90H8Core.tags272_3 Erdos23Certificate90H8Core.tagOK272_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host272 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number272_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host272 = -322818777123338457810521842640486400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host272 symm Erdos23Certificate90H8Core.tags272_3 Erdos23Certificate90H8Core.tagOK272_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host272 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number272_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host272 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host272 = -2592588642704789215324060828618675200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost272
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host272 = -262834579169442680190664653373440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host272).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked273 : score (matrix 8 0x8024873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host273 = matrix 8 0x8024873 :=
    Erdos23Certificate90H8.padded_eq 0x8024873 Erdos23Certificate90H8Core.padding273 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host273 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host273 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags273_2, Erdos23Certificate90H8Core.tagOK273_2, Erdos23Certificate90H8Core.tagLabel273_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host273 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags273_3, Erdos23Certificate90H8Core.tagOK273_3, Erdos23Certificate90H8Core.tagLabel273_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host273 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags273_4, Erdos23Certificate90H8Core.tagOK273_4, Erdos23Certificate90H8Core.tagLabel273_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host273 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags273_5, Erdos23Certificate90H8Core.tagOK273_5, Erdos23Certificate90H8Core.tagLabel273_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host273 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags273_6, Erdos23Certificate90H8Core.tagOK273_6, Erdos23Certificate90H8Core.tagLabel273_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host273 = -445939017589863256402944000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host273 tags4 tags5).trans Erdos23Certificate90H8Core.number273_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host273 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host273 Erdos23Certificate90H8Core.tags273_5 Erdos23Certificate90H8Core.tagOK273_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host273 tags5).trans (hs.trans Erdos23Certificate90H8Core.number273_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host273 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host273 tags6).trans Erdos23Certificate90H8Core.number273_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host273 = -83491103014913878232554602146304000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host273 tags6).trans Erdos23Certificate90H8Core.number273_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host273 = 526171496735176522143252131713536000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host273 tags6).trans Erdos23Certificate90H8Core.number273_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host273 = -212126545582878777016320000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host273 tags6).trans Erdos23Certificate90H8Core.number273_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host273 = 541706409211890606408755359515648000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host273 tags6).trans Erdos23Certificate90H8Core.number273_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host273 = 498220906474216354150751889936384000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host273 tags6).trans Erdos23Certificate90H8Core.number273_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host273 = -16765432587455110841203405102080000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host273 tags6).trans Erdos23Certificate90H8Core.number273_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host273 = -46525693709159969747569885875916800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host273 Erdos23Certificate90H8Core.tags273_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host273 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number273_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host273 = 123486844062269566206898764283837440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host273 Erdos23Certificate90H8Core.tags273_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host273 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number273_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host273 = -11363426313054399423327324753100800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host273 symm Erdos23Certificate90H8Core.tags273_2 Erdos23Certificate90H8Core.tagOK273_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host273 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number273_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host273 = 209897415476959296342667474195292160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host273 Erdos23Certificate90H8Core.tags273_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host273 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number273_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host273 = 114665335843834362311672953555630080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host273 Erdos23Certificate90H8Core.tags273_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host273 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number273_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host273 = -32746548310765373946604451740416000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host273 symm Erdos23Certificate90H8Core.tags273_3 Erdos23Certificate90H8Core.tagOK273_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host273 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number273_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host273 = -144267165899653283946568323862179840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host273 Erdos23Certificate90H8Core.tags273_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host273 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number273_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host273 = -510400080668803758075500043458764800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host273 Erdos23Certificate90H8Core.tags273_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host273 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number273_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host273 = 31857671375778236287953027989852160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host273 Erdos23Certificate90H8Core.tags273_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host273 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number273_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host273 = 53343208182969231128256774980044800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host273 symm Erdos23Certificate90H8Core.tags273_3 Erdos23Certificate90H8Core.tagOK273_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host273 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number273_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host273 = -54028660193255061100260883700121600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host273 symm Erdos23Certificate90H8Core.tags273_3 Erdos23Certificate90H8Core.tagOK273_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host273 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number273_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host273 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host273 = -541958805108238586688208205266003200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost273
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host273 = -263191614947280440852749734662400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host273).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked274 : score (matrix 8 0x34873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host274 = matrix 8 0x34873 :=
    Erdos23Certificate90H8.padded_eq 0x34873 Erdos23Certificate90H8Core.padding274 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host274 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host274 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags274_2, Erdos23Certificate90H8Core.tagOK274_2, Erdos23Certificate90H8Core.tagLabel274_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host274 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags274_3, Erdos23Certificate90H8Core.tagOK274_3, Erdos23Certificate90H8Core.tagLabel274_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host274 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags274_4, Erdos23Certificate90H8Core.tagOK274_4, Erdos23Certificate90H8Core.tagLabel274_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host274 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags274_5, Erdos23Certificate90H8Core.tagOK274_5, Erdos23Certificate90H8Core.tagLabel274_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host274 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags274_6, Erdos23Certificate90H8Core.tagOK274_6, Erdos23Certificate90H8Core.tagLabel274_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host274 = 1169142469549687675671552000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host274 tags4 tags5).trans Erdos23Certificate90H8Core.number274_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host274 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host274 Erdos23Certificate90H8Core.tags274_5 Erdos23Certificate90H8Core.tagOK274_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host274 tags5).trans (hs.trans Erdos23Certificate90H8Core.number274_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host274 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host274 tags6).trans Erdos23Certificate90H8Core.number274_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host274 = 1014608924290477573263360000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host274 tags6).trans Erdos23Certificate90H8Core.number274_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host274 = 565750278921438816856397803381248000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host274 tags6).trans Erdos23Certificate90H8Core.number274_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host274 = -635108765395166743001619999697920000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host274 tags6).trans Erdos23Certificate90H8Core.number274_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host274 = -56642670364264331719680000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host274 tags6).trans Erdos23Certificate90H8Core.number274_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host274 = -390149793772746304330466500902912000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host274 tags6).trans Erdos23Certificate90H8Core.number274_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host274 = 208725128569715143034880000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host274 tags6).trans Erdos23Certificate90H8Core.number274_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host274 = -64494089497110868609217954566717440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host274 Erdos23Certificate90H8Core.tags274_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host274 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number274_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host274 = 61154497238034128613723214660915200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host274 Erdos23Certificate90H8Core.tags274_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host274 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number274_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host274 = -28796547319822577170248696697651200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host274 symm Erdos23Certificate90H8Core.tags274_2 Erdos23Certificate90H8Core.tagOK274_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host274 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number274_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host274 = 173557828035977538711198421285908480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host274 Erdos23Certificate90H8Core.tags274_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host274 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number274_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host274 = -87373429899551232606810801421578240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host274 Erdos23Certificate90H8Core.tags274_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host274 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number274_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host274 = -156942661954169432582324911299225600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host274 symm Erdos23Certificate90H8Core.tags274_3 Erdos23Certificate90H8Core.tagOK274_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host274 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number274_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host274 = 196308945640637887309920039132794880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host274 Erdos23Certificate90H8Core.tags274_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host274 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number274_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host274 = -171131157132077476230724597157498880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host274 Erdos23Certificate90H8Core.tags274_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host274 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number274_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host274 = -42455681206890221299663738047820800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host274 Erdos23Certificate90H8Core.tags274_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host274 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number274_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host274 = -22779111250343495935896255700992000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host274 symm Erdos23Certificate90H8Core.tags274_3 Erdos23Certificate90H8Core.tagOK274_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host274 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number274_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host274 = -24394318494631648498835287828070400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host274 symm Erdos23Certificate90H8Core.tags274_3 Erdos23Certificate90H8Core.tagOK274_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host274 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number274_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host274 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host274 = -1748091992476861342274360911388582400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost274
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host274 = -262835051364170318818176248102400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host274).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
