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
import Erdos23Certificate90H8CoreHost150Pairs
import Erdos23Certificate90H8CoreHost150Grams
import Erdos23Certificate90H8WideWindow150
import Erdos23Certificate90H8CoreHost151Pairs
import Erdos23Certificate90H8CoreHost151Grams
import Erdos23Certificate90H8CoreHost152Pairs
import Erdos23Certificate90H8CoreHost152Grams
import Erdos23Certificate90H8CoreHost153Pairs
import Erdos23Certificate90H8CoreHost153Grams
import Erdos23Certificate90H8CoreHost154Pairs
import Erdos23Certificate90H8CoreHost154Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked150 : score (matrix 8 0x8009b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host150 = matrix 8 0x8009b13 :=
    Erdos23Certificate90H8.padded_eq 0x8009b13 Erdos23Certificate90H8Core.padding150 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host150 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host150 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags150_2, Erdos23Certificate90H8Core.tagOK150_2, Erdos23Certificate90H8Core.tagLabel150_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host150 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags150_3, Erdos23Certificate90H8Core.tagOK150_3, Erdos23Certificate90H8Core.tagLabel150_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host150 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags150_4, Erdos23Certificate90H8Core.tagOK150_4, Erdos23Certificate90H8Core.tagLabel150_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host150 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags150_5, Erdos23Certificate90H8Core.tagOK150_5, Erdos23Certificate90H8Core.tagLabel150_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host150 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags150_6, Erdos23Certificate90H8Core.tagOK150_6, Erdos23Certificate90H8Core.tagLabel150_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host150 = -1517046678834169878033408000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host150 tags4 tags5).trans Erdos23Certificate90H8Core.number150_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host150 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host150 Erdos23Certificate90H8Core.tags150_5 Erdos23Certificate90H8Core.tagOK150_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host150 tags5).trans (hs.trans Erdos23Certificate90H8Core.number150_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host150 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host150 tags6).trans Erdos23Certificate90H8Core.number150_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host150 = -131806263731516404208640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host150 tags6).trans Erdos23Certificate90H8Core.number150_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host150 = 165473975145648430356480000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host150 tags6).trans Erdos23Certificate90H8Core.number150_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host150 = 516776371685949361029120000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host150 tags6).trans Erdos23Certificate90H8Core.number150_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host150 = 1986930176300525167810560000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host150 tags6).trans Erdos23Certificate90H8Core.number150_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host150 = -713131400336711662817280000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host150 tags6).trans Erdos23Certificate90H8Core.number150_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host150 = -61966359202541283920440894270464000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host150 tags6).trans Erdos23Certificate90H8Core.number150_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host150 = -254154506011701772649890757694842880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host150 Erdos23Certificate90H8Core.tags150_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host150 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number150_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host150 = -274485896858080868193578495472537600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host150 Erdos23Certificate90H8Core.tags150_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host150 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number150_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host150 = -14116388233251844425968103555072000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host150 symm Erdos23Certificate90H8Core.tags150_2 Erdos23Certificate90H8Core.tagOK150_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host150 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number150_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host150 = 466865068729843966927395105611735040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host150 Erdos23Certificate90H8Core.tags150_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host150 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number150_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host150 = 150781138679879209682811017738588160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host150 Erdos23Certificate90H8Core.tags150_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host150 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number150_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host150 = -45025206605729557786476577177344000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host150 symm Erdos23Certificate90H8Core.tags150_3 Erdos23Certificate90H8Core.tagOK150_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host150 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number150_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host150 = -543787354772567113110952582967132160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host150 Erdos23Certificate90H8Core.tags150_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host150 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number150_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host150 = 72330734796281748268734802435522560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host150 Erdos23Certificate90H8Core.tags150_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host150 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number150_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host150 = -4769146901276359720550506197150720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host150 Erdos23Certificate90H8Core.tags150_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host150 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number150_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host150 = 139952794861932757471377403859404800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host150 symm Erdos23Certificate90H8Core.tags150_3 Erdos23Certificate90H8Core.tagOK150_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host150 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number150_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host150 = 137669295857667680352966243316531200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host150 symm Erdos23Certificate90H8Core.tags150_3 Erdos23Certificate90H8Core.tagOK150_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host150 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number150_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host150 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host150 = -76753582337888789502139688573856000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost150
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host150 = -263227767707212469881032946617600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host150).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked151 : score (matrix 8 0xc009b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host151 = matrix 8 0xc009b13 :=
    Erdos23Certificate90H8.padded_eq 0xc009b13 Erdos23Certificate90H8Core.padding151 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host151 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host151 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags151_2, Erdos23Certificate90H8Core.tagOK151_2, Erdos23Certificate90H8Core.tagLabel151_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host151 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags151_3, Erdos23Certificate90H8Core.tagOK151_3, Erdos23Certificate90H8Core.tagLabel151_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host151 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags151_4, Erdos23Certificate90H8Core.tagOK151_4, Erdos23Certificate90H8Core.tagLabel151_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host151 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags151_5, Erdos23Certificate90H8Core.tagOK151_5, Erdos23Certificate90H8Core.tagLabel151_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host151 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags151_6, Erdos23Certificate90H8Core.tagOK151_6, Erdos23Certificate90H8Core.tagLabel151_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host151 = -2727931136300212577366016000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host151 tags4 tags5).trans Erdos23Certificate90H8Core.number151_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host151 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host151 Erdos23Certificate90H8Core.tags151_5 Erdos23Certificate90H8Core.tagOK151_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host151 tags5).trans (hs.trans Erdos23Certificate90H8Core.number151_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host151 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host151 tags6).trans Erdos23Certificate90H8Core.number151_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host151 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host151 tags6).trans Erdos23Certificate90H8Core.number151_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host151 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host151 tags6).trans Erdos23Certificate90H8Core.number151_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host151 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host151 tags6).trans Erdos23Certificate90H8Core.number151_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host151 = -414801124215251416473600000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host151 tags6).trans Erdos23Certificate90H8Core.number151_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host151 = 2854395728895528543559680000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host151 tags6).trans Erdos23Certificate90H8Core.number151_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host151 = -4359776294196381690186979995648000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host151 tags6).trans Erdos23Certificate90H8Core.number151_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host151 = 2182885800261141197195930637135544320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host151 Erdos23Certificate90H8Core.tags151_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host151 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number151_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host151 = -1520569693152646286590045710805155840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host151 Erdos23Certificate90H8Core.tags151_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host151 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number151_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host151 = -17968767702592940904757760026214400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host151 symm Erdos23Certificate90H8Core.tags151_2 Erdos23Certificate90H8Core.tagOK151_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host151 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number151_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host151 = -417437530607376582743476421487083520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host151 Erdos23Certificate90H8Core.tags151_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host151 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number151_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host151 = 345905836075588634414928729376849920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host151 Erdos23Certificate90H8Core.tags151_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host151 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number151_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host151 = 101634249610780923776096349283737600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host151 symm Erdos23Certificate90H8Core.tags151_3 Erdos23Certificate90H8Core.tagOK151_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host151 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number151_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host151 = 919939820220595002705587577959178240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host151 Erdos23Certificate90H8Core.tags151_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host151 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number151_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host151 = -32657857974152868886543713193943040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host151 Erdos23Certificate90H8Core.tags151_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host151 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number151_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host151 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host151 Erdos23Certificate90H8Core.tags151_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host151 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number151_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host151 = 195188663063916711720093835393228800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host151 symm Erdos23Certificate90H8Core.tags151_3 Erdos23Certificate90H8Core.tagOK151_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host151 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number151_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host151 = 342614050798047705729827747404185600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host151 symm Erdos23Certificate90H8Core.tags151_3 Erdos23Certificate90H8Core.tagOK151_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host151 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number151_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host151 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host151 = -1807101506100104554165694459458560000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost151
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host151 = -263243420934889718176168413880320 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host151).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked152 : score (matrix 8 0x9024873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host152 = matrix 8 0x9024873 :=
    Erdos23Certificate90H8.padded_eq 0x9024873 Erdos23Certificate90H8Core.padding152 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host152 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host152 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags152_2, Erdos23Certificate90H8Core.tagOK152_2, Erdos23Certificate90H8Core.tagLabel152_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host152 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags152_3, Erdos23Certificate90H8Core.tagOK152_3, Erdos23Certificate90H8Core.tagLabel152_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host152 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags152_4, Erdos23Certificate90H8Core.tagOK152_4, Erdos23Certificate90H8Core.tagLabel152_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host152 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags152_5, Erdos23Certificate90H8Core.tagOK152_5, Erdos23Certificate90H8Core.tagLabel152_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host152 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags152_6, Erdos23Certificate90H8Core.tagOK152_6, Erdos23Certificate90H8Core.tagLabel152_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host152 = -2225950785512583623036928000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host152 tags4 tags5).trans Erdos23Certificate90H8Core.number152_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host152 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host152 Erdos23Certificate90H8Core.tags152_5 Erdos23Certificate90H8Core.tagOK152_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host152 tags5).trans (hs.trans Erdos23Certificate90H8Core.number152_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host152 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host152 tags6).trans Erdos23Certificate90H8Core.number152_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host152 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host152 tags6).trans Erdos23Certificate90H8Core.number152_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host152 = 147637005402541735092703597885440000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host152 tags6).trans Erdos23Certificate90H8Core.number152_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host152 = -338499806781189537792000000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host152 tags6).trans Erdos23Certificate90H8Core.number152_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host152 = -286145849734566815261135909099520000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host152 tags6).trans Erdos23Certificate90H8Core.number152_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host152 = 1084978689264315290845831484325888000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host152 tags6).trans Erdos23Certificate90H8Core.number152_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host152 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host152 tags6).trans Erdos23Certificate90H8Core.number152_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host152 = 1263535806024681511817494609363353600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host152 Erdos23Certificate90H8Core.tags152_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host152 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number152_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host152 = -908460271324334833882708691734364160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host152 Erdos23Certificate90H8Core.tags152_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host152 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number152_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host152 = -12336044496602225354352893067264000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host152 symm Erdos23Certificate90H8Core.tags152_2 Erdos23Certificate90H8Core.tagOK152_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host152 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number152_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host152 = 357276610823317159430551456580567040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host152 Erdos23Certificate90H8Core.tags152_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host152 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number152_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host152 = -24826744654863715264510417951580160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host152 Erdos23Certificate90H8Core.tags152_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host152 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number152_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host152 = 80355261249895214450973428938137600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host152 symm Erdos23Certificate90H8Core.tags152_3 Erdos23Certificate90H8Core.tagOK152_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host152 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number152_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host152 = -271543365316138963641009879921131520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host152 Erdos23Certificate90H8Core.tags152_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host152 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number152_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host152 = -383125201696315275285690267908014080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host152 Erdos23Certificate90H8Core.tags152_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host152 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number152_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host152 = -71142036618072997709592836827207680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host152 Erdos23Certificate90H8Core.tags152_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host152 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number152_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host152 = -15824781216971782054925100818227200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host152 symm Erdos23Certificate90H8Core.tags152_3 Erdos23Certificate90H8Core.tagOK152_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host152 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number152_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host152 = 457856547651716306750732005539840000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host152 symm Erdos23Certificate90H8Core.tags152_3 Erdos23Certificate90H8Core.tagOK152_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host152 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number152_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host152 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host152 = 1145952032945718907231972942966041600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost152
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host152 = -262933989453643662594471728040960 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host152).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked153 : score (matrix 8 0x11b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host153 = matrix 8 0x11b13 :=
    Erdos23Certificate90H8.padded_eq 0x11b13 Erdos23Certificate90H8Core.padding153 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host153 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host153 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags153_2, Erdos23Certificate90H8Core.tagOK153_2, Erdos23Certificate90H8Core.tagLabel153_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host153 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags153_3, Erdos23Certificate90H8Core.tagOK153_3, Erdos23Certificate90H8Core.tagLabel153_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host153 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags153_4, Erdos23Certificate90H8Core.tagOK153_4, Erdos23Certificate90H8Core.tagLabel153_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host153 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags153_5, Erdos23Certificate90H8Core.tagOK153_5, Erdos23Certificate90H8Core.tagLabel153_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host153 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags153_6, Erdos23Certificate90H8Core.tagOK153_6, Erdos23Certificate90H8Core.tagLabel153_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host153 = 663693265804205149083648000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host153 tags4 tags5).trans Erdos23Certificate90H8Core.number153_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host153 = -51799081955070320640000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host153 Erdos23Certificate90H8Core.tags153_5 Erdos23Certificate90H8Core.tagOK153_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host153 tags5).trans (hs.trans Erdos23Certificate90H8Core.number153_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host153 = -1384701936492127592908800000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host153 tags6).trans Erdos23Certificate90H8Core.number153_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host153 = 592643611667479690644480000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host153 tags6).trans Erdos23Certificate90H8Core.number153_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host153 = -323768025691345753943040000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host153 tags6).trans Erdos23Certificate90H8Core.number153_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host153 = -108913726328081154923520000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host153 tags6).trans Erdos23Certificate90H8Core.number153_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host153 = -382165393713389108444160000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host153 tags6).trans Erdos23Certificate90H8Core.number153_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host153 = 975518072228693790720000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host153 tags6).trans Erdos23Certificate90H8Core.number153_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host153 = -244970230766297654661120000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host153 tags6).trans Erdos23Certificate90H8Core.number153_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host153 = 11755876145332216645311475284172800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host153 Erdos23Certificate90H8Core.tags153_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host153 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number153_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host153 = -165324180870183985645949658107504640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host153 Erdos23Certificate90H8Core.tags153_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host153 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number153_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host153 = -35872576538126667054949995916492800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host153 symm Erdos23Certificate90H8Core.tags153_2 Erdos23Certificate90H8Core.tagOK153_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host153 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number153_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host153 = 120717629689426052584095585669795840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host153 Erdos23Certificate90H8Core.tags153_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host153 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number153_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host153 = 69438811102875614260695116341678080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host153 Erdos23Certificate90H8Core.tags153_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host153 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number153_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host153 = -13431218848834800630176114075136000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host153 symm Erdos23Certificate90H8Core.tags153_3 Erdos23Certificate90H8Core.tagOK153_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host153 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number153_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host153 = -210359195782671143435754839977082880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host153 Erdos23Certificate90H8Core.tags153_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host153 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number153_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host153 = 161099154418759125864326986452664320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host153 Erdos23Certificate90H8Core.tags153_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host153 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number153_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host153 = -83850428091044184587759940342144000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host153 Erdos23Certificate90H8Core.tags153_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host153 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number153_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host153 = 850746612496431221075470491187200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host153 symm Erdos23Certificate90H8Core.tags153_3 Erdos23Certificate90H8Core.tagOK153_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host153 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number153_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host153 = 211798941830725565945253724323840000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host153 symm Erdos23Certificate90H8Core.tags153_3 Erdos23Certificate90H8Core.tagOK153_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host153 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number153_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host153 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host153 = 1171919359172231659390816597719398400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost153
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host153 = -263080561412167444807592135623680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host153).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked154 : score (matrix 8 0x411b13) < 0 := by
  have padded : Erdos23Certificate90H8Core.host154 = matrix 8 0x411b13 :=
    Erdos23Certificate90H8.padded_eq 0x411b13 Erdos23Certificate90H8Core.padding154 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host154 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host154 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags154_2, Erdos23Certificate90H8Core.tagOK154_2, Erdos23Certificate90H8Core.tagLabel154_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host154 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags154_3, Erdos23Certificate90H8Core.tagOK154_3, Erdos23Certificate90H8Core.tagLabel154_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host154 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags154_4, Erdos23Certificate90H8Core.tagOK154_4, Erdos23Certificate90H8Core.tagLabel154_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host154 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags154_5, Erdos23Certificate90H8Core.tagOK154_5, Erdos23Certificate90H8Core.tagLabel154_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host154 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags154_6, Erdos23Certificate90H8Core.tagOK154_6, Erdos23Certificate90H8Core.tagLabel154_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host154 = 1526124369587768524772352000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host154 tags4 tags5).trans Erdos23Certificate90H8Core.number154_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host154 = -69065442606760427520000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host154 Erdos23Certificate90H8Core.tags154_5 Erdos23Certificate90H8Core.tagOK154_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host154 tags5).trans (hs.trans Erdos23Certificate90H8Core.number154_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host154 = -1292768301123834881955840000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host154 tags6).trans Erdos23Certificate90H8Core.number154_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host154 = -1204113918320969593512960000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host154 tags6).trans Erdos23Certificate90H8Core.number154_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host154 = -589890289392174589378560000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host154 tags6).trans Erdos23Certificate90H8Core.number154_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host154 = -320596585200930299627520000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host154 tags6).trans Erdos23Certificate90H8Core.number154_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host154 = -691207262341330413127680000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host154 tags6).trans Erdos23Certificate90H8Core.number154_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host154 = -38697088506045770465280000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host154 tags6).trans Erdos23Certificate90H8Core.number154_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host154 = 29299543179672517678080000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host154 tags6).trans Erdos23Certificate90H8Core.number154_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host154 = -128916370449918460881655067034501120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host154 Erdos23Certificate90H8Core.tags154_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host154 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number154_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host154 = 743500270786717084551674097793536000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host154 Erdos23Certificate90H8Core.tags154_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host154 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number154_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host154 = -105501126087938124105873951183667200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host154 symm Erdos23Certificate90H8Core.tags154_2 Erdos23Certificate90H8Core.tagOK154_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host154 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number154_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host154 = -195008463837966122363962638795939840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host154 Erdos23Certificate90H8Core.tags154_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host154 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number154_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host154 = 435871523132364196623145090143129600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host154 Erdos23Certificate90H8Core.tags154_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host154 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number154_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host154 = 25599382171968243326798654372505600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host154 symm Erdos23Certificate90H8Core.tags154_3 Erdos23Certificate90H8Core.tagOK154_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host154 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number154_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host154 = 463211431516477504226299140977172480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host154 Erdos23Certificate90H8Core.tags154_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host154 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number154_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host154 = -316662979115250715313910210414612480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host154 Erdos23Certificate90H8Core.tags154_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host154 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number154_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host154 = -194110322030906394882206935699614720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host154 Erdos23Certificate90H8Core.tags154_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host154 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number154_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host154 = 186835707061474527252830591770982400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host154 symm Erdos23Certificate90H8Core.tags154_3 Erdos23Certificate90H8Core.tagOK154_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host154 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number154_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host154 = 404678673139820263951157507270246400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host154 symm Erdos23Certificate90H8Core.tags154_3 Erdos23Certificate90H8Core.tagOK154_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host154 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number154_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host154 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host154 = 1331154365764256595084882345413011200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost154
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host154 = -262882673506335668229375387751680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host154).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
