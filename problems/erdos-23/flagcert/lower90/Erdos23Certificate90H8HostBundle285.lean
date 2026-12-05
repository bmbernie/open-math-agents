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
import Erdos23Certificate90H8CoreHost285Pairs
import Erdos23Certificate90H8CoreHost285Grams
import Erdos23Certificate90H8WideWindow285
import Erdos23Certificate90H8CoreHost286Pairs
import Erdos23Certificate90H8CoreHost286Grams
import Erdos23Certificate90H8CoreHost287Pairs
import Erdos23Certificate90H8CoreHost287Grams
import Erdos23Certificate90H8CoreHost288Pairs
import Erdos23Certificate90H8CoreHost288Grams
import Erdos23Certificate90H8CoreHost289Pairs
import Erdos23Certificate90H8CoreHost289Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked285 : score (matrix 8 0x4234873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host285 = matrix 8 0x4234873 :=
    Erdos23Certificate90H8.padded_eq 0x4234873 Erdos23Certificate90H8Core.padding285 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host285 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host285 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags285_2, Erdos23Certificate90H8Core.tagOK285_2, Erdos23Certificate90H8Core.tagLabel285_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host285 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags285_3, Erdos23Certificate90H8Core.tagOK285_3, Erdos23Certificate90H8Core.tagLabel285_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host285 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags285_4, Erdos23Certificate90H8Core.tagOK285_4, Erdos23Certificate90H8Core.tagLabel285_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host285 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags285_5, Erdos23Certificate90H8Core.tagOK285_5, Erdos23Certificate90H8Core.tagLabel285_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host285 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags285_6, Erdos23Certificate90H8Core.tagOK285_6, Erdos23Certificate90H8Core.tagLabel285_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host285 = -969993509618439862972416000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host285 tags4 tags5).trans Erdos23Certificate90H8Core.number285_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host285 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host285 Erdos23Certificate90H8Core.tags285_5 Erdos23Certificate90H8Core.tagOK285_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host285 tags5).trans (hs.trans Erdos23Certificate90H8Core.number285_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host285 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host285 tags6).trans Erdos23Certificate90H8Core.number285_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host285 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host285 tags6).trans Erdos23Certificate90H8Core.number285_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host285 = 915643494021797458793738619660288000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host285 tags6).trans Erdos23Certificate90H8Core.number285_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host285 = 1620484440802050090516480000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host285 tags6).trans Erdos23Certificate90H8Core.number285_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host285 = 2806820139125651241922560000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host285 tags6).trans Erdos23Certificate90H8Core.number285_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host285 = -1505253415728180586040277938601984000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host285 tags6).trans Erdos23Certificate90H8Core.number285_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host285 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host285 tags6).trans Erdos23Certificate90H8Core.number285_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host285 = 319153695405799650249426574682419200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host285 Erdos23Certificate90H8Core.tags285_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host285 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number285_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host285 = -1851652365119744802016998310660915200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host285 Erdos23Certificate90H8Core.tags285_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host285 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number285_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host285 = -74324549250510660358079277514752000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host285 symm Erdos23Certificate90H8Core.tags285_2 Erdos23Certificate90H8Core.tagOK285_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host285 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number285_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host285 = -590724427323809671703897761070161920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host285 Erdos23Certificate90H8Core.tags285_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host285 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number285_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host285 = 320937830524107170457411883181383680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host285 Erdos23Certificate90H8Core.tags285_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host285 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number285_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host285 = -152694875618344175234309044903526400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host285 symm Erdos23Certificate90H8Core.tags285_3 Erdos23Certificate90H8Core.tagOK285_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host285 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number285_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host285 = -481373926315487986597909608406302720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host285 Erdos23Certificate90H8Core.tags285_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host285 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number285_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host285 = -371034140095688326537218379272437760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host285 Erdos23Certificate90H8Core.tags285_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host285 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number285_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host285 = -17220896846780365193329409819074560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host285 Erdos23Certificate90H8Core.tags285_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host285 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number285_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host285 = 202554441383268868553912093188300800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host285 symm Erdos23Certificate90H8Core.tags285_3 Erdos23Certificate90H8Core.tagOK285_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host285 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number285_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host285 = -695144718483740423795757742659993600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host285 symm Erdos23Certificate90H8Core.tags285_3 Erdos23Certificate90H8Core.tagOK285_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host285 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number285_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host285 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host285 = 523560080665889498825663049749260800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost285
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host285 = -262702472162881131001252447495680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host285).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked286 : score (matrix 8 0x5034873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host286 = matrix 8 0x5034873 :=
    Erdos23Certificate90H8.padded_eq 0x5034873 Erdos23Certificate90H8Core.padding286 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host286 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host286 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags286_2, Erdos23Certificate90H8Core.tagOK286_2, Erdos23Certificate90H8Core.tagLabel286_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host286 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags286_3, Erdos23Certificate90H8Core.tagOK286_3, Erdos23Certificate90H8Core.tagLabel286_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host286 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags286_4, Erdos23Certificate90H8Core.tagOK286_4, Erdos23Certificate90H8Core.tagLabel286_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host286 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags286_5, Erdos23Certificate90H8Core.tagOK286_5, Erdos23Certificate90H8Core.tagLabel286_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host286 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags286_6, Erdos23Certificate90H8Core.tagOK286_6, Erdos23Certificate90H8Core.tagLabel286_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host286 = -1829197165334225267395584000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host286 tags4 tags5).trans Erdos23Certificate90H8Core.number286_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host286 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host286 Erdos23Certificate90H8Core.tags286_5 Erdos23Certificate90H8Core.tagOK286_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host286 tags5).trans (hs.trans Erdos23Certificate90H8Core.number286_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host286 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host286 tags6).trans Erdos23Certificate90H8Core.number286_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host286 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host286 tags6).trans Erdos23Certificate90H8Core.number286_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host286 = 39778661056979975961600000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host286 tags6).trans Erdos23Certificate90H8Core.number286_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host286 = -550344085120750889041920000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host286 tags6).trans Erdos23Certificate90H8Core.number286_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host286 = -763575783594858107596800000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host286 tags6).trans Erdos23Certificate90H8Core.number286_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host286 = 4600923697378617418401320748450816000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host286 tags6).trans Erdos23Certificate90H8Core.number286_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host286 = 1227192968012763969423360000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host286 tags6).trans Erdos23Certificate90H8Core.number286_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host286 = 324584619675585952156496939191080960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host286 Erdos23Certificate90H8Core.tags286_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host286 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number286_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host286 = -1506487055409424959263813833281792000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host286 Erdos23Certificate90H8Core.tags286_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host286 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number286_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host286 = 3789953764391044574909630683545600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host286 symm Erdos23Certificate90H8Core.tags286_2 Erdos23Certificate90H8Core.tagOK286_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host286 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number286_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host286 = -109011370378474591132568784599900160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host286 Erdos23Certificate90H8Core.tags286_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host286 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number286_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host286 = 433123650125567153942151917386629120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host286 Erdos23Certificate90H8Core.tags286_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host286 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number286_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host286 = 16800075312952402878988694106470400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host286 symm Erdos23Certificate90H8Core.tags286_3 Erdos23Certificate90H8Core.tagOK286_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host286 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number286_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host286 = -91173253840839391209178230023639040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host286 Erdos23Certificate90H8Core.tags286_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host286 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number286_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host286 = 103915814492276269720502909223444480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host286 Erdos23Certificate90H8Core.tags286_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host286 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number286_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host286 = -30448007655933322990495104141634560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host286 Erdos23Certificate90H8Core.tags286_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host286 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number286_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host286 = -22961494838359699503377731751577600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host286 symm Erdos23Certificate90H8Core.tags286_3 Erdos23Certificate90H8Core.tagOK286_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host286 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number286_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host286 = -253353685746897254487782302846156800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host286 symm Erdos23Certificate90H8Core.tags286_3 Erdos23Certificate90H8Core.tagOK286_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host286 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number286_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host286 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host286 = -1593819949235581410977416155486220800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost286
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host286 = -262411336210706539605303088934400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host286).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked287 : score (matrix 8 0x9034873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host287 = matrix 8 0x9034873 :=
    Erdos23Certificate90H8.padded_eq 0x9034873 Erdos23Certificate90H8Core.padding287 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host287 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host287 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags287_2, Erdos23Certificate90H8Core.tagOK287_2, Erdos23Certificate90H8Core.tagLabel287_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host287 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags287_3, Erdos23Certificate90H8Core.tagOK287_3, Erdos23Certificate90H8Core.tagLabel287_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host287 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags287_4, Erdos23Certificate90H8Core.tagOK287_4, Erdos23Certificate90H8Core.tagLabel287_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host287 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags287_5, Erdos23Certificate90H8Core.tagOK287_5, Erdos23Certificate90H8Core.tagLabel287_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host287 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags287_6, Erdos23Certificate90H8Core.tagOK287_6, Erdos23Certificate90H8Core.tagLabel287_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host287 = -2859870118916503410600960000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host287 tags4 tags5).trans Erdos23Certificate90H8Core.number287_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host287 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host287 Erdos23Certificate90H8Core.tags287_5 Erdos23Certificate90H8Core.tagOK287_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host287 tags5).trans (hs.trans Erdos23Certificate90H8Core.number287_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host287 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host287 tags6).trans Erdos23Certificate90H8Core.number287_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host287 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host287 tags6).trans Erdos23Certificate90H8Core.number287_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host287 = -127243268375871115099041462581760000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host287 tags6).trans Erdos23Certificate90H8Core.number287_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host287 = -344080289988510605094999959078400000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host287 tags6).trans Erdos23Certificate90H8Core.number287_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host287 = 1851022032497649278410389515039232000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host287 tags6).trans Erdos23Certificate90H8Core.number287_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host287 = -279960203688105796040314224893952000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host287 tags6).trans Erdos23Certificate90H8Core.number287_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host287 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host287 tags6).trans Erdos23Certificate90H8Core.number287_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host287 = -34239026927608464743394418621347840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host287 Erdos23Certificate90H8Core.tags287_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host287 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number287_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host287 = -474615331406476444753857815341731840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host287 Erdos23Certificate90H8Core.tags287_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host287 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number287_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host287 = -711760408763270765979899569766400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host287 symm Erdos23Certificate90H8Core.tags287_2 Erdos23Certificate90H8Core.tagOK287_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host287 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number287_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host287 = 1019645358997041224372616708282900480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host287 Erdos23Certificate90H8Core.tags287_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host287 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number287_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host287 = 268306817136862468826282786766213120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host287 Erdos23Certificate90H8Core.tags287_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host287 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number287_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host287 = 109035400142865512649353452646860800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host287 symm Erdos23Certificate90H8Core.tags287_3 Erdos23Certificate90H8Core.tagOK287_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host287 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number287_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host287 = -181756899777683620217766703124828160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host287 Erdos23Certificate90H8Core.tags287_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host287 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number287_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host287 = 1531624709059287771968250268205998080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host287 Erdos23Certificate90H8Core.tags287_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host287 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number287_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host287 = -3840650227580105926603543092418560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host287 Erdos23Certificate90H8Core.tags287_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host287 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number287_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host287 = 1782163636979897484449687525990400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host287 symm Erdos23Certificate90H8Core.tags287_3 Erdos23Certificate90H8Core.tagOK287_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host287 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number287_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host287 = 186185503643995651919249082816921600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host287 symm Erdos23Certificate90H8Core.tags287_3 Erdos23Certificate90H8Core.tagOK287_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host287 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number287_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host287 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host287 = -661547331153016213494454848387820800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost287
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host287 = -262895755437241106781373407909120 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host287).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked288 : score (matrix 8 0xa4873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host288 = matrix 8 0xa4873 :=
    Erdos23Certificate90H8.padded_eq 0xa4873 Erdos23Certificate90H8Core.padding288 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host288 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host288 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags288_2, Erdos23Certificate90H8Core.tagOK288_2, Erdos23Certificate90H8Core.tagLabel288_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host288 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags288_3, Erdos23Certificate90H8Core.tagOK288_3, Erdos23Certificate90H8Core.tagLabel288_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host288 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags288_4, Erdos23Certificate90H8Core.tagOK288_4, Erdos23Certificate90H8Core.tagLabel288_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host288 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags288_5, Erdos23Certificate90H8Core.tagOK288_5, Erdos23Certificate90H8Core.tagLabel288_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host288 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags288_6, Erdos23Certificate90H8Core.tagOK288_6, Erdos23Certificate90H8Core.tagLabel288_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host288 = 1349126581511716608319488000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host288 tags4 tags5).trans Erdos23Certificate90H8Core.number288_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host288 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host288 Erdos23Certificate90H8Core.tags288_5 Erdos23Certificate90H8Core.tagOK288_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host288 tags5).trans (hs.trans Erdos23Certificate90H8Core.number288_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host288 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host288 tags6).trans Erdos23Certificate90H8Core.number288_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host288 = 424974052193235910041600000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host288 tags6).trans Erdos23Certificate90H8Core.number288_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host288 = -520671229518638542417920000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host288 tags6).trans Erdos23Certificate90H8Core.number288_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host288 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host288 tags6).trans Erdos23Certificate90H8Core.number288_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host288 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host288 tags6).trans Erdos23Certificate90H8Core.number288_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host288 = -979548152867194682972005319872512000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host288 tags6).trans Erdos23Certificate90H8Core.number288_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host288 = -178804141503364761753600000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host288 tags6).trans Erdos23Certificate90H8Core.number288_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host288 = -299750582001487039475506677695324160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host288 Erdos23Certificate90H8Core.tags288_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host288 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number288_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host288 = -228974282314950626580438034098647040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host288 Erdos23Certificate90H8Core.tags288_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host288 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number288_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host288 = 12567707432432395086122562782822400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host288 symm Erdos23Certificate90H8Core.tags288_2 Erdos23Certificate90H8Core.tagOK288_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host288 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number288_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host288 = -1321495185280970220375311129600040960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host288 Erdos23Certificate90H8Core.tags288_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host288 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number288_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host288 = 293239235137876682178674219113820160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host288 Erdos23Certificate90H8Core.tags288_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host288 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number288_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host288 = 163453756969494837965020271557017600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host288 symm Erdos23Certificate90H8Core.tags288_3 Erdos23Certificate90H8Core.tagOK288_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host288 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number288_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host288 = 1293765428707226879539137529003868160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host288 Erdos23Certificate90H8Core.tags288_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host288 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number288_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host288 = 2596194183201869862498220053435555840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host288 Erdos23Certificate90H8Core.tags288_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host288 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number288_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host288 = 129377608593740413580201171780505600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host288 Erdos23Certificate90H8Core.tags288_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host288 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number288_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host288 = -205410025046956174147859800125081600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host288 symm Erdos23Certificate90H8Core.tags288_3 Erdos23Certificate90H8Core.tagOK288_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host288 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number288_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host288 = 468176354285648871677903512407244800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host288 symm Erdos23Certificate90H8Core.tags288_3 Erdos23Certificate90H8Core.tagOK288_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host288 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number288_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host288 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host288 = -3035333543760813226287350762411212800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost288
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host288 = -262922794830072643624403721984000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host288).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked289 : score (matrix 8 0x2a4873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host289 = matrix 8 0x2a4873 :=
    Erdos23Certificate90H8.padded_eq 0x2a4873 Erdos23Certificate90H8Core.padding289 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host289 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host289 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags289_2, Erdos23Certificate90H8Core.tagOK289_2, Erdos23Certificate90H8Core.tagLabel289_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host289 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags289_3, Erdos23Certificate90H8Core.tagOK289_3, Erdos23Certificate90H8Core.tagLabel289_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host289 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags289_4, Erdos23Certificate90H8Core.tagOK289_4, Erdos23Certificate90H8Core.tagLabel289_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host289 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags289_5, Erdos23Certificate90H8Core.tagOK289_5, Erdos23Certificate90H8Core.tagLabel289_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host289 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags289_6, Erdos23Certificate90H8Core.tagOK289_6, Erdos23Certificate90H8Core.tagLabel289_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host289 = 263221092687183185415168000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host289 tags4 tags5).trans Erdos23Certificate90H8Core.number289_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host289 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host289 Erdos23Certificate90H8Core.tags289_5 Erdos23Certificate90H8Core.tagOK289_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host289 tags5).trans (hs.trans Erdos23Certificate90H8Core.number289_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host289 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host289 tags6).trans Erdos23Certificate90H8Core.number289_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host289 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host289 tags6).trans Erdos23Certificate90H8Core.number289_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host289 = -1357302680800535149148160000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host289 tags6).trans Erdos23Certificate90H8Core.number289_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host289 = -283023950745231481927680000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host289 tags6).trans Erdos23Certificate90H8Core.number289_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host289 = -268612715683985921740800000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host289 tags6).trans Erdos23Certificate90H8Core.number289_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host289 = -786285073043652201047844223693824000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host289 tags6).trans Erdos23Certificate90H8Core.number289_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host289 = -229418435442225457612800000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host289 tags6).trans Erdos23Certificate90H8Core.number289_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host289 = 2207770269325378443487369296318965760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host289 Erdos23Certificate90H8Core.tags289_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host289 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number289_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host289 = -258704385311518803112612203259914240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host289 Erdos23Certificate90H8Core.tags289_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host289 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number289_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host289 = -8918006831988103080054484977254400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host289 symm Erdos23Certificate90H8Core.tags289_2 Erdos23Certificate90H8Core.tagOK289_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host289 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number289_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host289 = -336956381121814233617246820549304320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host289 Erdos23Certificate90H8Core.tags289_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host289 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number289_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host289 = 732049886018154723080188233791139840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host289 Erdos23Certificate90H8Core.tags289_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host289 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number289_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host289 = 44815442131321442159231653259212800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host289 symm Erdos23Certificate90H8Core.tags289_3 Erdos23Certificate90H8Core.tagOK289_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host289 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number289_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host289 = -112114722896848130696047676301004800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host289 Erdos23Certificate90H8Core.tags289_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host289 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number289_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host289 = 2082525481212132270688834032720322560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host289 Erdos23Certificate90H8Core.tags289_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host289 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number289_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host289 = -13611181447218691870640211008977920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host289 Erdos23Certificate90H8Core.tags289_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host289 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number289_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host289 = -102194544464514981215244228188160000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host289 symm Erdos23Certificate90H8Core.tags289_3 Erdos23Certificate90H8Core.tagOK289_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host289 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number289_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host289 = 87108198191264733326373365150515200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host289 symm Erdos23Certificate90H8Core.tags289_3 Erdos23Certificate90H8Core.tagOK289_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host289 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number289_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host289 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host289 = -1660610849056022309303806373819116800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost289
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host289 = -262557280120666215771640557400320 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host289).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
