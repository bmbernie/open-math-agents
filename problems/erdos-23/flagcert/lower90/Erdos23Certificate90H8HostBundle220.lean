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
import Erdos23Certificate90H8CoreHost220Pairs
import Erdos23Certificate90H8CoreHost220Grams
import Erdos23Certificate90H8WideWindow210
import Erdos23Certificate90H8CoreHost221Pairs
import Erdos23Certificate90H8CoreHost221Grams
import Erdos23Certificate90H8CoreHost222Pairs
import Erdos23Certificate90H8CoreHost222Grams
import Erdos23Certificate90H8CoreHost223Pairs
import Erdos23Certificate90H8CoreHost223Grams
import Erdos23Certificate90H8CoreHost224Pairs
import Erdos23Certificate90H8CoreHost224Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked220 : score (matrix 8 0x1010473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host220 = matrix 8 0x1010473 :=
    Erdos23Certificate90H8.padded_eq 0x1010473 Erdos23Certificate90H8Core.padding220 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host220 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host220 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags220_2, Erdos23Certificate90H8Core.tagOK220_2, Erdos23Certificate90H8Core.tagLabel220_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host220 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags220_3, Erdos23Certificate90H8Core.tagOK220_3, Erdos23Certificate90H8Core.tagLabel220_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host220 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags220_4, Erdos23Certificate90H8Core.tagOK220_4, Erdos23Certificate90H8Core.tagLabel220_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host220 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags220_5, Erdos23Certificate90H8Core.tagOK220_5, Erdos23Certificate90H8Core.tagLabel220_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host220 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags220_6, Erdos23Certificate90H8Core.tagOK220_6, Erdos23Certificate90H8Core.tagLabel220_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host220 = 684293033022500288572416000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host220 tags4 tags5).trans Erdos23Certificate90H8Core.number220_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host220 = -51799081955070320640000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host220 Erdos23Certificate90H8Core.tags220_5 Erdos23Certificate90H8Core.tagOK220_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host220 tags5).trans (hs.trans Erdos23Certificate90H8Core.number220_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host220 = -1384701936492127592908800000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host220 tags6).trans Erdos23Certificate90H8Core.number220_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host220 = -625020928790189637404160000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host220 tags6).trans Erdos23Certificate90H8Core.number220_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host220 = 403708182615001380695040000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host220 tags6).trans Erdos23Certificate90H8Core.number220_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host220 = -521769899541951691868160000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host220 tags6).trans Erdos23Certificate90H8Core.number220_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host220 = -264553397926106226094080000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host220 tags6).trans Erdos23Certificate90H8Core.number220_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host220 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host220 tags6).trans Erdos23Certificate90H8Core.number220_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host220 = 2102618308015984755870720000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host220 tags6).trans Erdos23Certificate90H8Core.number220_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host220 = -49742970137659801069017875130286080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host220 Erdos23Certificate90H8Core.tags220_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host220 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number220_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host220 = 65466015685057034687268719482613760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host220 Erdos23Certificate90H8Core.tags220_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host220 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number220_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host220 = 77301582169670326925201897349120000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host220 symm Erdos23Certificate90H8Core.tags220_2 Erdos23Certificate90H8Core.tagOK220_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host220 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number220_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host220 = 317985591549785044396691206846955520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host220 Erdos23Certificate90H8Core.tags220_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host220 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number220_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host220 = -189008661692403001812833528643594240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host220 Erdos23Certificate90H8Core.tags220_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host220 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number220_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host220 = 142559813830206655526772074355763200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host220 symm Erdos23Certificate90H8Core.tags220_3 Erdos23Certificate90H8Core.tagOK220_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host220 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number220_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host220 = -260449275512316674436896819721277440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host220 Erdos23Certificate90H8Core.tags220_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host220 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number220_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host220 = 8541338372050286258691928438394880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host220 Erdos23Certificate90H8Core.tags220_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host220 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number220_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host220 = -28216535342878927740088619785574400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host220 Erdos23Certificate90H8Core.tags220_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host220 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number220_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host220 = -3593123315645709233094836745369600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host220 symm Erdos23Certificate90H8Core.tags220_3 Erdos23Certificate90H8Core.tagOK220_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host220 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number220_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host220 = -35413618896500887774527937118208000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host220 symm Erdos23Certificate90H8Core.tags220_3 Erdos23Certificate90H8Core.tagOK220_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host220 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number220_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host220 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host220 = -388467491317989887549915946391507200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost220
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host220 = -263055660584585598773737062969600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host220).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked221 : score (matrix 8 0x2010473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host221 = matrix 8 0x2010473 :=
    Erdos23Certificate90H8.padded_eq 0x2010473 Erdos23Certificate90H8Core.padding221 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host221 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host221 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags221_2, Erdos23Certificate90H8Core.tagOK221_2, Erdos23Certificate90H8Core.tagLabel221_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host221 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags221_3, Erdos23Certificate90H8Core.tagOK221_3, Erdos23Certificate90H8Core.tagLabel221_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host221 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags221_4, Erdos23Certificate90H8Core.tagOK221_4, Erdos23Certificate90H8Core.tagLabel221_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host221 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags221_5, Erdos23Certificate90H8Core.tagOK221_5, Erdos23Certificate90H8Core.tagLabel221_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host221 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags221_6, Erdos23Certificate90H8Core.tagOK221_6, Erdos23Certificate90H8Core.tagLabel221_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host221 = 960786527832868585863168000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host221 tags4 tags5).trans Erdos23Certificate90H8Core.number221_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host221 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host221 Erdos23Certificate90H8Core.tags221_5 Erdos23Certificate90H8Core.tagOK221_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host221 tags5).trans (hs.trans Erdos23Certificate90H8Core.number221_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host221 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host221 tags6).trans Erdos23Certificate90H8Core.number221_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host221 = 2633060413361838142932480000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host221 tags6).trans Erdos23Certificate90H8Core.number221_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host221 = -147427042245380414415360000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host221 tags6).trans Erdos23Certificate90H8Core.number221_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host221 = -778193663710062399528960000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host221 tags6).trans Erdos23Certificate90H8Core.number221_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host221 = 128682321541711955297280000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host221 tags6).trans Erdos23Certificate90H8Core.number221_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host221 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host221 tags6).trans Erdos23Certificate90H8Core.number221_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host221 = -62469226734038114792777076777984000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host221 tags6).trans Erdos23Certificate90H8Core.number221_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host221 = 63790335944732038266953163044858880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host221 Erdos23Certificate90H8Core.tags221_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host221 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number221_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host221 = -251372796249245572949798892386488320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host221 Erdos23Certificate90H8Core.tags221_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host221 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number221_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host221 = 8797575202473974496609568599244800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host221 symm Erdos23Certificate90H8Core.tags221_2 Erdos23Certificate90H8Core.tagOK221_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host221 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number221_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host221 = -553952502046615680337424403578941440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host221 Erdos23Certificate90H8Core.tags221_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host221 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number221_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host221 = 32548648924075523151569860728053760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host221 Erdos23Certificate90H8Core.tags221_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host221 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number221_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host221 = -65806845865809238220964006702182400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host221 symm Erdos23Certificate90H8Core.tags221_3 Erdos23Certificate90H8Core.tagOK221_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host221 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number221_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host221 = -668781271118719656366066461374156800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host221 Erdos23Certificate90H8Core.tags221_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host221 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number221_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host221 = -199703618092067108943725224866938880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host221 Erdos23Certificate90H8Core.tags221_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host221 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number221_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host221 = 121066017724529739996212413099860480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host221 Erdos23Certificate90H8Core.tags221_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host221 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number221_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host221 = -127656481541329106913012216897484800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host221 symm Erdos23Certificate90H8Core.tags221_3 Erdos23Certificate90H8Core.tagOK221_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host221 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number221_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host221 = -310124538548943608638692691918848000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host221 symm Erdos23Certificate90H8Core.tags221_3 Erdos23Certificate90H8Core.tagOK221_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host221 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number221_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host221 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host221 = -783506924717917522135632331719283200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost221
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host221 = -263070337898463238140300750289920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host221).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked222 : score (matrix 8 0x8010473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host222 = matrix 8 0x8010473 :=
    Erdos23Certificate90H8.padded_eq 0x8010473 Erdos23Certificate90H8Core.padding222 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host222 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host222 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags222_2, Erdos23Certificate90H8Core.tagOK222_2, Erdos23Certificate90H8Core.tagLabel222_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host222 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags222_3, Erdos23Certificate90H8Core.tagOK222_3, Erdos23Certificate90H8Core.tagLabel222_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host222 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags222_4, Erdos23Certificate90H8Core.tagOK222_4, Erdos23Certificate90H8Core.tagLabel222_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host222 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags222_5, Erdos23Certificate90H8Core.tagOK222_5, Erdos23Certificate90H8Core.tagLabel222_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host222 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags222_6, Erdos23Certificate90H8Core.tagOK222_6, Erdos23Certificate90H8Core.tagLabel222_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host222 = 499573870210204214261760000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host222 tags4 tags5).trans Erdos23Certificate90H8Core.number222_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host222 = 47482491792147793920000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host222 Erdos23Certificate90H8Core.tags222_5 Erdos23Certificate90H8Core.tagOK222_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host222 tags5).trans (hs.trans Erdos23Certificate90H8Core.number222_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host222 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host222 tags6).trans Erdos23Certificate90H8Core.number222_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host222 = 2846200540945657887919942999294464000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host222 tags6).trans Erdos23Certificate90H8Core.number222_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host222 = -1451025860532965989493760000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host222 tags6).trans Erdos23Certificate90H8Core.number222_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host222 = -104548975615908152017920000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host222 tags6).trans Erdos23Certificate90H8Core.number222_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host222 = -347461411405727469312000000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host222 tags6).trans Erdos23Certificate90H8Core.number222_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host222 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host222 tags6).trans Erdos23Certificate90H8Core.number222_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host222 = -480051309174612850669714153555968000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host222 tags6).trans Erdos23Certificate90H8Core.number222_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host222 = 189828806292509298707448425524930560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host222 Erdos23Certificate90H8Core.tags222_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host222 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number222_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host222 = -192939323249280168260588291480985600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host222 Erdos23Certificate90H8Core.tags222_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host222 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number222_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host222 = -13178151947280040675370773733376000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host222 symm Erdos23Certificate90H8Core.tags222_2 Erdos23Certificate90H8Core.tagOK222_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host222 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number222_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host222 = -204970469079036562452394301064499200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host222 Erdos23Certificate90H8Core.tags222_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host222 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number222_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host222 = 61727569039784107693946275551098880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host222 Erdos23Certificate90H8Core.tags222_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host222 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number222_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host222 = -130667710737731236698775482253209600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host222 symm Erdos23Certificate90H8Core.tags222_3 Erdos23Certificate90H8Core.tagOK222_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host222 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number222_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host222 = -390196628028886042301475444971581440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host222 Erdos23Certificate90H8Core.tags222_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host222 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number222_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host222 = 251507848378993830426990163307950080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host222 Erdos23Certificate90H8Core.tags222_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host222 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number222_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host222 = -25132614443607101322947518131271680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host222 Erdos23Certificate90H8Core.tags222_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host222 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number222_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host222 = -91268941780649956102397064260352000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host222 symm Erdos23Certificate90H8Core.tags222_3 Erdos23Certificate90H8Core.tagOK222_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host222 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number222_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host222 = -133165679430239533062487819144396800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host222 symm Erdos23Certificate90H8Core.tags222_3 Erdos23Certificate90H8Core.tagOK222_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host222 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number222_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host222 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host222 = -331976924589382703802888227865446400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost222
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host222 = -262873356010673242631212782643200 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host222).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked223 : score (matrix 8 0x40473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host223 = matrix 8 0x40473 :=
    Erdos23Certificate90H8.padded_eq 0x40473 Erdos23Certificate90H8Core.padding223 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host223 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host223 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags223_2, Erdos23Certificate90H8Core.tagOK223_2, Erdos23Certificate90H8Core.tagLabel223_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host223 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags223_3, Erdos23Certificate90H8Core.tagOK223_3, Erdos23Certificate90H8Core.tagLabel223_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host223 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags223_4, Erdos23Certificate90H8Core.tagOK223_4, Erdos23Certificate90H8Core.tagLabel223_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host223 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags223_5, Erdos23Certificate90H8Core.tagOK223_5, Erdos23Certificate90H8Core.tagLabel223_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host223 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags223_6, Erdos23Certificate90H8Core.tagOK223_6, Erdos23Certificate90H8Core.tagLabel223_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host223 = 852396484845224321114112000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host223 tags4 tags5).trans Erdos23Certificate90H8Core.number223_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host223 = -176980196679823595520000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host223 Erdos23Certificate90H8Core.tags223_5 Erdos23Certificate90H8Core.tagOK223_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host223 tags5).trans (hs.trans Erdos23Certificate90H8Core.number223_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host223 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host223 tags6).trans Erdos23Certificate90H8Core.number223_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host223 = -687753591703538812784640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host223 tags6).trans Erdos23Certificate90H8Core.number223_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host223 = 688881667069064871198720000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host223 tags6).trans Erdos23Certificate90H8Core.number223_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host223 = -414265606737368229043200000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host223 tags6).trans Erdos23Certificate90H8Core.number223_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host223 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host223 tags6).trans Erdos23Certificate90H8Core.number223_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host223 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host223 tags6).trans Erdos23Certificate90H8Core.number223_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host223 = -6134455791259626378240000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host223 tags6).trans Erdos23Certificate90H8Core.number223_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host223 = 330176698241871720383391501793566720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host223 Erdos23Certificate90H8Core.tags223_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host223 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number223_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host223 = 185765411602606326396953886956113920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host223 Erdos23Certificate90H8Core.tags223_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host223 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number223_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host223 = 26168972567302973711030427928166400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host223 symm Erdos23Certificate90H8Core.tags223_2 Erdos23Certificate90H8Core.tagOK223_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host223 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number223_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host223 = 436782826143897789755878528071720960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host223 Erdos23Certificate90H8Core.tags223_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host223 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number223_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host223 = -196577057840943503695342201957969920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host223 Erdos23Certificate90H8Core.tags223_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host223 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number223_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host223 = 69258195725159227027674015971942400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host223 symm Erdos23Certificate90H8Core.tags223_3 Erdos23Certificate90H8Core.tagOK223_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host223 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number223_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host223 = -103384528548324292333696129798164480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host223 Erdos23Certificate90H8Core.tags223_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host223 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number223_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host223 = 112345147584374613627906482334842880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host223 Erdos23Certificate90H8Core.tags223_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host223 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number223_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host223 = 47053995263930638955708978534092800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host223 Erdos23Certificate90H8Core.tags223_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host223 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number223_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host223 = 96909919865825670914997789243187200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host223 symm Erdos23Certificate90H8Core.tags223_3 Erdos23Certificate90H8Core.tagOK223_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host223 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number223_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host223 = 380125677064217610505694451557990400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host223 symm Erdos23Certificate90H8Core.tags223_3 Erdos23Certificate90H8Core.tagOK223_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host223 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number223_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host223 = -2969714694951300725130240000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host223 = 1328681837507630210950698507396211200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost223
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host223 = -263298771452810342591761968299520 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host223).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked224 : score (matrix 8 0x1040473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host224 = matrix 8 0x1040473 :=
    Erdos23Certificate90H8.padded_eq 0x1040473 Erdos23Certificate90H8Core.padding224 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host224 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host224 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags224_2, Erdos23Certificate90H8Core.tagOK224_2, Erdos23Certificate90H8Core.tagLabel224_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host224 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags224_3, Erdos23Certificate90H8Core.tagOK224_3, Erdos23Certificate90H8Core.tagLabel224_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host224 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags224_4, Erdos23Certificate90H8Core.tagOK224_4, Erdos23Certificate90H8Core.tagLabel224_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host224 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags224_5, Erdos23Certificate90H8Core.tagOK224_5, Erdos23Certificate90H8Core.tagLabel224_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host224 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags224_6, Erdos23Certificate90H8Core.tagOK224_6, Erdos23Certificate90H8Core.tagLabel224_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host224 = 1063168565263434029740032000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host224 tags4 tags5).trans Erdos23Certificate90H8Core.number224_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host224 = -302161311404576870400000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host224 Erdos23Certificate90H8Core.tags224_5 Erdos23Certificate90H8Core.tagOK224_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host224 tags5).trans (hs.trans Erdos23Certificate90H8Core.number224_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host224 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host224 tags6).trans Erdos23Certificate90H8Core.number224_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host224 = -651032877278551122432000000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host224 tags6).trans Erdos23Certificate90H8Core.number224_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host224 = 806240096175102013909421953956864000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host224 tags6).trans Erdos23Certificate90H8Core.number224_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host224 = -1199140199228041766277120000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host224 tags6).trans Erdos23Certificate90H8Core.number224_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host224 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host224 tags6).trans Erdos23Certificate90H8Core.number224_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host224 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host224 tags6).trans Erdos23Certificate90H8Core.number224_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host224 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host224 tags6).trans Erdos23Certificate90H8Core.number224_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host224 = 384394785541476435716691711601704960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host224 Erdos23Certificate90H8Core.tags224_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host224 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number224_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host224 = -1395414726278637012804618699081277440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host224 Erdos23Certificate90H8Core.tags224_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host224 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number224_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host224 = 17187560033078508762000682215014400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host224 symm Erdos23Certificate90H8Core.tags224_2 Erdos23Certificate90H8Core.tagOK224_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host224 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number224_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host224 = 2999963733187358345892480504895242240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host224 Erdos23Certificate90H8Core.tags224_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host224 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number224_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host224 = -12011648860665619389795409696112640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host224 Erdos23Certificate90H8Core.tags224_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host224 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number224_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host224 = -34535191693126370735625104902348800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host224 symm Erdos23Certificate90H8Core.tags224_3 Erdos23Certificate90H8Core.tagOK224_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host224 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number224_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host224 = -1299249970039867485423789613504512000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host224 Erdos23Certificate90H8Core.tags224_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host224 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number224_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host224 = 630154628159522374495887525627494400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host224 Erdos23Certificate90H8Core.tags224_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host224 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number224_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host224 = 272654710018375758646913558450749440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host224 Erdos23Certificate90H8Core.tags224_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host224 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number224_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host224 = 63565761026912485549091438796595200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host224 symm Erdos23Certificate90H8Core.tags224_3 Erdos23Certificate90H8Core.tagOK224_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host224 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number224_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host224 = -563119047483039153517068637765632000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host224 symm Erdos23Certificate90H8Core.tags224_3 Erdos23Certificate90H8Core.tagOK224_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host224 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number224_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host224 = -3001071720844148402626560000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host224 = 2220143600348320260278724970032460800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost224
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host224 = -263253357073590615333119373757440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host224).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
