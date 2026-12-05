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
import Erdos23Certificate90H8CoreHost275Pairs
import Erdos23Certificate90H8CoreHost275Grams
import Erdos23Certificate90H8WideWindow270
import Erdos23Certificate90H8CoreHost276Pairs
import Erdos23Certificate90H8CoreHost276Grams
import Erdos23Certificate90H8CoreHost277Pairs
import Erdos23Certificate90H8CoreHost277Grams
import Erdos23Certificate90H8CoreHost278Pairs
import Erdos23Certificate90H8CoreHost278Grams
import Erdos23Certificate90H8CoreHost279Pairs
import Erdos23Certificate90H8CoreHost279Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked275 : score (matrix 8 0x234873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host275 = matrix 8 0x234873 :=
    Erdos23Certificate90H8.padded_eq 0x234873 Erdos23Certificate90H8Core.padding275 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host275 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host275 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags275_2, Erdos23Certificate90H8Core.tagOK275_2, Erdos23Certificate90H8Core.tagLabel275_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host275 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags275_3, Erdos23Certificate90H8Core.tagOK275_3, Erdos23Certificate90H8Core.tagLabel275_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host275 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags275_4, Erdos23Certificate90H8Core.tagOK275_4, Erdos23Certificate90H8Core.tagLabel275_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host275 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags275_5, Erdos23Certificate90H8Core.tagOK275_5, Erdos23Certificate90H8Core.tagLabel275_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host275 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags275_6, Erdos23Certificate90H8Core.tagOK275_6, Erdos23Certificate90H8Core.tagLabel275_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host275 = 532689949575647359017984000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host275 tags4 tags5).trans Erdos23Certificate90H8Core.number275_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host275 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host275 Erdos23Certificate90H8Core.tags275_5 Erdos23Certificate90H8Core.tagOK275_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host275 tags5).trans (hs.trans Erdos23Certificate90H8Core.number275_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host275 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host275 tags6).trans Erdos23Certificate90H8Core.number275_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host275 = 1066339925097568718446080000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host275 tags6).trans Erdos23Certificate90H8Core.number275_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host275 = 497940601911965168499166852343808000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host275 tags6).trans Erdos23Certificate90H8Core.number275_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host275 = 231723090290423025423360000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host275 tags6).trans Erdos23Certificate90H8Core.number275_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host275 = -22967294177353708385280000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host275 tags6).trans Erdos23Certificate90H8Core.number275_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host275 = 964753682656982544041717918214144000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host275 tags6).trans Erdos23Certificate90H8Core.number275_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host275 = 138871464672155587384320000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host275 tags6).trans Erdos23Certificate90H8Core.number275_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host275 = -1019810787573248955366232377576222720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host275 Erdos23Certificate90H8Core.tags275_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host275 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number275_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host275 = 32428865427848980835646486297968640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host275 Erdos23Certificate90H8Core.tags275_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host275 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number275_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host275 = -84106523421122489710030396293120000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host275 symm Erdos23Certificate90H8Core.tags275_2 Erdos23Certificate90H8Core.tagOK275_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host275 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number275_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host275 = -523046398199522834590012171710259200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host275 Erdos23Certificate90H8Core.tags275_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host275 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number275_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host275 = -186545830986274669304196000465530880 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host275 Erdos23Certificate90H8Core.tags275_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host275 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number275_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host275 = -267119664107673039685112986227763200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host275 symm Erdos23Certificate90H8Core.tags275_3 Erdos23Certificate90H8Core.tagOK275_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host275 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number275_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host275 = -903427894523216895716574918025666560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host275 Erdos23Certificate90H8Core.tags275_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host275 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number275_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host275 = 560179443545706834935895298559938560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host275 Erdos23Certificate90H8Core.tags275_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host275 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number275_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host275 = -13781078570071760770392493417697280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host275 Erdos23Certificate90H8Core.tags275_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host275 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number275_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host275 = -61228312028196134923834493435136000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host275 symm Erdos23Certificate90H8Core.tags275_3 Erdos23Certificate90H8Core.tagOK275_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host275 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number275_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host275 = -404686791311364769161723246496972800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host275 symm Erdos23Certificate90H8Core.tags275_3 Erdos23Certificate90H8Core.tagOK275_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host275 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number275_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host275 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host275 = -538469379855060707502128544409036800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost275
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host275 = -262931574807746531347072641546240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host275).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked276 : score (matrix 8 0x434873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host276 = matrix 8 0x434873 :=
    Erdos23Certificate90H8.padded_eq 0x434873 Erdos23Certificate90H8Core.padding276 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host276 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host276 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags276_2, Erdos23Certificate90H8Core.tagOK276_2, Erdos23Certificate90H8Core.tagLabel276_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host276 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags276_3, Erdos23Certificate90H8Core.tagOK276_3, Erdos23Certificate90H8Core.tagLabel276_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host276 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags276_4, Erdos23Certificate90H8Core.tagOK276_4, Erdos23Certificate90H8Core.tagLabel276_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host276 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags276_5, Erdos23Certificate90H8Core.tagOK276_5, Erdos23Certificate90H8Core.tagLabel276_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host276 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags276_6, Erdos23Certificate90H8Core.tagOK276_6, Erdos23Certificate90H8Core.tagLabel276_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host276 = 458613378544410883132416000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host276 tags4 tags5).trans Erdos23Certificate90H8Core.number276_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host276 = 30216131140457687040000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host276 Erdos23Certificate90H8Core.tags276_5 Erdos23Certificate90H8Core.tagOK276_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host276 tags5).trans (hs.trans Erdos23Certificate90H8Core.number276_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host276 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host276 tags6).trans Erdos23Certificate90H8Core.number276_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host276 = 1297339052171898552284160000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host276 tags6).trans Erdos23Certificate90H8Core.number276_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host276 = -774456249973973092162560000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host276 tags6).trans Erdos23Certificate90H8Core.number276_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host276 = 836213090769245742981120000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host276 tags6).trans Erdos23Certificate90H8Core.number276_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host276 = -228334225792478251944960000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host276 tags6).trans Erdos23Certificate90H8Core.number276_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host276 = -471400400468954470074850170427392000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host276 tags6).trans Erdos23Certificate90H8Core.number276_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host276 = -262452198350486209443840000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host276 tags6).trans Erdos23Certificate90H8Core.number276_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host276 = -53434608131613644351712547946956800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host276 Erdos23Certificate90H8Core.tags276_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host276 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number276_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host276 = 5886702932814487344734765208207360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host276 Erdos23Certificate90H8Core.tags276_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host276 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number276_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host276 = -75055325464120626698777098975641600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host276 symm Erdos23Certificate90H8Core.tags276_2 Erdos23Certificate90H8Core.tagOK276_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host276 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number276_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host276 = 104905283754744034244995626729676800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host276 Erdos23Certificate90H8Core.tags276_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host276 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number276_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host276 = 38998363888088275543577881239275520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host276 Erdos23Certificate90H8Core.tags276_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host276 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number276_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host276 = 168269516240645163859908136873113600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host276 symm Erdos23Certificate90H8Core.tags276_3 Erdos23Certificate90H8Core.tagOK276_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host276 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number276_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host276 = -384004947726421119292422936295526400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host276 Erdos23Certificate90H8Core.tags276_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host276 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number276_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host276 = -970899226282056992740395661742469120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host276 Erdos23Certificate90H8Core.tags276_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host276 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number276_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host276 = -74669365649369086796158677652792320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host276 Erdos23Certificate90H8Core.tags276_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host276 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number276_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host276 = -77974913485845539260847873438515200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host276 symm Erdos23Certificate90H8Core.tags276_3 Erdos23Certificate90H8Core.tagOK276_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host276 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number276_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host276 = 144413132467292697350603804265676800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host276 symm Erdos23Certificate90H8Core.tags276_3 Erdos23Certificate90H8Core.tagOK276_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host276 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number276_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host276 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host276 = 287564007924868774878036536506905600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost276
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host276 = -262801490852734106972215656437760 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host276).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked277 : score (matrix 8 0x834873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host277 = matrix 8 0x834873 :=
    Erdos23Certificate90H8.padded_eq 0x834873 Erdos23Certificate90H8Core.padding277 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host277 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host277 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags277_2, Erdos23Certificate90H8Core.tagOK277_2, Erdos23Certificate90H8Core.tagLabel277_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host277 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags277_3, Erdos23Certificate90H8Core.tagOK277_3, Erdos23Certificate90H8Core.tagLabel277_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host277 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags277_4, Erdos23Certificate90H8Core.tagOK277_4, Erdos23Certificate90H8Core.tagLabel277_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host277 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags277_5, Erdos23Certificate90H8Core.tagOK277_5, Erdos23Certificate90H8Core.tagLabel277_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host277 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags277_6, Erdos23Certificate90H8Core.tagOK277_6, Erdos23Certificate90H8Core.tagLabel277_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host277 = -93515870676775497172992000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host277 tags4 tags5).trans Erdos23Certificate90H8Core.number277_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host277 = 30216131140457687040000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host277 Erdos23Certificate90H8Core.tags277_5 Erdos23Certificate90H8Core.tagOK277_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host277 tags5).trans (hs.trans Erdos23Certificate90H8Core.number277_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host277 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host277 tags6).trans Erdos23Certificate90H8Core.number277_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host277 = -375410287745779447887801973793280000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host277 tags6).trans Erdos23Certificate90H8Core.number277_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host277 = 827127302081231800535040000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host277 tags6).trans Erdos23Certificate90H8Core.number277_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host277 = 886943670623072004096000000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host277 tags6).trans Erdos23Certificate90H8Core.number277_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host277 = 60930059134389508546560000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host277 tags6).trans Erdos23Certificate90H8Core.number277_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host277 = -462950332355819683482571217166336000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host277 tags6).trans Erdos23Certificate90H8Core.number277_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host277 = -107355661811450788538880000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host277 tags6).trans Erdos23Certificate90H8Core.number277_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host277 = 149899861387393397764618733403678720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host277 Erdos23Certificate90H8Core.tags277_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host277 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number277_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host277 = -132968653758854376616280201252935680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host277 Erdos23Certificate90H8Core.tags277_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host277 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number277_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host277 = -22342178744282081325322677716582400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host277 symm Erdos23Certificate90H8Core.tags277_2 Erdos23Certificate90H8Core.tagOK277_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host277 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number277_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host277 = 360200040248758049295897203290828800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host277 Erdos23Certificate90H8Core.tags277_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host277 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number277_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host277 = -221431777756920507825731457741711360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host277 Erdos23Certificate90H8Core.tags277_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host277 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number277_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host277 = -316962960784188655012361275911782400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host277 symm Erdos23Certificate90H8Core.tags277_3 Erdos23Certificate90H8Core.tagOK277_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host277 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number277_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host277 = -148718128659923570320421961582919680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host277 Erdos23Certificate90H8Core.tags277_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host277 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number277_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host277 = -137208226899907036360230704057180160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host277 Erdos23Certificate90H8Core.tags277_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host277 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number277_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host277 = 68636315280519001775068753986769920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host277 Erdos23Certificate90H8Core.tags277_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host277 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number277_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host277 = -57845875067146849917724161651302400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host277 symm Erdos23Certificate90H8Core.tags277_3 Erdos23Certificate90H8Core.tagOK277_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host277 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number277_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host277 = -80258883245443192431357520006348800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host277 symm Erdos23Certificate90H8Core.tags277_3 Erdos23Certificate90H8Core.tagOK277_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host277 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number277_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host277 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host277 = -227247563921579315974813893007622400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost277
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host277 = -263021532249553813304353206723840 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host277).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked278 : score (matrix 8 0xc34873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host278 = matrix 8 0xc34873 :=
    Erdos23Certificate90H8.padded_eq 0xc34873 Erdos23Certificate90H8Core.padding278 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host278 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host278 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags278_2, Erdos23Certificate90H8Core.tagOK278_2, Erdos23Certificate90H8Core.tagLabel278_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host278 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags278_3, Erdos23Certificate90H8Core.tagOK278_3, Erdos23Certificate90H8Core.tagLabel278_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host278 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags278_4, Erdos23Certificate90H8Core.tagOK278_4, Erdos23Certificate90H8Core.tagLabel278_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host278 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags278_5, Erdos23Certificate90H8Core.tagOK278_5, Erdos23Certificate90H8Core.tagLabel278_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host278 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags278_6, Erdos23Certificate90H8Core.tagOK278_6, Erdos23Certificate90H8Core.tagLabel278_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host278 = -633104763006900323994624000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host278 tags4 tags5).trans Erdos23Certificate90H8Core.number278_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host278 = 21582950814612633600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host278 Erdos23Certificate90H8Core.tags278_5 Erdos23Certificate90H8Core.tagOK278_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host278 tags5).trans (hs.trans Erdos23Certificate90H8Core.number278_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host278 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host278 tags6).trans Erdos23Certificate90H8Core.number278_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host278 = -1275258138980825511217799877966336000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host278 tags6).trans Erdos23Certificate90H8Core.number278_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host278 = 394886051686142112983040000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host278 tags6).trans Erdos23Certificate90H8Core.number278_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host278 = 2185075032284955773545489876451328000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host278 tags6).trans Erdos23Certificate90H8Core.number278_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host278 = -123416766800460914457600000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host278 tags6).trans Erdos23Certificate90H8Core.number278_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host278 = 1124314210931067146173366834269696000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host278 tags6).trans Erdos23Certificate90H8Core.number278_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host278 = -276953528418231646840320000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host278 tags6).trans Erdos23Certificate90H8Core.number278_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host278 = -800336505028417052681957499892869120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host278 Erdos23Certificate90H8Core.tags278_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host278 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number278_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host278 = 164065283210703383786378671226173440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host278 Erdos23Certificate90H8Core.tags278_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host278 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number278_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host278 = -38525659473602549753133248987136000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host278 symm Erdos23Certificate90H8Core.tags278_2 Erdos23Certificate90H8Core.tagOK278_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host278 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number278_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host278 = -281085871234999531982416412473405440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host278 Erdos23Certificate90H8Core.tags278_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host278 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number278_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host278 = 418893834296418978496521826352885760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host278 Erdos23Certificate90H8Core.tags278_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host278 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number278_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host278 = -4518522022951412439119023740364800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host278 symm Erdos23Certificate90H8Core.tags278_3 Erdos23Certificate90H8Core.tagOK278_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host278 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number278_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host278 = 218794035772121004562181112793313280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host278 Erdos23Certificate90H8Core.tags278_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host278 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number278_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host278 = -1693198852690672211890175832535695360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host278 Erdos23Certificate90H8Core.tags278_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host278 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number278_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host278 = 46581785139910712686935019411368960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host278 Erdos23Certificate90H8Core.tags278_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host278 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number278_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host278 = 459965316435921916751767696362086400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host278 symm Erdos23Certificate90H8Core.tags278_3 Erdos23Certificate90H8Core.tagOK278_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host278 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number278_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host278 = -67266370396533234096516700569600000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host278 symm Erdos23Certificate90H8Core.tags278_3 Erdos23Certificate90H8Core.tagOK278_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host278 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number278_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host278 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host278 = 159243570700876211127989536926662400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost278
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host278 = -262906780864515639992022371892480 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host278).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked279 : score (matrix 8 0x1034873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host279 = matrix 8 0x1034873 :=
    Erdos23Certificate90H8.padded_eq 0x1034873 Erdos23Certificate90H8Core.padding279 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host279 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host279 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags279_2, Erdos23Certificate90H8Core.tagOK279_2, Erdos23Certificate90H8Core.tagLabel279_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host279 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags279_3, Erdos23Certificate90H8Core.tagOK279_3, Erdos23Certificate90H8Core.tagLabel279_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host279 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags279_4, Erdos23Certificate90H8Core.tagOK279_4, Erdos23Certificate90H8Core.tagLabel279_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host279 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags279_5, Erdos23Certificate90H8Core.tagOK279_5, Erdos23Certificate90H8Core.tagLabel279_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host279 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags279_6, Erdos23Certificate90H8Core.tagOK279_6, Erdos23Certificate90H8Core.tagLabel279_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host279 = -218190825964620287944704000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host279 tags4 tags5).trans Erdos23Certificate90H8Core.number279_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host279 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host279 Erdos23Certificate90H8Core.tags279_5 Erdos23Certificate90H8Core.tagOK279_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host279 tags5).trans (hs.trans Erdos23Certificate90H8Core.number279_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host279 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host279 tags6).trans Erdos23Certificate90H8Core.number279_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host279 = -172707385518960643169280000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host279 tags6).trans Erdos23Certificate90H8Core.number279_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host279 = -166493169227829685570560000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host279 tags6).trans Erdos23Certificate90H8Core.number279_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host279 = -545483566875267008271360000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host279 tags6).trans Erdos23Certificate90H8Core.number279_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host279 = 786619659760355013626880000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host279 tags6).trans Erdos23Certificate90H8Core.number279_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host279 = 234768109160227147417169637101568000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host279 tags6).trans Erdos23Certificate90H8Core.number279_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host279 = 4108590124191813979247102880768000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host279 tags6).trans Erdos23Certificate90H8Core.number279_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host279 = -218905303356779605731868140047554560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host279 Erdos23Certificate90H8Core.tags279_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host279 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number279_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host279 = 362179174024635761655339912868008960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host279 Erdos23Certificate90H8Core.tags279_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host279 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number279_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host279 = 17822599055332114985921541419827200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host279 symm Erdos23Certificate90H8Core.tags279_2 Erdos23Certificate90H8Core.tagOK279_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host279 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number279_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host279 = 248472986275289590836437609590763520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host279 Erdos23Certificate90H8Core.tags279_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host279 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number279_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host279 = 154478778449390547792239090911580160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host279 Erdos23Certificate90H8Core.tags279_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host279 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number279_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host279 = 1319791047369985073863654243430400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host279 symm Erdos23Certificate90H8Core.tags279_3 Erdos23Certificate90H8Core.tagOK279_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host279 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number279_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host279 = 466965552068913782477369900818759680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host279 Erdos23Certificate90H8Core.tags279_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host279 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number279_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host279 = 142032540892131545316644847619768320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host279 Erdos23Certificate90H8Core.tags279_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host279 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number279_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host279 = 7878980614169836585303450231587840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host279 Erdos23Certificate90H8Core.tags279_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host279 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number279_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host279 = 451816486914174504084751290163200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host279 symm Erdos23Certificate90H8Core.tags279_3 Erdos23Certificate90H8Core.tagOK279_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host279 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number279_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host279 = -188056086347501496653591103042355200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host279 symm Erdos23Certificate90H8Core.tags279_3 Erdos23Certificate90H8Core.tagOK279_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host279 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number279_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host279 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host279 = -917525211547521834459536226320736000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost279
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host279 = -262970879559247550397970434420480 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host279).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
