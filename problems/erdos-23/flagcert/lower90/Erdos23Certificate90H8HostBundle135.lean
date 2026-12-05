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
import Erdos23Certificate90H8CoreHost135Pairs
import Erdos23Certificate90H8CoreHost135Grams
import Erdos23Certificate90H8WideWindow135
import Erdos23Certificate90H8CoreHost136Pairs
import Erdos23Certificate90H8CoreHost136Grams
import Erdos23Certificate90H8CoreHost137Pairs
import Erdos23Certificate90H8CoreHost137Grams
import Erdos23Certificate90H8CoreHost138Pairs
import Erdos23Certificate90H8CoreHost138Grams
import Erdos23Certificate90H8CoreHost139Pairs
import Erdos23Certificate90H8CoreHost139Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked135 : score (matrix 8 0x910713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host135 = matrix 8 0x910713 :=
    Erdos23Certificate90H8.padded_eq 0x910713 Erdos23Certificate90H8Core.padding135 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host135 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host135 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags135_2, Erdos23Certificate90H8Core.tagOK135_2, Erdos23Certificate90H8Core.tagLabel135_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host135 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags135_3, Erdos23Certificate90H8Core.tagOK135_3, Erdos23Certificate90H8Core.tagLabel135_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host135 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags135_4, Erdos23Certificate90H8Core.tagOK135_4, Erdos23Certificate90H8Core.tagLabel135_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host135 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags135_5, Erdos23Certificate90H8Core.tagOK135_5, Erdos23Certificate90H8Core.tagLabel135_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host135 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags135_6, Erdos23Certificate90H8Core.tagOK135_6, Erdos23Certificate90H8Core.tagLabel135_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host135 = -680524024626266139906048000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host135 tags4 tags5).trans Erdos23Certificate90H8Core.number135_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host135 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host135 Erdos23Certificate90H8Core.tags135_5 Erdos23Certificate90H8Core.tagOK135_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host135 tags5).trans (hs.trans Erdos23Certificate90H8Core.number135_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host135 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host135 tags6).trans Erdos23Certificate90H8Core.number135_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host135 = -131806263731516404208640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host135 tags6).trans Erdos23Certificate90H8Core.number135_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host135 = 82278072791395040431773056719872000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host135 tags6).trans Erdos23Certificate90H8Core.number135_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host135 = -405238509463285357009920000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host135 tags6).trans Erdos23Certificate90H8Core.number135_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host135 = 327010251811687227463680000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host135 tags6).trans Erdos23Certificate90H8Core.number135_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host135 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host135 tags6).trans Erdos23Certificate90H8Core.number135_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host135 = -42558555457053368483999873264640000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host135 tags6).trans Erdos23Certificate90H8Core.number135_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host135 = 27764192684813506438563079651537920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host135 Erdos23Certificate90H8Core.tags135_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host135 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number135_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host135 = 240569727326429195382232419506903040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host135 Erdos23Certificate90H8Core.tags135_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host135 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number135_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host135 = -8810325852104022807906691670016000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host135 symm Erdos23Certificate90H8Core.tags135_2 Erdos23Certificate90H8Core.tagOK135_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host135 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number135_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host135 = 142501659993054339007282735846809600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host135 Erdos23Certificate90H8Core.tags135_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host135 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number135_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host135 = -49458794112293509214607218118297600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host135 Erdos23Certificate90H8Core.tags135_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host135 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number135_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host135 = -74004805853251523838807859061452800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host135 symm Erdos23Certificate90H8Core.tags135_3 Erdos23Certificate90H8Core.tagOK135_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host135 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number135_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host135 = -248239182098403962924679710712115200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host135 Erdos23Certificate90H8Core.tags135_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host135 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number135_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host135 = -896155015623631350386712337189416960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host135 Erdos23Certificate90H8Core.tags135_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host135 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number135_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host135 = -1392830937144475257614058450931200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host135 Erdos23Certificate90H8Core.tags135_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host135 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number135_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host135 = 24756216282519236344147465676390400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host135 symm Erdos23Certificate90H8Core.tags135_3 Erdos23Certificate90H8Core.tagOK135_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host135 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number135_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host135 = 44546913476837504779665679441920000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host135 symm Erdos23Certificate90H8Core.tags135_3 Erdos23Certificate90H8Core.tagOK135_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host135 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number135_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host135 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host135 = 1648498234490729081113957392972960000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost135
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host135 = -263038897484983077633918650476800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host135).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked136 : score (matrix 8 0xd10713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host136 = matrix 8 0xd10713 :=
    Erdos23Certificate90H8.padded_eq 0xd10713 Erdos23Certificate90H8Core.padding136 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host136 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host136 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags136_2, Erdos23Certificate90H8Core.tagOK136_2, Erdos23Certificate90H8Core.tagLabel136_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host136 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags136_3, Erdos23Certificate90H8Core.tagOK136_3, Erdos23Certificate90H8Core.tagLabel136_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host136 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags136_4, Erdos23Certificate90H8Core.tagOK136_4, Erdos23Certificate90H8Core.tagLabel136_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host136 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags136_5, Erdos23Certificate90H8Core.tagOK136_5, Erdos23Certificate90H8Core.tagLabel136_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host136 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags136_6, Erdos23Certificate90H8Core.tagOK136_6, Erdos23Certificate90H8Core.tagLabel136_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host136 = -1068974868104202476583936000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host136 tags4 tags5).trans Erdos23Certificate90H8Core.number136_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host136 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host136 Erdos23Certificate90H8Core.tags136_5 Erdos23Certificate90H8Core.tagOK136_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host136 tags5).trans (hs.trans Erdos23Certificate90H8Core.number136_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host136 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host136 tags6).trans Erdos23Certificate90H8Core.number136_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host136 = -172707385518960643169280000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host136 tags6).trans Erdos23Certificate90H8Core.number136_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host136 = -5982519502802039662080000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host136 tags6).trans Erdos23Certificate90H8Core.number136_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host136 = 393681619725533797109760000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host136 tags6).trans Erdos23Certificate90H8Core.number136_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host136 = 766595407771664038149120000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host136 tags6).trans Erdos23Certificate90H8Core.number136_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host136 = 892497599499075829685540644045824000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host136 tags6).trans Erdos23Certificate90H8Core.number136_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host136 = -18058832982282191822294108156928000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host136 tags6).trans Erdos23Certificate90H8Core.number136_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host136 = -63178955610755045010335383670830080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host136 Erdos23Certificate90H8Core.tags136_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host136 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number136_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host136 = -279109656626361879718746000831052800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host136 Erdos23Certificate90H8Core.tags136_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host136 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number136_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host136 = -52945104707438979324857737081651200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host136 symm Erdos23Certificate90H8Core.tags136_2 Erdos23Certificate90H8Core.tagOK136_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host136 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number136_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host136 = -119020972573409010186362681926103040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host136 Erdos23Certificate90H8Core.tags136_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host136 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number136_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host136 = -268987145574612222194259669007687680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host136 Erdos23Certificate90H8Core.tags136_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host136 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number136_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host136 = -97372077561960738645829408615065600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host136 symm Erdos23Certificate90H8Core.tags136_3 Erdos23Certificate90H8Core.tagOK136_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host136 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number136_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host136 = -652106584844602487817256912569016320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host136 Erdos23Certificate90H8Core.tags136_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host136 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number136_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host136 = 213112805902898266795617153321062400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host136 Erdos23Certificate90H8Core.tags136_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host136 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number136_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host136 = -22988729776025397458049009869345280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host136 Erdos23Certificate90H8Core.tags136_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host136 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number136_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host136 = 21643150060234538424091072652544000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host136 symm Erdos23Certificate90H8Core.tags136_3 Erdos23Certificate90H8Core.tagOK136_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host136 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number136_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host136 = 167060591651248143916473508567449600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host136 symm Erdos23Certificate90H8Core.tags136_3 Erdos23Certificate90H8Core.tagOK136_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host136 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number136_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host136 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host136 = 366578733119878598160452459600505600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost136
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host136 = -262925652879899352232073540294400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host136).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked137 : score (matrix 8 0x1910713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host137 = matrix 8 0x1910713 :=
    Erdos23Certificate90H8.padded_eq 0x1910713 Erdos23Certificate90H8Core.padding137 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host137 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host137 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags137_2, Erdos23Certificate90H8Core.tagOK137_2, Erdos23Certificate90H8Core.tagLabel137_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host137 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags137_3, Erdos23Certificate90H8Core.tagOK137_3, Erdos23Certificate90H8Core.tagLabel137_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host137 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags137_4, Erdos23Certificate90H8Core.tagOK137_4, Erdos23Certificate90H8Core.tagLabel137_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host137 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags137_5, Erdos23Certificate90H8Core.tagOK137_5, Erdos23Certificate90H8Core.tagLabel137_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host137 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags137_6, Erdos23Certificate90H8Core.tagOK137_6, Erdos23Certificate90H8Core.tagLabel137_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host137 = -2278231199796290682746880000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host137 tags4 tags5).trans Erdos23Certificate90H8Core.number137_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host137 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host137 Erdos23Certificate90H8Core.tags137_5 Erdos23Certificate90H8Core.tagOK137_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host137 tags5).trans (hs.trans Erdos23Certificate90H8Core.number137_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host137 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host137 tags6).trans Erdos23Certificate90H8Core.number137_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host137 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host137 tags6).trans Erdos23Certificate90H8Core.number137_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host137 = 211130957053435570661597327944704000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host137 tags6).trans Erdos23Certificate90H8Core.number137_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host137 = -361375547705895973662720000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host137 tags6).trans Erdos23Certificate90H8Core.number137_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host137 = -4133238582143483012153783941106688000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host137 tags6).trans Erdos23Certificate90H8Core.number137_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host137 = 1548309079523472627271680000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host137 tags6).trans Erdos23Certificate90H8Core.number137_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host137 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host137 tags6).trans Erdos23Certificate90H8Core.number137_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host137 = -381356655971378009457665178142617600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host137 Erdos23Certificate90H8Core.tags137_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host137 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number137_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host137 = 406312487335920438445166569509580800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host137 Erdos23Certificate90H8Core.tags137_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host137 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number137_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host137 = -7017605080327638447523148228198400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host137 Erdos23Certificate90H8Core.tags137_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host137 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number137_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host137 = 514478916638451847498919692895354880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host137 Erdos23Certificate90H8Core.tags137_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host137 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number137_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host137 = 345400676891685496503713769295319040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host137 Erdos23Certificate90H8Core.tags137_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host137 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number137_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host137 = 2770002721238460652026285228748800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host137 Erdos23Certificate90H8Core.tags137_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host137 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number137_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host137 = 13150941560270071155827603480494080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host137 Erdos23Certificate90H8Core.tags137_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host137 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number137_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host137 = -776115039553807642384484754459648000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host137 Erdos23Certificate90H8Core.tags137_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host137 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number137_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host137 = 25869749332994349668710973617244160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host137 Erdos23Certificate90H8Core.tags137_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host137 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number137_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host137 = 43688542539096019140453052613222400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host137 Erdos23Certificate90H8Core.tags137_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host137 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number137_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host137 = 461028174102342074242457088874905600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host137 Erdos23Certificate90H8Core.tags137_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host137 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number137_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host137 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host137 = 4364932235292675804983410371494246400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost137
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host137 = -262867259600198629094286983331840 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host137).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked138 : score (matrix 8 0x2110713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host138 = matrix 8 0x2110713 :=
    Erdos23Certificate90H8.padded_eq 0x2110713 Erdos23Certificate90H8Core.padding138 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host138 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host138 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags138_2, Erdos23Certificate90H8Core.tagOK138_2, Erdos23Certificate90H8Core.tagLabel138_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host138 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags138_3, Erdos23Certificate90H8Core.tagOK138_3, Erdos23Certificate90H8Core.tagLabel138_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host138 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags138_4, Erdos23Certificate90H8Core.tagOK138_4, Erdos23Certificate90H8Core.tagLabel138_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host138 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags138_5, Erdos23Certificate90H8Core.tagOK138_5, Erdos23Certificate90H8Core.tagLabel138_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host138 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags138_6, Erdos23Certificate90H8Core.tagOK138_6, Erdos23Certificate90H8Core.tagLabel138_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host138 = -466635261553089764179968000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host138 tags4 tags5).trans Erdos23Certificate90H8Core.number138_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host138 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host138 Erdos23Certificate90H8Core.tags138_5 Erdos23Certificate90H8Core.tagOK138_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host138 tags5).trans (hs.trans Erdos23Certificate90H8Core.number138_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host138 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host138 tags6).trans Erdos23Certificate90H8Core.number138_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host138 = -689045524612020096637819771385856000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host138 tags6).trans Erdos23Certificate90H8Core.number138_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host138 = 7627909460296899059951716896768000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host138 tags6).trans Erdos23Certificate90H8Core.number138_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host138 = 304649826103070584012800000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host138 tags6).trans Erdos23Certificate90H8Core.number138_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host138 = -403745552736087711181422958267392000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host138 tags6).trans Erdos23Certificate90H8Core.number138_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host138 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host138 tags6).trans Erdos23Certificate90H8Core.number138_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host138 = -95843665910534182502400000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host138 tags6).trans Erdos23Certificate90H8Core.number138_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host138 = 18951079537702359893015521667205120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host138 Erdos23Certificate90H8Core.tags138_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host138 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number138_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host138 = 630862281901586712374969559844792320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host138 Erdos23Certificate90H8Core.tags138_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host138 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number138_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host138 = -5885144961569742840272018900582400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host138 Erdos23Certificate90H8Core.tags138_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host138 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number138_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host138 = 136325058866141280582119689776291840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host138 Erdos23Certificate90H8Core.tags138_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host138 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number138_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host138 = -7588575366779034857371964052295680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host138 Erdos23Certificate90H8Core.tags138_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host138 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number138_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host138 = 7569380974695394519641569583513600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host138 Erdos23Certificate90H8Core.tags138_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host138 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number138_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host138 = -173321302661450443386603788079697920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host138 Erdos23Certificate90H8Core.tags138_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host138 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number138_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host138 = -191826146326314445636077085266247680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host138 Erdos23Certificate90H8Core.tags138_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host138 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number138_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host138 = 50589151667632387468630592232944640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host138 Erdos23Certificate90H8Core.tags138_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host138 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number138_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host138 = 166133647219372960144044074329497600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host138 Erdos23Certificate90H8Core.tags138_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host138 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number138_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host138 = 36103051568856417858101691290419200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host138 Erdos23Certificate90H8Core.tags138_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host138 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number138_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host138 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host138 = 674816882981715986647044383994643200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost138
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host138 = -262903846774438661616786335996160 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host138).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked139 : score (matrix 8 0x2310713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host139 = matrix 8 0x2310713 :=
    Erdos23Certificate90H8.padded_eq 0x2310713 Erdos23Certificate90H8Core.padding139 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host139 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host139 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags139_2, Erdos23Certificate90H8Core.tagOK139_2, Erdos23Certificate90H8Core.tagLabel139_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host139 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags139_3, Erdos23Certificate90H8Core.tagOK139_3, Erdos23Certificate90H8Core.tagLabel139_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host139 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags139_4, Erdos23Certificate90H8Core.tagOK139_4, Erdos23Certificate90H8Core.tagLabel139_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host139 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags139_5, Erdos23Certificate90H8Core.tagOK139_5, Erdos23Certificate90H8Core.tagLabel139_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host139 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags139_6, Erdos23Certificate90H8Core.tagOK139_6, Erdos23Certificate90H8Core.tagLabel139_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host139 = -1140400065178142501483520000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host139 tags4 tags5).trans Erdos23Certificate90H8Core.number139_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host139 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host139 Erdos23Certificate90H8Core.tags139_5 Erdos23Certificate90H8Core.tagOK139_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host139 tags5).trans (hs.trans Erdos23Certificate90H8Core.number139_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host139 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host139 tags6).trans Erdos23Certificate90H8Core.number139_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host139 = -813072304696289186599726320336384000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host139 tags6).trans Erdos23Certificate90H8Core.number139_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host139 = -113643699256978458904409160181248000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host139 tags6).trans Erdos23Certificate90H8Core.number139_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host139 = -71914554976428120337920000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host139 tags6).trans Erdos23Certificate90H8Core.number139_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host139 = -2528306748211559353758720000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host139 tags6).trans Erdos23Certificate90H8Core.number139_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host139 = 397752536304243250099200000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host139 tags6).trans Erdos23Certificate90H8Core.number139_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host139 = -51441200974633986109440000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host139 tags6).trans Erdos23Certificate90H8Core.number139_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host139 = 327823526402334182488692927898644480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host139 Erdos23Certificate90H8Core.tags139_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host139 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number139_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host139 = 681547243544254514121924255104010240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host139 Erdos23Certificate90H8Core.tags139_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host139 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number139_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host139 = -46747721085699578087969241292800000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host139 Erdos23Certificate90H8Core.tags139_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host139 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number139_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host139 = -261615963210448956502789106442547200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host139 Erdos23Certificate90H8Core.tags139_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host139 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number139_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host139 = -49524857923018381968002353403197440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host139 Erdos23Certificate90H8Core.tags139_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host139 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number139_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host139 = -25070043224495041537890843722188800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host139 Erdos23Certificate90H8Core.tags139_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host139 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number139_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host139 = 323000121787930465590158102223912960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host139 Erdos23Certificate90H8Core.tags139_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host139 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number139_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host139 = 568173749158166582008580642111324160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host139 Erdos23Certificate90H8Core.tags139_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host139 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number139_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host139 = 38451946202012723863404681352750080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host139 Erdos23Certificate90H8Core.tags139_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host139 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number139_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host139 = 267506649903348182601095522154854400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host139 Erdos23Certificate90H8Core.tags139_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host139 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number139_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host139 = 225932585350380773985387663350169600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host139 Erdos23Certificate90H8Core.tags139_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host139 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number139_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host139 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host139 = 2271285909606383910508465296193248000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost139
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host139 = -262890478638980023477934989451520 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host139).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
