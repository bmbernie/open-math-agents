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
import Erdos23Certificate90H8CoreHost200Pairs
import Erdos23Certificate90H8CoreHost200Grams
import Erdos23Certificate90H8WideWindow195
import Erdos23Certificate90H8CoreHost201Pairs
import Erdos23Certificate90H8CoreHost201Grams
import Erdos23Certificate90H8CoreHost202Pairs
import Erdos23Certificate90H8CoreHost202Grams
import Erdos23Certificate90H8CoreHost203Pairs
import Erdos23Certificate90H8CoreHost203Grams
import Erdos23Certificate90H8CoreHost204Pairs
import Erdos23Certificate90H8CoreHost204Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked200 : score (matrix 8 0x8004033) < 0 := by
  have padded : Erdos23Certificate90H8Core.host200 = matrix 8 0x8004033 :=
    Erdos23Certificate90H8.padded_eq 0x8004033 Erdos23Certificate90H8Core.padding200 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host200 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host200 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags200_2, Erdos23Certificate90H8Core.tagOK200_2, Erdos23Certificate90H8Core.tagLabel200_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host200 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags200_3, Erdos23Certificate90H8Core.tagOK200_3, Erdos23Certificate90H8Core.tagLabel200_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host200 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags200_4, Erdos23Certificate90H8Core.tagOK200_4, Erdos23Certificate90H8Core.tagLabel200_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host200 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags200_5, Erdos23Certificate90H8Core.tagOK200_5, Erdos23Certificate90H8Core.tagLabel200_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host200 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags200_6, Erdos23Certificate90H8Core.tagOK200_6, Erdos23Certificate90H8Core.tagLabel200_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host200 = -446355240906727530233856000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host200 tags4 tags5).trans Erdos23Certificate90H8Core.number200_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host200 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host200 Erdos23Certificate90H8Core.tags200_5 Erdos23Certificate90H8Core.tagOK200_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host200 tags5).trans (hs.trans Erdos23Certificate90H8Core.number200_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host200 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host200 tags6).trans Erdos23Certificate90H8Core.number200_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host200 = 53286210344949602549760000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host200 tags6).trans Erdos23Certificate90H8Core.number200_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host200 = -1686210555696300915776049689874432000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host200 tags6).trans Erdos23Certificate90H8Core.number200_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host200 = 5116761716623450147530594772844544000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host200 tags6).trans Erdos23Certificate90H8Core.number200_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host200 = 1389771148396364262326378481094656000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host200 tags6).trans Erdos23Certificate90H8Core.number200_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host200 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host200 tags6).trans Erdos23Certificate90H8Core.number200_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host200 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host200 tags6).trans Erdos23Certificate90H8Core.number200_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host200 = 644482943538618813669927235889971200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host200 Erdos23Certificate90H8Core.tags200_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host200 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number200_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host200 = 429656883991883038281929144233328640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host200 Erdos23Certificate90H8Core.tags200_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host200 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number200_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host200 = -83903973317454198231812355548774400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host200 symm Erdos23Certificate90H8Core.tags200_2 Erdos23Certificate90H8Core.tagOK200_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host200 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number200_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host200 = -1019025381848507172591346300944384000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host200 Erdos23Certificate90H8Core.tags200_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host200 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number200_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host200 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host200 Erdos23Certificate90H8Core.tags200_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host200 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number200_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host200 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host200 symm Erdos23Certificate90H8Core.tags200_3 Erdos23Certificate90H8Core.tagOK200_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host200 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number200_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host200 = -1798433267160641349422859887143895040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host200 Erdos23Certificate90H8Core.tags200_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host200 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number200_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host200 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host200 Erdos23Certificate90H8Core.tags200_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host200 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number200_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host200 = 435205155232365493147510808089804800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host200 Erdos23Certificate90H8Core.tags200_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host200 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number200_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host200 = -91069477050245472864122024868249600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host200 symm Erdos23Certificate90H8Core.tags200_3 Erdos23Certificate90H8Core.tagOK200_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host200 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number200_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host200 = -1040052918525997706085714901047705600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host200 symm Erdos23Certificate90H8Core.tags200_3 Erdos23Certificate90H8Core.tagOK200_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host200 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number200_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host200 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host200 = -1904376437703252415510171761380198400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost200
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host200 = -263194081495403209832478655334400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host200).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked201 : score (matrix 8 0xc033) < 0 := by
  have padded : Erdos23Certificate90H8Core.host201 = matrix 8 0xc033 :=
    Erdos23Certificate90H8.padded_eq 0xc033 Erdos23Certificate90H8Core.padding201 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host201 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host201 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags201_2, Erdos23Certificate90H8Core.tagOK201_2, Erdos23Certificate90H8Core.tagLabel201_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host201 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags201_3, Erdos23Certificate90H8Core.tagOK201_3, Erdos23Certificate90H8Core.tagLabel201_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host201 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags201_4, Erdos23Certificate90H8Core.tagOK201_4, Erdos23Certificate90H8Core.tagLabel201_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host201 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags201_5, Erdos23Certificate90H8Core.tagOK201_5, Erdos23Certificate90H8Core.tagLabel201_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host201 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags201_6, Erdos23Certificate90H8Core.tagOK201_6, Erdos23Certificate90H8Core.tagLabel201_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host201 = 609142795728033920145408000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host201 tags4 tags5).trans Erdos23Certificate90H8Core.number201_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host201 = 129497704887675801600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host201 Erdos23Certificate90H8Core.tags201_5 Erdos23Certificate90H8Core.tagOK201_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host201 tags5).trans (hs.trans Erdos23Certificate90H8Core.number201_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host201 = -1568569207228713014814720000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host201 tags6).trans Erdos23Certificate90H8Core.number201_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host201 = 2313084531969982856100005881228800000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host201 tags6).trans Erdos23Certificate90H8Core.number201_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host201 = 656487012474909622083803083674624000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host201 tags6).trans Erdos23Certificate90H8Core.number201_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host201 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host201 tags6).trans Erdos23Certificate90H8Core.number201_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host201 = -403468823961714206731863642490368000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host201 tags6).trans Erdos23Certificate90H8Core.number201_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host201 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host201 tags6).trans Erdos23Certificate90H8Core.number201_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host201 = -390217518084709435760640000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host201 tags6).trans Erdos23Certificate90H8Core.number201_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host201 = 25346123060496900506774292038860800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host201 Erdos23Certificate90H8Core.tags201_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host201 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number201_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host201 = -44618320654112502397021514049515520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host201 Erdos23Certificate90H8Core.tags201_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host201 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number201_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host201 = -21707223440614224137655809974272000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host201 symm Erdos23Certificate90H8Core.tags201_2 Erdos23Certificate90H8Core.tagOK201_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host201 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number201_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host201 = 575863994966014943370797994625720320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host201 Erdos23Certificate90H8Core.tags201_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host201 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number201_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host201 = -24233091637003258048307091696660480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host201 Erdos23Certificate90H8Core.tags201_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host201 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number201_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host201 = 7214027017160836858003800406732800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host201 symm Erdos23Certificate90H8Core.tags201_3 Erdos23Certificate90H8Core.tagOK201_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host201 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number201_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host201 = -429521011655365206732924772130856960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host201 Erdos23Certificate90H8Core.tags201_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host201 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number201_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host201 = -218505309553818596464788067348193280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host201 Erdos23Certificate90H8Core.tags201_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host201 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number201_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host201 = -70051870449850172363058246865612800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host201 Erdos23Certificate90H8Core.tags201_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host201 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number201_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host201 = 191240288136226808006180489996544000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host201 symm Erdos23Certificate90H8Core.tags201_3 Erdos23Certificate90H8Core.tagOK201_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host201 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number201_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host201 = -495110737881172641971184668835840000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host201 symm Erdos23Certificate90H8Core.tags201_3 Erdos23Certificate90H8Core.tagOK201_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host201 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number201_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host201 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host201 = -842136443189716854524286117327782400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost201
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host201 = -263079496288425275476388747819520 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host201).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked202 : score (matrix 8 0x20c033) < 0 := by
  have padded : Erdos23Certificate90H8Core.host202 = matrix 8 0x20c033 :=
    Erdos23Certificate90H8.padded_eq 0x20c033 Erdos23Certificate90H8Core.padding202 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host202 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host202 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags202_2, Erdos23Certificate90H8Core.tagOK202_2, Erdos23Certificate90H8Core.tagLabel202_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host202 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags202_3, Erdos23Certificate90H8Core.tagOK202_3, Erdos23Certificate90H8Core.tagLabel202_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host202 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags202_4, Erdos23Certificate90H8Core.tagOK202_4, Erdos23Certificate90H8Core.tagLabel202_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host202 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags202_5, Erdos23Certificate90H8Core.tagOK202_5, Erdos23Certificate90H8Core.tagLabel202_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host202 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags202_6, Erdos23Certificate90H8Core.tagOK202_6, Erdos23Certificate90H8Core.tagLabel202_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host202 = 1042993350950397759424512000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host202 tags4 tags5).trans Erdos23Certificate90H8Core.number202_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host202 = 112231344235985694720000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host202 Erdos23Certificate90H8Core.tags202_5 Erdos23Certificate90H8Core.tagOK202_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host202 tags5).trans (hs.trans Erdos23Certificate90H8Core.number202_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host202 = -1476635571860420303861760000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host202 tags6).trans Erdos23Certificate90H8Core.number202_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host202 = -3285235245366774405126340491027456000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host202 tags6).trans Erdos23Certificate90H8Core.number202_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host202 = -234715141382773939937280000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host202 tags6).trans Erdos23Certificate90H8Core.number202_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host202 = 517084362851484339394560000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host202 tags6).trans Erdos23Certificate90H8Core.number202_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host202 = 1592956178805033641153157331018752000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host202 tags6).trans Erdos23Certificate90H8Core.number202_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host202 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host202 tags6).trans Erdos23Certificate90H8Core.number202_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host202 = -502478739423106423971840000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host202 tags6).trans Erdos23Certificate90H8Core.number202_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host202 = 1228941615891438687915743698398412800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host202 Erdos23Certificate90H8Core.tags202_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host202 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number202_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host202 = 639163121058530790697145645202309120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host202 Erdos23Certificate90H8Core.tags202_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host202 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number202_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host202 = -40062258465429859118257616643686400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host202 symm Erdos23Certificate90H8Core.tags202_2 Erdos23Certificate90H8Core.tagOK202_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host202 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number202_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host202 = -229690551196471709552896996104867840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host202 Erdos23Certificate90H8Core.tags202_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host202 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number202_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host202 = -76692429223791482816268653445857280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host202 Erdos23Certificate90H8Core.tags202_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host202 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number202_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host202 = -104652280733546082476680424538624000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host202 symm Erdos23Certificate90H8Core.tags202_3 Erdos23Certificate90H8Core.tagOK202_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host202 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number202_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host202 = -65240174727647273957845015718461440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host202 Erdos23Certificate90H8Core.tags202_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host202 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number202_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host202 = 335296958721305562429858872077271040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host202 Erdos23Certificate90H8Core.tags202_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host202 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number202_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host202 = 241038488204066916422654681678592000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host202 Erdos23Certificate90H8Core.tags202_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host202 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number202_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host202 = -7582928766754953566547994812364800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host202 symm Erdos23Certificate90H8Core.tags202_3 Erdos23Certificate90H8Core.tagOK202_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host202 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number202_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host202 = -520851207848046246370380571213824000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host202 symm Erdos23Certificate90H8Core.tags202_3 Erdos23Certificate90H8Core.tagOK202_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host202 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number202_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host202 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host202 = 833868245586585789303394336435123200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost202
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host202 = -262862689933499295071198694681600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host202).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked203 : score (matrix 8 0x40c033) < 0 := by
  have padded : Erdos23Certificate90H8Core.host203 = matrix 8 0x40c033 :=
    Erdos23Certificate90H8.padded_eq 0x40c033 Erdos23Certificate90H8Core.padding203 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host203 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host203 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags203_2, Erdos23Certificate90H8Core.tagOK203_2, Erdos23Certificate90H8Core.tagLabel203_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host203 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags203_3, Erdos23Certificate90H8Core.tagOK203_3, Erdos23Certificate90H8Core.tagLabel203_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host203 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags203_4, Erdos23Certificate90H8Core.tagOK203_4, Erdos23Certificate90H8Core.tagLabel203_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host203 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags203_5, Erdos23Certificate90H8Core.tagOK203_5, Erdos23Certificate90H8Core.tagLabel203_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host203 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags203_6, Erdos23Certificate90H8Core.tagOK203_6, Erdos23Certificate90H8Core.tagLabel203_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host203 = 643256917163854388398080000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host203 tags4 tags5).trans Erdos23Certificate90H8Core.number203_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host203 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host203 Erdos23Certificate90H8Core.tags203_5 Erdos23Certificate90H8Core.tagOK203_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host203 tags5).trans (hs.trans Erdos23Certificate90H8Core.number203_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host203 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host203 tags6).trans Erdos23Certificate90H8Core.number203_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host203 = 1309637537963521167059140025263104000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host203 tags6).trans Erdos23Certificate90H8Core.number203_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host203 = 221285914774774396968960000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host203 tags6).trans Erdos23Certificate90H8Core.number203_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host203 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host203 tags6).trans Erdos23Certificate90H8Core.number203_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host203 = -100078659810125300322678688680960000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host203 tags6).trans Erdos23Certificate90H8Core.number203_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host203 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host203 tags6).trans Erdos23Certificate90H8Core.number203_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host203 = -125287668668220911677440000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host203 tags6).trans Erdos23Certificate90H8Core.number203_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host203 = -140795130960988453266361879277076480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host203 Erdos23Certificate90H8Core.tags203_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host203 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number203_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host203 = 822638211855882119736803835442606080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host203 Erdos23Certificate90H8Core.tags203_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host203 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number203_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host203 = 38645532148174396722729584610508800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host203 symm Erdos23Certificate90H8Core.tags203_2 Erdos23Certificate90H8Core.tagOK203_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host203 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number203_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host203 = 258014769129555221676005918114365440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host203 Erdos23Certificate90H8Core.tags203_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host203 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number203_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host203 = 203431732926247789075989072879513600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host203 Erdos23Certificate90H8Core.tags203_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host203 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number203_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host203 = 98865481619343469204317214058803200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host203 symm Erdos23Certificate90H8Core.tags203_3 Erdos23Certificate90H8Core.tagOK203_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host203 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number203_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host203 = -362028412658507965736384043871211520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host203 Erdos23Certificate90H8Core.tags203_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host203 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number203_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host203 = -1049619527088292728913436954836807680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host203 Erdos23Certificate90H8Core.tags203_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host203 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number203_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host203 = 214149120111805268941606578167715840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host203 Erdos23Certificate90H8Core.tags203_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host203 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number203_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host203 = -55468047651617935509437164112179200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host203 symm Erdos23Certificate90H8Core.tags203_3 Erdos23Certificate90H8Core.tagOK203_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host203 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number203_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host203 = -566494468978232790695830269984768000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host203 symm Erdos23Certificate90H8Core.tags203_3 Erdos23Certificate90H8Core.tagOK203_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host203 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number203_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host203 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host203 = -1410416267858083610113646508134976000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost203
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host203 = -262965980911478451583280361361920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host203).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked204 : score (matrix 8 0x100c033) < 0 := by
  have padded : Erdos23Certificate90H8Core.host204 = matrix 8 0x100c033 :=
    Erdos23Certificate90H8.padded_eq 0x100c033 Erdos23Certificate90H8Core.padding204 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host204 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host204 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags204_2, Erdos23Certificate90H8Core.tagOK204_2, Erdos23Certificate90H8Core.tagLabel204_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host204 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags204_3, Erdos23Certificate90H8Core.tagOK204_3, Erdos23Certificate90H8Core.tagLabel204_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host204 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags204_4, Erdos23Certificate90H8Core.tagOK204_4, Erdos23Certificate90H8Core.tagLabel204_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host204 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags204_5, Erdos23Certificate90H8Core.tagOK204_5, Erdos23Certificate90H8Core.tagLabel204_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host204 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags204_6, Erdos23Certificate90H8Core.tagOK204_6, Erdos23Certificate90H8Core.tagLabel204_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host204 = 9758521172668438646784000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host204 tags4 tags5).trans Erdos23Certificate90H8Core.number204_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host204 = 112231344235985694720000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host204 Erdos23Certificate90H8Core.tags204_5 Erdos23Certificate90H8Core.tagOK204_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host204 tags5).trans (hs.trans Erdos23Certificate90H8Core.number204_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host204 = -1476635571860420303861760000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host204 tags6).trans Erdos23Certificate90H8Core.number204_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host204 = 342002452909173527941451762457600000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host204 tags6).trans Erdos23Certificate90H8Core.number204_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host204 = 750320243001343563816960000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host204 tags6).trans Erdos23Certificate90H8Core.number204_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host204 = -606032766857256598351629901209600000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host204 tags6).trans Erdos23Certificate90H8Core.number204_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host204 = -683777395469843948835235094141952000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host204 tags6).trans Erdos23Certificate90H8Core.number204_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host204 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host204 tags6).trans Erdos23Certificate90H8Core.number204_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host204 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host204 tags6).trans Erdos23Certificate90H8Core.number204_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host204 = -605720536014635803132522613600624640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host204 Erdos23Certificate90H8Core.tags204_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host204 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number204_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host204 = 292333762319890664245826306231746560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host204 Erdos23Certificate90H8Core.tags204_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host204 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number204_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host204 = 41171981680497601499956344609177600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host204 symm Erdos23Certificate90H8Core.tags204_2 Erdos23Certificate90H8Core.tagOK204_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host204 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number204_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host204 = 298006199055151518434632695342120960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host204 Erdos23Certificate90H8Core.tags204_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host204 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number204_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host204 = 29475251216562840016211757232128000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host204 Erdos23Certificate90H8Core.tags204_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host204 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number204_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host204 = 106240760864691899701697124492902400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host204 symm Erdos23Certificate90H8Core.tags204_3 Erdos23Certificate90H8Core.tagOK204_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host204 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number204_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host204 = 564712435240868228077949877571461120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host204 Erdos23Certificate90H8Core.tags204_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host204 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number204_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host204 = 881181503142321919685994440056995840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host204 Erdos23Certificate90H8Core.tags204_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host204 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number204_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host204 = 239038558873361144289911008278835200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host204 Erdos23Certificate90H8Core.tags204_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host204 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number204_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host204 = 97865667062312360309221160095027200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host204 symm Erdos23Certificate90H8Core.tags204_3 Erdos23Certificate90H8Core.tagOK204_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host204 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number204_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host204 = -601960499014355744371285514570956800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host204 symm Erdos23Certificate90H8Core.tags204_3 Erdos23Certificate90H8Core.tagOK204_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host204 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number204_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host204 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host204 = 209525087447596197423638401082342400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost204
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host204 = -263000994086799742198246072796160 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host204).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
