import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost030Pairs
import Erdos23Certificate90H8CoreHost030Grams
import Erdos23Certificate90H8WideWindow030
import Erdos23Certificate90H8CoreHost031Pairs
import Erdos23Certificate90H8CoreHost031Grams
import Erdos23Certificate90H8CoreHost032Pairs
import Erdos23Certificate90H8CoreHost032Grams
import Erdos23Certificate90H8CoreHost033Pairs
import Erdos23Certificate90H8CoreHost033Grams
import Erdos23Certificate90H8CoreHost034Pairs
import Erdos23Certificate90H8CoreHost034Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked30 : score (matrix 8 0x3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host30 = matrix 8 0x3 :=
    Erdos23Certificate90H8.padded_eq 0x3 Erdos23Certificate90H8Core.padding30 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host30 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host30 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags30_2, Erdos23Certificate90H8Core.tagOK30_2, Erdos23Certificate90H8Core.tagLabel30_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host30 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags30_3, Erdos23Certificate90H8Core.tagOK30_3, Erdos23Certificate90H8Core.tagLabel30_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host30 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags30_4, Erdos23Certificate90H8Core.tagOK30_4, Erdos23Certificate90H8Core.tagLabel30_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host30 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags30_5, Erdos23Certificate90H8Core.tagOK30_5, Erdos23Certificate90H8Core.tagLabel30_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host30 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags30_6, Erdos23Certificate90H8Core.tagOK30_6, Erdos23Certificate90H8Core.tagLabel30_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host30 = -665963139028289956761600000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host30 tags4 tags5).trans Erdos23Certificate90H8Core.number30_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host30 = 1700736524191475527680000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host30 tags5).trans Erdos23Certificate90H8Core.number30_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host30 = -14928572846663388131788800000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host30 tags6).trans Erdos23Certificate90H8Core.number30_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host30 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host30 tags6).trans Erdos23Certificate90H8Core.number30_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host30 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host30 tags6).trans Erdos23Certificate90H8Core.number30_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host30 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host30 tags6).trans Erdos23Certificate90H8Core.number30_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host30 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host30 tags6).trans Erdos23Certificate90H8Core.number30_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host30 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host30 tags6).trans Erdos23Certificate90H8Core.number30_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host30 = -3270754242152580821299200000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host30 tags6).trans Erdos23Certificate90H8Core.number30_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host30 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host30 Erdos23Certificate90H8Core.tags30_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host30 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number30_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host30 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host30 Erdos23Certificate90H8Core.tags30_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host30 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number30_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host30 = 6169409802753985164103849672704000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host30 Erdos23Certificate90H8Core.tags30_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host30 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number30_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host30 = 3789096140773352815235741435166720000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host30 Erdos23Certificate90H8Core.tags30_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host30 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number30_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host30 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host30 Erdos23Certificate90H8Core.tags30_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host30 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number30_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host30 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host30 Erdos23Certificate90H8Core.tags30_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host30 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number30_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host30 = -9026670457793489297834681881509888000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host30 Erdos23Certificate90H8Core.tags30_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host30 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number30_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host30 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host30 Erdos23Certificate90H8Core.tags30_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host30 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number30_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host30 = -610276552217033388839937645777100800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host30 Erdos23Certificate90H8Core.tags30_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host30 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number30_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host30 = -133480799304302825335310343307776000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host30 Erdos23Certificate90H8Core.tags30_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host30 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number30_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host30 = -62786686765827350880142253457408000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host30 Erdos23Certificate90H8Core.tags30_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host30 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number30_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host30 = 20967624150391722279168000000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host30 = 2234615015957289745390498830894336000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost30
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host30 = -263482808317420101328008318412800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host30).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked31 : score (matrix 8 0xb) < 0 := by
  have padded : Erdos23Certificate90H8Core.host31 = matrix 8 0xb :=
    Erdos23Certificate90H8.padded_eq 0xb Erdos23Certificate90H8Core.padding31 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host31 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host31 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags31_2, Erdos23Certificate90H8Core.tagOK31_2, Erdos23Certificate90H8Core.tagLabel31_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host31 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags31_3, Erdos23Certificate90H8Core.tagOK31_3, Erdos23Certificate90H8Core.tagLabel31_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host31 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags31_4, Erdos23Certificate90H8Core.tagOK31_4, Erdos23Certificate90H8Core.tagLabel31_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host31 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags31_5, Erdos23Certificate90H8Core.tagOK31_5, Erdos23Certificate90H8Core.tagLabel31_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host31 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags31_6, Erdos23Certificate90H8Core.tagOK31_6, Erdos23Certificate90H8Core.tagLabel31_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host31 = -561008797842745672003584000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host31 tags4 tags5).trans Erdos23Certificate90H8Core.number31_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host31 = 673388065415914168320000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host31 tags5).trans Erdos23Certificate90H8Core.number31_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host31 = -2872431555787503170334720000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host31 tags6).trans Erdos23Certificate90H8Core.number31_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host31 = 2464849502720768278241280000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host31 tags6).trans Erdos23Certificate90H8Core.number31_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host31 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host31 tags6).trans Erdos23Certificate90H8Core.number31_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host31 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host31 tags6).trans Erdos23Certificate90H8Core.number31_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host31 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host31 tags6).trans Erdos23Certificate90H8Core.number31_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host31 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host31 tags6).trans Erdos23Certificate90H8Core.number31_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host31 = -2628740088795898643005440000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host31 tags6).trans Erdos23Certificate90H8Core.number31_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host31 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host31 Erdos23Certificate90H8Core.tags31_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host31 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number31_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host31 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host31 Erdos23Certificate90H8Core.tags31_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host31 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number31_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host31 = 73137506514254958089633143445913600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host31 Erdos23Certificate90H8Core.tags31_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host31 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number31_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host31 = -1038540509279741453009610604393267200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host31 Erdos23Certificate90H8Core.tags31_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host31 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number31_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host31 = 560069466359037506119893483727257600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host31 Erdos23Certificate90H8Core.tags31_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host31 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number31_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host31 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host31 Erdos23Certificate90H8Core.tags31_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host31 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number31_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host31 = 22398893454189596779925639479363461120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host31 Erdos23Certificate90H8Core.tags31_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host31 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number31_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host31 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host31 Erdos23Certificate90H8Core.tags31_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host31 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number31_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host31 = -1653750696661227453067327887103180800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host31 Erdos23Certificate90H8Core.tags31_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host31 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number31_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host31 = 252137101354400219356457984643379200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host31 Erdos23Certificate90H8Core.tags31_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host31 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number31_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host31 = 704493621263113455633724685824819200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host31 Erdos23Certificate90H8Core.tags31_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host31 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number31_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host31 = -21509214460194601658327040000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host31 = 3136454192623016308418542996234560000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost31
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host31 = -263198121616375642550718257057280 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host31).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked32 : score (matrix 8 0x4b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host32 = matrix 8 0x4b :=
    Erdos23Certificate90H8.padded_eq 0x4b Erdos23Certificate90H8Core.padding32 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host32 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host32 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags32_2, Erdos23Certificate90H8Core.tagOK32_2, Erdos23Certificate90H8Core.tagLabel32_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host32 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags32_3, Erdos23Certificate90H8Core.tagOK32_3, Erdos23Certificate90H8Core.tagLabel32_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host32 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags32_4, Erdos23Certificate90H8Core.tagOK32_4, Erdos23Certificate90H8Core.tagLabel32_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host32 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags32_5, Erdos23Certificate90H8Core.tagOK32_5, Erdos23Certificate90H8Core.tagLabel32_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host32 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags32_6, Erdos23Certificate90H8Core.tagOK32_6, Erdos23Certificate90H8Core.tagLabel32_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host32 = 412025165620922316976128000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host32 tags4 tags5).trans Erdos23Certificate90H8Core.number32_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host32 = -38849311466302740480000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host32 tags5).trans Erdos23Certificate90H8Core.number32_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host32 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host32 tags6).trans Erdos23Certificate90H8Core.number32_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host32 = 3409131612834903011696640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host32 tags6).trans Erdos23Certificate90H8Core.number32_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host32 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host32 tags6).trans Erdos23Certificate90H8Core.number32_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host32 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host32 tags6).trans Erdos23Certificate90H8Core.number32_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host32 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host32 tags6).trans Erdos23Certificate90H8Core.number32_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host32 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host32 tags6).trans Erdos23Certificate90H8Core.number32_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host32 = -666287543504350150225920000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host32 tags6).trans Erdos23Certificate90H8Core.number32_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host32 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host32 Erdos23Certificate90H8Core.tags32_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host32 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number32_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host32 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host32 Erdos23Certificate90H8Core.tags32_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host32 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number32_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host32 = 11998350452245709985277539837542400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host32 Erdos23Certificate90H8Core.tags32_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host32 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number32_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host32 = 7763177703266602548019124178001305600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host32 Erdos23Certificate90H8Core.tags32_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host32 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number32_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host32 = 103133844526194848815413311589580800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host32 Erdos23Certificate90H8Core.tags32_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host32 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number32_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host32 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host32 Erdos23Certificate90H8Core.tags32_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host32 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number32_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host32 = 4108370232634047232345737920677478400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host32 Erdos23Certificate90H8Core.tags32_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host32 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number32_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host32 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host32 Erdos23Certificate90H8Core.tags32_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host32 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number32_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host32 = -2173603275845954117174036109207121920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host32 Erdos23Certificate90H8Core.tags32_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host32 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number32_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host32 = 646325298342053197362694689096499200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host32 Erdos23Certificate90H8Core.tags32_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host32 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number32_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host32 = 757478269001077718050428024088166400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host32 Erdos23Certificate90H8Core.tags32_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host32 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number32_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host32 = -22261783081622945918238720000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host32 = 7928619985800526606235472886522790400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost32
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host32 = -262749960979736631759559393758720 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host32).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked33 : score (matrix 8 0x44b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host33 = matrix 8 0x44b :=
    Erdos23Certificate90H8.padded_eq 0x44b Erdos23Certificate90H8Core.padding33 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host33 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host33 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags33_2, Erdos23Certificate90H8Core.tagOK33_2, Erdos23Certificate90H8Core.tagLabel33_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host33 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags33_3, Erdos23Certificate90H8Core.tagOK33_3, Erdos23Certificate90H8Core.tagLabel33_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host33 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags33_4, Erdos23Certificate90H8Core.tagOK33_4, Erdos23Certificate90H8Core.tagLabel33_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host33 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags33_5, Erdos23Certificate90H8Core.tagOK33_5, Erdos23Certificate90H8Core.tagLabel33_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host33 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags33_6, Erdos23Certificate90H8Core.tagOK33_6, Erdos23Certificate90H8Core.tagLabel33_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host33 = 1401016475082349932871680000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host33 tags4 tags5).trans Erdos23Certificate90H8Core.number33_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host33 = -660438294927146588160000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host33 tags5).trans Erdos23Certificate90H8Core.number33_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host33 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host33 tags6).trans Erdos23Certificate90H8Core.number33_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host33 = 496874678113282365388800000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host33 tags6).trans Erdos23Certificate90H8Core.number33_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host33 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host33 tags6).trans Erdos23Certificate90H8Core.number33_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host33 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host33 tags6).trans Erdos23Certificate90H8Core.number33_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host33 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host33 tags6).trans Erdos23Certificate90H8Core.number33_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host33 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host33 tags6).trans Erdos23Certificate90H8Core.number33_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host33 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host33 tags6).trans Erdos23Certificate90H8Core.number33_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host33 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host33 Erdos23Certificate90H8Core.tags33_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host33 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number33_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host33 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host33 Erdos23Certificate90H8Core.tags33_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host33 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number33_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host33 = -188160634181274456170184269266944000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host33 Erdos23Certificate90H8Core.tags33_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host33 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number33_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host33 = 469436032060005016250659053821952000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host33 Erdos23Certificate90H8Core.tags33_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host33 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number33_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host33 = 845672482498791794852561958420480000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host33 Erdos23Certificate90H8Core.tags33_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host33 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number33_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host33 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host33 Erdos23Certificate90H8Core.tags33_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host33 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number33_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host33 = 9920743429453916059003453186480128000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host33 Erdos23Certificate90H8Core.tags33_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host33 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number33_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host33 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host33 Erdos23Certificate90H8Core.tags33_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host33 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number33_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host33 = -2769434467941750481279141904713420800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host33 Erdos23Certificate90H8Core.tags33_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host33 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number33_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host33 = 780906404136095975585576594460672000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host33 Erdos23Certificate90H8Core.tags33_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host33 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number33_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host33 = 22187103440999105258169569280000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host33 Erdos23Certificate90H8Core.tags33_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host33 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number33_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host33 = -23014351703051290178150400000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host33 = 12695286056421444174426746581649856000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost33
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host33 = -262438894577280122079229867276800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host33).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked34 : score (matrix 8 0x844b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host34 = matrix 8 0x844b :=
    Erdos23Certificate90H8.padded_eq 0x844b Erdos23Certificate90H8Core.padding34 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host34 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host34 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags34_2, Erdos23Certificate90H8Core.tagOK34_2, Erdos23Certificate90H8Core.tagLabel34_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host34 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags34_3, Erdos23Certificate90H8Core.tagOK34_3, Erdos23Certificate90H8Core.tagLabel34_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host34 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags34_4, Erdos23Certificate90H8Core.tagOK34_4, Erdos23Certificate90H8Core.tagLabel34_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host34 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags34_5, Erdos23Certificate90H8Core.tagOK34_5, Erdos23Certificate90H8Core.tagLabel34_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host34 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags34_6, Erdos23Certificate90H8Core.tagOK34_6, Erdos23Certificate90H8Core.tagLabel34_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host34 = 1754905413832944397516800000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host34 tags4 tags5).trans Erdos23Certificate90H8Core.number34_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host34 = -1282027278387990435840000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host34 tags5).trans Erdos23Certificate90H8Core.number34_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host34 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host34 tags6).trans Erdos23Certificate90H8Core.number34_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host34 = -2435918818572306513008640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host34 tags6).trans Erdos23Certificate90H8Core.number34_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host34 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host34 tags6).trans Erdos23Certificate90H8Core.number34_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host34 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host34 tags6).trans Erdos23Certificate90H8Core.number34_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host34 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host34 tags6).trans Erdos23Certificate90H8Core.number34_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host34 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host34 tags6).trans Erdos23Certificate90H8Core.number34_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host34 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host34 tags6).trans Erdos23Certificate90H8Core.number34_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host34 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host34 Erdos23Certificate90H8Core.tags34_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host34 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number34_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host34 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host34 Erdos23Certificate90H8Core.tags34_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host34 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number34_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host34 = 61269921372456997530836410662912000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host34 Erdos23Certificate90H8Core.tags34_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host34 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number34_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host34 = 17056361966605457990110784617089024000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host34 Erdos23Certificate90H8Core.tags34_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host34 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number34_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host34 = 335876611259985423116046970503168000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host34 Erdos23Certificate90H8Core.tags34_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host34 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number34_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host34 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host34 Erdos23Certificate90H8Core.tags34_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host34 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number34_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host34 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host34 Erdos23Certificate90H8Core.tags34_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host34 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number34_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host34 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host34 Erdos23Certificate90H8Core.tags34_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host34 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number34_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host34 = -6752353516222890034388006657324236800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host34 Erdos23Certificate90H8Core.tags34_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host34 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number34_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host34 = 445156334120231608909910322230784000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host34 Erdos23Certificate90H8Core.tags34_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host34 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number34_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host34 = 1093797327558299056042976575488000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host34 Erdos23Certificate90H8Core.tags34_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host34 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number34_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host34 = -23766920324479634438062080000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host34 = 14582293323778907215106594126407488000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost34
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host34 = -262569365279489951711233855372800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host34).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
