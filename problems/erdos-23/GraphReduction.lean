import Erdos23Dense
import Erdos23SparseCoin
import Erdos23SmallDegree
import Erdos23ThreeProfiles
import Erdos23FourProfiles
import DegreeFourProfilePairing
import DegreeFourStarLowCross
import DegreeFourStarNinetyOne
import DegreeFourStarShape11
import HighMinimumDegreeCuts
import RootedProfileCut
import Erdos23Residual25D13
import Erdos23Residual25D12
import Erdos23SparseCertificate
import Erdos23Certificate80To84Proof
import Erdos23Certificate85To86CountedIndexedProof
import Erdos23Certificate87To88Proof
import Erdos23Certificate90H8Proof
import Erdos23Certificate103R1H8Proof
import Erdos23Certificate104To104VectorCountedProof
import Erdos23Certificate105To105PreparedCountedProof
import Erdos23Certificate106To111PreparedCountedProof
import Erdos23Certificate112To116Proof
import Erdos23PinnedDegreeElevenProof
import Erdos23PinnedH7D10GroupedChecked
import IndependentDegreeBudget
import IndependentCoreTwelve
import IndependentCoreEleven
import IndependentCore28Edge89
import Erdos23HighPivot91
import Erdos23DegreeNine92
import Erdos23DegreeFiveSingletonBudget
import WeightedSwitchAllFinal
import WeightedSwitchMinFiveFinal
import WeightedSwitchUniformFinal
import CertifiedGraphRows
import PentagonProfiles
import PentagonDeletion
import ClebschTwoDeletion
import CirculantThirteenDeletion
import CirculantNineteenDeletion

/-! Reduce the exact 25-vertex cut bound to the remaining degree and edge ranges. -/

namespace N5Reduction

open Finset SimpleGraph Erdos23Enumeration Erdos23Catalogue
open Erdos23Catalogue.DegreeFourStarCoverage
open scoped Classical

private theorem matrixDegree (G : SimpleGraph V) (u : V) :
    degree (fun i j : V => decide (G.Adj i j)) u = G.degree u := by
  rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]
  simp [Erdos23Enumeration.degree]

private theorem matrixOrderedEdges (G : SimpleGraph V) :
    orderedEdges (fun i j : V => decide (G.Adj i j)) = 2 * G.edgeFinset.card := by
  unfold orderedEdges
  simp_rw [matrixDegree]
  exact G.sum_degrees_eq_twice_card_edges

private theorem matrixNeighbors (G : SimpleGraph V) (v : V) :
    (univ.filter fun x => decide (G.Adj v x) = true) = G.neighborFinset v := by
  ext x
  simp

def inducedOrderedEdges (A : AdjMatrix 25) (U : Finset V) : ℕ :=
  ∑ x ∈ U, ∑ y ∈ U, if A x y then 1 else 0

private theorem matrixInducedOrderedEdges (G : SimpleGraph V) (U : Finset V) :
    inducedOrderedEdges (fun i j => decide (G.Adj i j)) U =
      2 * (G.induce (U : Finset V)).edgeFinset.card := by
  simpa [inducedOrderedEdges, degreeOn, w] using induced_degree_sum G U

private theorem commonNeighborCount (G : SimpleGraph V) (v x : V) :
    (univ.filter (fun y => decide (G.Adj v y) && decide (G.Adj x y))).card =
      degreeOn G (G.neighborFinset v) x := by
  simp [degreeOn, w, G.neighborFinset_eq_filter, Finset.sum_boole, Finset.filter_filter]

private theorem lossBool (G : SimpleGraph V) (c : V → Bool) :
    loss G (fun i => if c i then 1 else 0) univ =
      ∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
  unfold loss total
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  cases hi : c i <;> cases hj : c j <;> simp [mono, w, hi, hj]

/-- The certificate checks each triangle-free residual graph on eleven vertices. -/
theorem cut_of_max_degree_thirteen (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hE : G.edgeFinset.card ≤ 117) (hmax : ∀ x, G.degree x ≤ 13)
    (v : V) (hv : G.degree v = 13) : ∃ c, loss G c univ ≤ 50 :=
  cut_of_verified_residual G ht v (by decide) hv hmax (Nat.zero_le _) hE
    Erdos23Residual25D13.masks11.toList Erdos23Residual25D13.covered11
    Erdos23Residual25D13.verified

/-- The degree-at-least-twelve branch, in the Boolean form used by reduction R3.H2.R2. -/
theorem cut_of_large_max_degree (G : SimpleGraph (Fin 25)) (x : Fin 25)
    (ht : G.CliqueFree 3) (large : 12 ≤ G.degree x) (maximum : ∀ v, G.degree v ≤ G.degree x) :
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ) := by
  suffices ∃ c, loss G c univ ≤ 50 by
    obtain ⟨c, bound⟩ := this
    refine ⟨fun i => decide (c i = 1), ?_⟩
    rw [← lossBool]
    have color : (fun i => if decide (c i = 1) then (1 : Fin 2) else 0) = c := by
      funext i
      have hi : c i = 0 ∨ c i = 1 := by
        have h := (c i).isLt
        have h' : (c i).val = 0 ∨ (c i).val = 1 := by omega
        exact h'.imp Fin.ext Fin.ext
      rcases hi with hi | hi <;> simp [hi]
    rwa [color]
  by_cases dense : 116 ≤ G.edgeFinset.card
  · apply Erdos23Dense.dense_cut_116 G ht dense
    intro highMin
    obtain ⟨c, bound⟩ := Erdos23Catalogue.cut25_of_minDegree_nine G ht highMin
    exact ⟨fun i => if c i then 1 else 0, by rwa [lossBool]⟩
  by_cases fourteen : 14 ≤ G.degree x
  · exact cut_of_degree_ge_fourteen G ht x fourteen
  by_cases thirteen : G.degree x = 13
  · exact cut_of_max_degree_thirteen G ht (by omega)
      (fun v => (maximum v).trans_eq thirteen) x thirteen
  have twelve : G.degree x = 12 := by omega
  exact cut_of_max_degree_twelve G ht (by omega)
    (fun v => (maximum v).trans_eq twelve) x twelve

theorem cutObstruction_of_graph (G : SimpleGraph V) (ht : G.CliqueFree 3)
    {lo hi : ℕ} (hlo : lo ≤ G.edgeFinset.card) (hhi : G.edgeFinset.card ≤ hi)
    (hdeg : ∀ i, G.degree i ≤ 11) (hbad : ∀ c, 50 < loss G c univ) :
    CutObstruction 25 lo hi (fun i j => decide (G.Adj i j)) := by
  let A : AdjMatrix 25 := fun i j => decide (G.Adj i j)
  have ordered : orderedEdges A = 2 * G.edgeFinset.card := matrixOrderedEdges G
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [G.adj_comm i j]
  · intro i
    simp
  · intro i j k hij hjk
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hij hjk ⊢
    exact fun hik => ht {i, j, k} (is3Clique_triple_iff.mpr ⟨hij, hik, hjk⟩)
  · rw [ordered]
    omega
  · rw [ordered]
    omega
  · intro i
    exact (matrixDegree G i).trans_le (hdeg i)
  · intro i j h
    rw [matrixDegree, matrixDegree]
    exact Erdos23Dense.edge_degree_sum_le_19 G ht hbad hdeg (by simpa using h)
  · intro c
    let D : AdjMatrix 25 := fun i j => A i j && (c i == c j)
    have symmetric : Symmetric D := by
      intro i j
      simp only [D, A, G.adj_comm i j]
      cases c i <;> cases c j <;> rfl
    have loopless : Loopless D := by
      intro i
      simp [D, A]
    obtain ⟨q, hq⟩ := even_orderedEdges D symmetric loopless
    have hD : orderedEdges D = loss G (fun i => if c i then 1 else 0) univ := by
      rw [lossBool]
      simp only [orderedEdges, Erdos23Enumeration.degree, D, A, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq]
    have hh := hbad (fun i => if c i then 1 else 0)
    rw [← hD, hq] at hh
    have hz : (∑ i, ∑ j, if c i = c j then adjWeight A 1 i j else 0) = (orderedEdges D : ℤ) := by
      unfold orderedEdges Erdos23Enumeration.degree
      simp only [Nat.cast_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases hac : G.Adj i j <;> by_cases hcolor : c i = c j <;>
        simp [D, A, adjWeight, hac, hcolor]
    rw [hz, hq]
    omega

/-- An induced hexagon and three distinct vertices witnessing its opposite pairs. -/
def HasHexagonWitnesses {n : ℕ} (A : AdjMatrix n) : Prop :=
  ∃ (e : Fin 6 ↪ Fin n) (f : Fin 3 ↪ Fin n),
    (∀ i j, A (e i) (e j) = true ↔ i + 1 = j ∨ j + 1 = i) ∧
    (∀ i j, f i ≠ e j) ∧
    (∀ i j, A (f i) (e j) = true ↔ j.val = i.val ∨ j.val = i.val + 3)

/-- The exact 25-vertex statement, conditional on the middle range for maximum degree at most nine. -/
theorem erdos23_n5_of_remaining_cases
    (residual : ∀ A : AdjMatrix 25, CutObstruction 25 89 102 A →
      orderedEdges A ≠ 180 →
      orderedEdges A ≠ 182 →
      (∀ i, degree A i ≤ 9) →
      (∀ i j, i ≠ j → A i j = false → ∃ k, A i k = true ∧ A j k = true) →
      (∀ i, 3 ≤ degree A i) → (∃ x, degree A x ≤ 8) →
      (orderedEdges A ≤ 200 → ∀ i, 4 ≤ degree A i) →
      (orderedEdges A ≤ 182 → ∀ i, 5 ≤ degree A i) →
      (∀ v, degree A v = 4 → 8 ≤ (univ.filter (fun x =>
        (univ.filter (fun y => A v y && A x y)).card = 1)).card) →
      (∀ v, degree A v = 5 →
        let neighbors := univ.filter (fun x => A v x = true)
        let singletons := (neighborsᶜ.erase v).filter (fun x =>
          (univ.filter (fun y => A v y && A x y)).card = 1)
        302 ≤ orderedEdges A / 2 + 4 * starDegreeMass A v +
          ∑ x ∈ singletons, (degree A x + 2)) →
      (orderedEdges A ≤ 200 → ∀ v, degree A v = 4 →
        120 ≤ orderedEdges A / 2 + ∑ x ∈ univ.filter (fun x => A v x = true), degree A x) →
      (orderedEdges A = 190 → ∀ v, degree A v = 4 →
        27 ≤ ∑ x ∈ univ.filter (fun x => A v x = true), degree A x) →
      (orderedEdges A = 190 → ∀ v, degree A v = 4 → starDegreeMass A v = 29 →
        ¬ (starProfileCount A v 2 = 0 ∧ starProfileCount A v 3 = 1 ∧ starProfileCount A v 4 = 1)) →
      (orderedEdges A = 184 → (∀ i, 7 ≤ degree A i) → ∀ i, degree A i ≤ 8) →
      (∀ S : Finset (Fin 25), (∀ i ∈ S, ∀ j ∈ S, A i j = false) →
        S.card ≤ 11 ∧ (202 ≤ orderedEdges A → S.card ≤ 10)) →
      (∀ S : Finset (Fin 25), S.card = 11 → (∀ i ∈ S, ∀ j ∈ S, A i j = false) →
        178 ≤ orderedEdges A → orderedEdges A ≤ 184 →
        let e := inducedOrderedEdges A Sᶜ / 2
        28 ≤ e ∧ e ≤ 32 ∧ (orderedEdges A = 178 → 29 ≤ e)) →
      HasHexagonWitnesses A → NoPentagonDeletionPair A → Erdos23Clebsch.NoDeletionPair A →
      Erdos23CirculantThirteen.NoDeletion A → Erdos23CirculantThirteen.NoAffordableDeletionPair A →
      (∀ k, orderedEdges A / 2 + 12 * k < 5 * 26 →
        Erdos23Template.NoMapAfter A cycleAdjacent k) →
      (∀ root : Fin 5 ↪ Fin 25,
        (∀ i j, A (root i) (root j) = true ↔ cycleAdjacent i j) →
        let short := univ.filter fun x => (univ.filter fun i => A (root i) x = true).card < 2
        5 * 26 ≤ orderedEdges A / 2 + 3 * ∑ v ∈ short, degree A v / 2) →
      (∀ k, 4 * (orderedEdges A / 2) + 44 * k < 19 * 26 →
        Erdos23Template.NoMapAfter A Erdos23CirculantNineteen.adjacent k) → False)
    (G : SimpleGraph V) (ht : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  suffices ∃ c, loss G c univ ≤ 50 by
    obtain ⟨c, hc⟩ := this
    exact realize G c hc
  obtain ⟨K, hGK, hmax⟩ :=
    @Finite.exists_le_maximal _ _ _ (fun K : SimpleGraph V => K.CliqueFree 3) G ht
  have transfer (c : Col) : loss G c univ ≤ loss K c univ := by
    unfold loss total
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    by_cases h : G.Adj i j
    · simp [mono, w, h, hGK h]
    · simp [mono, w, h]
  suffices ∃ c, loss K c univ ≤ 50 by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, (transfer c).trans hc⟩
  clear transfer hGK ht G
  have ht := hmax.1
  have saturated (x y : V) :=
    Erdos23Catalogue.exists_common_neighbor_of_maximal hmax (x := x) (y := y)
  by_cases high : 116 ≤ K.edgeFinset.card
  · apply Erdos23Dense.dense_cut_116 K ht high
    intro highMin
    obtain ⟨c, hc⟩ := Erdos23Catalogue.cut25_of_minDegree_nine K ht highMin
    exact ⟨fun i => if c i then 1 else 0, by rwa [lossBool]⟩
  by_cases low : K.edgeFinset.card ≤ 60
  · exact Erdos23SparseCoin.sparse_cut_60 K ht low
  by_cases lowMin : ∃ i, K.degree i ≤ 2
  · obtain ⟨i, hi⟩ := lowMin
    exact Erdos23SmallDegree.cut_of_small_degree K ht saturated i hi
  by_cases highMin : ∀ i, 9 ≤ K.degree i
  · obtain ⟨c, hc⟩ := Erdos23Catalogue.cut25_of_minDegree_nine K ht highMin
    exact ⟨fun i => if c i then 1 else 0, by rwa [lossBool]⟩
  by_cases noHexagon : AndrasfaiStructure.NoHexagon K
  · obtain ⟨c, hc⟩ := Erdos23Catalogue.cut25_of_maximal_noHexagon K K le_rfl hmax noHexagon
    exact ⟨fun i => if c i then 1 else 0, by rwa [lossBool]⟩
  by_cases highMax : ∃ i, 14 ≤ K.degree i
  · obtain ⟨i, hi⟩ := highMax
    exact cut_of_degree_ge_fourteen K ht i hi
  by_cases thirteen : ∃ i, K.degree i = 13
  · obtain ⟨v, hv⟩ := thirteen
    apply cut_of_max_degree_thirteen K ht (by omega) _ v hv
    intro i
    have hi : ¬ 14 ≤ K.degree i := fun h => highMax ⟨i, h⟩
    omega
  by_cases twelve : ∃ i, K.degree i = 12
  · obtain ⟨v, hv⟩ := twelve
    apply cut_of_max_degree_twelve K ht (by omega) _ v hv
    intro i
    have h14 : ¬ 14 ≤ K.degree i := fun h => highMax ⟨i, h⟩
    have h13 : K.degree i ≠ 13 := fun h => thirteen ⟨i, h⟩
    omega
  by_contra! bad
  have cap (i : V) : K.degree i ≤ 11 := by
    have h14 : ¬ 14 ≤ K.degree i := fun h => highMax ⟨i, h⟩
    have h13 : K.degree i ≠ 13 := fun h => thirteen ⟨i, h⟩
    have h12 : K.degree i ≠ 12 := fun h => twelve ⟨i, h⟩
    omega
  by_cases small : K.edgeFinset.card ≤ 79
  · apply CheckFlagCertificate61To79.eliminates
    exact cutObstruction_of_graph K ht (by omega) small cap bad
  by_cases lower : K.edgeFinset.card ≤ 84
  · apply Erdos23Certificate80To84.eliminates
    exact cutObstruction_of_graph K ht (by omega) lower cap bad
  by_cases lower' : K.edgeFinset.card ≤ 86
  · apply Erdos23Certificate85To86Counted.eliminates
    exact cutObstruction_of_graph K ht (by omega) lower' cap bad
  by_cases upper : 112 ≤ K.edgeFinset.card
  · apply Erdos23Certificate112To116.eliminates
    exact cutObstruction_of_graph K ht upper (by omega) cap bad
  by_cases upper' : 106 ≤ K.edgeFinset.card
  · apply Erdos23Certificate106To111PreparedCounted.eliminates
    exact cutObstruction_of_graph K ht upper' (by omega) cap bad
  by_cases at105 : 105 ≤ K.edgeFinset.card
  · apply Erdos23Certificate105To105PreparedCounted.eliminates
    exact cutObstruction_of_graph K ht at105 (by omega) cap bad
  by_cases at104 : 104 ≤ K.edgeFinset.card
  · apply Erdos23Certificate104To104VectorCounted.eliminates
    exact cutObstruction_of_graph K ht at104 (by omega) cap bad
  by_cases at103 : 103 ≤ K.edgeFinset.card
  · exact Erdos23Certificate103R1H8.eliminates
      (cutObstruction_of_graph K ht at103 (by omega) cap bad)
  by_cases below89 : K.edgeFinset.card ≤ 88
  · exact Erdos23Certificate87To88.eliminates
      (cutObstruction_of_graph K ht (by omega) below89 cap bad)
  by_cases at90 : K.edgeFinset.card = 90
  · exact Erdos23Certificate90H8.eliminates
      (cutObstruction_of_graph K ht (Nat.le_of_eq at90.symm) (Nat.le_of_eq at90) cap bad)
  by_cases eleven : ∃ v : V, K.degree v = 11
  · obtain ⟨v, hv⟩ := eleven
    have obstruction := cutObstruction_of_graph K ht (lo := 85) (hi := 105)
      (by omega) (by omega) cap bad
    exact Erdos23PinnedDegreeEleven.eliminates v obstruction ((matrixDegree K v).trans hv)
  have obstruction := cutObstruction_of_graph K ht (lo := 89) (hi := 102)
    (by omega) (by omega) cap bad
  by_cases ten : ∃ v : V, K.degree v = 10
  · obtain ⟨v, hv⟩ := ten
    exact Erdos23PinnedH7D10Grouped.eliminates v obstruction ((matrixDegree K v).trans hv)
  have maxDegreeNine (i : V) : K.degree i ≤ 9 := by
    have h11 : K.degree i ≠ 11 := fun hi => eleven ⟨i, hi⟩
    have h10 : K.degree i ≠ 10 := fun hi => ten ⟨i, hi⟩
    have hi := cap i
    omega
  have capNine (i : V) : degree (fun x y => decide (K.Adj x y)) i ≤ 9 :=
    (matrixDegree K i).trans_le (maxDegreeNine i)
  have lossLower (c : Col) : 52 ≤ loss K c univ := by
    obtain ⟨q, hq⟩ := loss_even K c univ
    have strictLoss : 50 < loss K c univ := bad c
    omega
  have minimumDegreeFour (edges : K.edgeFinset.card ≤ 100) (i : V) : 4 ≤ K.degree i := by
    by_contra! low
    have h3 : K.degree i = 3 := by
      have hn : ¬ K.degree i ≤ 2 := fun h => lowMin ⟨i, h⟩
      omega
    obtain ⟨c, hc⟩ := Erdos23ThreeProfiles.cut_of_degree_three K ht saturated edges cap i h3
    exact (bad c).not_ge hc
  have independentCard (S : Finset V) (independent : ∀ i ∈ S, ∀ j ∈ S, ¬ K.Adj i j) :
      S.card ≤ 11 := by
    by_contra! large
    obtain ⟨U, subset, size⟩ := exists_subset_card_eq (show 12 ≤ S.card by omega)
    have ind (i) (hi : i ∈ U) (j) (hj : j ∈ U) := independent i (subset hi) j (subset hj)
    have matrixIndependent (i) (hi : i ∈ U) (j) (hj : j ∈ U) : decide (K.Adj i j) = false := by
      simpa using ind i hi j hj
    have budget := obstruction.independent_degree_budget capNine U matrixIndependent
    rw [matrixOrderedEdges, size] at budget
    exact independentCore_twelve K U size ht ind maxDegreeNine minimumDegreeFour
      lossLower (by omega) (by omega)
  have saturatedMatrix (i j : V) (hn : i ≠ j) (h : decide (K.Adj i j) = false) :
      ∃ k, decide (K.Adj i k) = true ∧ decide (K.Adj j k) = true := by
    simpa using saturated i j hn (by simpa using h)
  have minimumDegreeFive (edges : K.edgeFinset.card ≤ 91) (v : V) : 5 ≤ K.degree v := by
    by_contra! small
    have low := minimumDegreeFour (by omega) v
    exact DegreeFourStarNinetyOne.noObstruction v
      (cutObstruction_of_graph K ht (Nat.zero_le _) edges cap bad)
      ((matrixDegree K v).trans (by omega)) capNine saturatedMatrix
  have degreeNineAt91 (edges : K.edgeFinset.card = 91) : ∃ v, K.degree v = 9 := by
    by_contra! noNine
    have maxEight (i : V) : K.degree i ≤ 8 := by
      have := maxDegreeNine i
      have := noNine i
      omega
    have minFive := minimumDegreeFive edges.le
    by_cases hasFive : ∃ i, K.degree i = 5
    · exact Erdos23SwitchSat.MinFive.minimum_five_maximum_eight_impossible_91
        K ht edges lossLower minFive maxEight saturated hasFive
    · have minSix (i : V) : 6 ≤ K.degree i := by
        have five := minFive i
        have unequal : K.degree i ≠ 5 := fun eq => hasFive ⟨i, eq⟩
        omega
      exact Erdos23SwitchSat.maximum_eight_impossible_91
        K ht edges lossLower minSix maxEight saturated
  by_cases at91 : K.edgeFinset.card = 91
  · have minFive := minimumDegreeFive at91.le
    obtain ⟨v, high, mass⟩ :=
      high_pivot_mass_91 K at91 lossLower minFive maxDegreeNine (degreeNineAt91 at91)
    have star : K.degree v = 8 ∨ K.degree v = 9 := by have := maxDegreeNine v; omega
    exact Erdos23SwitchSat.Uniform.pivot_impossible_91 K ht at91 lossLower
      (fun a => (by decide : 4 ≤ 5).trans (minFive a)) maxDegreeNine saturated v star mass
  have not90 : orderedEdges (fun x y => decide (K.Adj x y)) ≠ 180 := by
    rw [matrixOrderedEdges]
    omega
  have not91 : orderedEdges (fun x y => decide (K.Adj x y)) ≠ 182 := by
    rw [matrixOrderedEdges]
    omega
  apply residual _ obstruction not90 not91 capNine saturatedMatrix
  · intro i
    rw [matrixDegree]
    exact Nat.lt_of_not_ge fun h => lowMin ⟨i, h⟩
  · push Not at highMin
    obtain ⟨i, hi⟩ := highMin
    exact ⟨i, (matrixDegree K i).trans_le (by omega)⟩
  · intro he i
    rw [matrixOrderedEdges] at he
    rw [matrixDegree]
    exact minimumDegreeFour (by omega) i
  · intro edges v
    simp only [matrixOrderedEdges, matrixDegree] at edges ⊢
    exact minimumDegreeFive (by omega) v
  · intro v hv
    simp only [matrixDegree] at hv
    simp only [commonNeighborCount]
    exact Erdos23FourProfiles.eight_singleton_profiles K ht saturated maxDegreeNine v hv
  · intro v hv
    have minimumThree (x : V) : 3 ≤ K.degree x :=
      Nat.lt_of_not_ge fun h => lowMin ⟨x, h⟩
    have budget := degree_five_singleton_budget K ht K.edgeFinset.card rfl (by omega)
      lossLower minimumThree maxDegreeNine saturated v ((matrixDegree K v).symm.trans hv)
    dsimp only at budget ⊢
    simp only [matrixOrderedEdges, starDegreeMass, matrixNeighbors, matrixDegree, commonNeighborCount]
    rw [show 2 * K.edgeFinset.card / 2 = K.edgeFinset.card by omega]
    exact budget
  · intro edges v hv
    rw [matrixOrderedEdges] at edges
    rw [matrixDegree] at hv
    have neighbors : (univ.filter fun x => decide (K.Adj v x) = true) = K.neighborFinset v := by
      ext x
      simp
    simp_rw [matrixDegree, matrixOrderedEdges]
    rw [neighbors]
    by_contra! cross
    change 2 * K.edgeFinset.card / 2 + (∑ x ∈ K.neighborFinset v, K.degree x) < 120 at cross
    have half : 2 * K.edgeFinset.card / 2 = K.edgeFinset.card := by omega
    rw [half] at cross
    obtain ⟨c, hc⟩ := Erdos23Catalogue.DegreeFourProfilePairing.cut_of_degree_four_degree_mass_budget
      K ht v hv (fun x hx missing => saturated v x hx.symm missing)
      (minimumDegreeFour (by omega)) (Nat.le_of_lt_succ cross)
    exact (bad c).not_ge hc
  · intro edges v hv
    rw [matrixOrderedEdges] at edges
    by_contra! low
    exact DegreeFourStarLowCross.lowCrossImpossible v
      (cutObstruction_of_graph K ht (by omega) (by omega) cap bad)
      hv capNine saturatedMatrix (Nat.le_of_lt_succ low)
  · intro edges v hv mass ⟨doubles, triples, quadruples⟩
    rw [matrixOrderedEdges] at edges
    apply DegreeFourStarShape11.impossible
    refine
      { bad := cutObstruction_of_graph K ht (by omega) (by omega) cap bad
        pivot := hv
        cap := capNine
        minimum := fun x => by simpa only [matrixDegree] using minimumDegreeFour (by omega) x
        saturated := saturatedMatrix
        lower := Nat.le_of_eq mass.symm
        upper := Nat.le_of_eq mass
        counts := ?_ }
    intro s c hc
    by_cases small : s ≤ 4
    · interval_cases s
      · change none = some c at hc
        cases hc
      · change none = some c at hc
        cases hc
      · have eq : c = 0 := (Option.some.inj hc).symm
        exact eq ▸ doubles
      · have eq : c = 1 := (Option.some.inj hc).symm
        exact eq ▸ triples
      · have eq : c = 1 := (Option.some.inj hc).symm
        exact eq ▸ quadruples
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, s = t + 5 := ⟨s - 5, by omega⟩
      change none = some c at hc
      cases hc
  · intro edges minimum v
    simp only [matrixOrderedEdges, matrixDegree] at edges minimum ⊢
    by_contra! large
    have nine : K.degree v = 9 := by have := maxDegreeNine v; omega
    exact degree_nine_impossible_of_minimum_seven_92
      K ht (by omega) lossLower minimum maxDegreeNine saturated v nine
  · intro S hs
    have independent (i) (hi : i ∈ S) (j) (hj : j ∈ S) : ¬ K.Adj i j := by
      simpa using hs i hi j hj
    refine ⟨independentCard S independent, ?_⟩
    intro edges
    exact obstruction.independent_card_le_of_degree_budget capNine (by omega) S hs
  · intro S size hs edgeLo edgeHi
    have independent (i) (hi : i ∈ S) (j) (hj : j ∈ S) : ¬ K.Adj i j := by
      simpa using hs i hi j hj
    rw [matrixOrderedEdges] at edgeLo edgeHi
    have maximalSide := maximalSide_of_card_bound K S size independent independentCard
    have bound := independentCore_eleven_bounds K S size ht independent maxDegreeNine
      (minimumDegreeFour (by omega)) lossLower saturated maximalSide (by omega) (by omega)
    dsimp only at bound ⊢
    rw [matrixInducedOrderedEdges]
    refine ⟨by omega, by omega, ?_⟩
    intro edgeCount
    rw [matrixOrderedEdges] at edgeCount
    by_contra! tooSmall
    exact independentCore_28_no_89 K S size ht independent maxDegreeNine
      (minimumDegreeFour (by omega)) lossLower saturated (by omega) (by omega)
  · obtain ⟨e, he⟩ := AndrasfaiStructure.exists_induced_hexagon K ht noHexagon
    obtain ⟨f, hdisjoint, hf⟩ := Erdos23Catalogue.exists_hexagon_opposite_witnesses K hmax e he
    exact ⟨e, f, by simpa using he, hdisjoint, by simpa using hf⟩
  · rintro ⟨x, y, g, hxy, hg⟩
    obtain ⟨c, hc⟩ := Erdos23PentagonTemplate.cut_after_deleting K {x, y}
      (by simp [hxy]; omega) (fun v _ => maxDegreeNine v) g
      (fun u v hu hv ha => by
        simp only [mem_insert, mem_singleton, not_or] at hu hv
        exact hg u v hu.1 hu.2 hv.1 hv.2 (by simpa using ha))
    exact (bad c).not_ge hc
  · rintro ⟨x, y, g, hxy, hg⟩
    obtain ⟨c, hc⟩ := Erdos23Clebsch.cut K (by omega) x y hxy (maxDegreeNine x) (maxDegreeNine y) g
      (fun u v hux huy hvx hvy ha => hg u v hux huy hvx hvy (by simpa using ha))
    exact (bad c).not_ge hc
  · rintro ⟨x, g, hg⟩
    obtain ⟨c, hc⟩ := Erdos23CirculantThirteen.cut K (by omega) x (maxDegreeNine x) g
      (fun u v hu hv ha => hg u v hu hv (by simpa using ha))
    exact (bad c).not_ge hc
  · intro x y different budget
    simp only [matrixOrderedEdges, matrixDegree] at budget
    rintro ⟨g, hom⟩
    obtain ⟨c, hc⟩ := Erdos23CirculantThirteen.cut_after_two K x y different (by omega) g
      (fun u v hux huy hvx hvy ha => hom u v hux huy hvx hvy (by simpa using ha))
    exact (bad c).not_ge hc
  · intro k budget excluded hcard g hom
    rw [matrixOrderedEdges] at budget
    obtain ⟨c, hc⟩ := Erdos23PentagonTemplate.cut_after_deleting K excluded (by omega)
      (fun v _ => maxDegreeNine v) g (fun u v hu hv ha => hom u v hu hv (by simpa using ha))
    exact (bad c).not_ge hc
  · intro root induced short
    by_contra! budget
    obtain ⟨g, hom⟩ := pentagonMap_after_shortProfiles obstruction.symmetric
      obstruction.triangleFree root induced
    have smallerBudget : K.edgeFinset.card + 3 * ∑ v ∈ short, K.degree v / 2 < 5 * 26 := by
      simpa [matrixOrderedEdges, matrixDegree] using budget
    obtain ⟨c, hc⟩ := Erdos23PentagonTemplate.cut_after_deleting_degree_budget K short
      smallerBudget g (fun u v hu hv ha => hom u v hu hv (by simpa using ha))
    exact (bad c).not_ge hc
  · intro k budget excluded hcard g hom
    rw [matrixOrderedEdges] at budget
    obtain ⟨c, hc⟩ := Erdos23CirculantNineteen.cut_after_deleting K excluded (by omega)
      (fun v _ => maxDegreeNine v) g (fun u v hu hv ha => hom u v hu hv (by simpa using ha))
    exact (bad c).not_ge hc

end N5Reduction
