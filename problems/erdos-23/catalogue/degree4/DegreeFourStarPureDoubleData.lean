import DegreeFourStarRowsExec
import DegreeFourStarHostTenData

namespace DegreeFourStarPureDouble
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage Finset DegreeFourStarHostCoverage

structure Facts (A : AdjMatrix 25) (v : Fin 25) : Prop where
  bad : CutObstruction 25 95 95 A
  pivot : degree A v = 4
  cap : ∀ x, degree A x ≤ 9
  saturated : ∀ x y, x ≠ y → A x y = false → ∃ z, A x z = true ∧ A y z = true
  minDegree : ∀ x, 4 ≤ degree A x
  countTwo : starProfileCount A v 2 = 5
  countThree : starProfileCount A v 3 = 0
  countFour : starProfileCount A v 4 = 0

private theorem symmLoop (A : AdjMatrix 25) (v : Fin 25) (h : Facts A v) :
    Symmetric A ∧ Loopless A := ⟨h.bad.symmetric, h.bad.loopless⟩

private theorem pivotGraph (A : AdjMatrix 25) (v : Fin 25) (h : Facts A v) :
    Symmetric A ∧ Loopless A ∧ degree A v = 4 := ⟨h.bad.symmetric, h.bad.loopless, h.pivot⟩

private def paintProfile {k : ℕ} (code : ℕ) (i : Fin k) : Bool := code.testBit i.val

private def packCut {k : ℕ} (fit : k + 2 ≤ 9) (word : ℕ)
    (hd : degree (matrix (k + 1) word) 0 = 4)
    (paint : Erdos23Catalogue.PinnedWeightedRows.Label (k + 1) → Option Bool) : PreparedRow 25 9 Facts :=
  let row := ofCut fit word hd paint (fun _ _ (h : Facts _ _) => h.bad)
  prepareWeighted row rfl word 104 (colorCoeff paint) (fun _ => rfl)

private def packMatching {k : ℕ} (fit : k + 2 ≤ 9) (word : ℕ)
    (hd : degree (matrix (k + 1) word) 0 = 4)
    (paint : Erdos23Catalogue.PinnedWeightedRows.Label (k + 1) → Option Bool)
    (i j : Fin (k + 1)) (ne : i ≠ j) (edge : matrix (k + 1) word i j = true)
    (free_i : paint (.inl i) = none) (free_j : paint (.inl j) = none) : PreparedRow 25 9 Facts :=
  let row := ofMatchingEdge fit word hd paint i j ne edge free_i free_j (fun _ _ (h : Facts _ _) => h.bad)
  prepareWeighted row rfl word 106 (colorCoeff paint) (fun _ => rfl)

private def packDensity {k : ℕ} (fit : k + 2 ≤ 9) (word : ℕ)
    (hd : degree (matrix (k + 1) word) 0 = 4) (upper : Bool) : PreparedRow 25 9 Facts :=
  let row := ofDensity fit word hd upper (fun _ _ (h : Facts _ _) => h.bad)
  prepareWeighted row rfl word (if upper then -190 else 190) (fun _ _ => if upper then -1 else 1) (fun _ => rfl)

private def packRootDegree {k : ℕ} (fit : k + 2 ≤ 9) (word : ℕ)
    (hd : degree (matrix (k + 1) word) 0 = 4) (i : Fin (k + 1)) (upper : Bool) : PreparedRow 25 9 Facts :=
  let sign : ℤ := if upper then -1 else 1
  let limit : ℤ := if upper then -9 else 4
  let row := ofRootDegree fit word hd i sign limit symmLoop (fun A v h x => by
    cases upper <;> dsimp [sign, limit]
    · have hh := h.minDegree x; omega
    · have hh := h.cap x; omega)
  prepareWeighted row rfl word (2 * limit) (endpointCoeff (degreeCoeff i sign)) (fun _ => rfl)

private def packFreeMass {k : ℕ} (fit : k + 2 ≤ 9) (word : ℕ)
    (hd : degree (matrix (k + 1) word) 0 = 4)
    (paint : Erdos23Catalogue.PinnedWeightedRows.Label (k + 1) → Option Bool) : PreparedRow 25 9 Facts :=
  let row := ofFreeMass fit word hd paint (fun _ _ (h : Facts _ _) => h.bad) (fun _ _ h => h.cap)
  prepareWeighted row rfl word 1768 (freeMassCoeff paint) (fun _ => rfl)

private def packShape {k : ℕ} (fit : k + 2 ≤ 9) (word : ℕ)
    (hd : degree (matrix (k + 1) word) 0 = 4) (size : ℕ) (sgn : ℤ)
    (hs : size = 2 ∨ size = 3 ∨ size = 4) (sign : sgn = 1 ∨ sgn = -1) : PreparedRow 25 9 Facts :=
  let limit : ℤ := if size = 2 then 5 * sgn else 0
  let row := ofShape fit (by decide) word hd size sgn limit
    (fun A v (h : Facts A v) => ⟨h.bad.symmetric, h.pivot⟩) (by
      intro A v h
      rcases hs with rfl | rfl | rfl
      · simp [limit, h.countTwo, mul_comm]
      · simp [limit, h.countThree]
      · simp [limit, h.countFour])
  prepareTwo row rfl word _ (fun _ => rfl) (by
    intro B hm
    simp [row, ofShape, ofLocal, Erdos23Catalogue.PinnedLocalSampling.raw, hm])

private def packRootBias {k : ℕ} (fit : k + 2 ≤ 9) (word : ℕ)
    (hd : degree (matrix (k + 1) word) 0 = 4)
    (paint : Erdos23Catalogue.PinnedWeightedRows.Label (k + 1) → Option Bool)
    (fixedOutside : ∀ p, (paint (.inr p)).isSome = true)
    (independent : ∀ i j, paint (.inl i) = none → paint (.inl j) = none →
      matrix (k + 1) word i j = false) : PreparedRow 25 9 Facts :=
  let row := ofRootBias fit (by decide) word hd paint fixedOutside independent
    (fun _ _ (h : Facts _ _) => h.bad) (fun _ _ h => h.cap)
  prepareTwo row rfl word _ (fun _ => rfl) (by
    intro B hm
    simp [row, ofRootBias, ofLocal, Erdos23Catalogue.PinnedLocalSampling.raw, hm])

set_option maxRecDepth 10000
set_option maxHeartbeats 0


private def a0 : PreparedRow 25 9 Facts :=
  packShape (k := 4) (by decide) 75 (by decide +kernel) 2 1 (by decide) (by decide)

private def a1 : PreparedRow 25 9 Facts :=
  packDensity (k := 5) (by decide) 1118 (by decide +kernel) true

private def a2 : PreparedRow 25 9 Facts :=
  packShape (k := 5) (by decide) 1118 (by decide +kernel) 2 1 (by decide) (by decide)

private def a3 : PreparedRow 25 9 Facts :=
  packDensity (k := 6) (by decide) 33955 (by decide +kernel) false

private def a4 : PreparedRow 25 9 Facts :=
  packShape (k := 6) (by decide) 33955 (by decide +kernel) 2 1 (by decide) (by decide)

private def a5 : PreparedRow 25 9 Facts :=
  packDensity (k := 6) (by decide) 33965 (by decide +kernel) false

private def a6 : PreparedRow 25 9 Facts :=
  packShape (k := 6) (by decide) 33965 (by decide +kernel) 2 1 (by decide) (by decide)

private def a7 : PreparedRow 25 9 Facts :=
  packDensity (k := 6) (by decide) 36066 (by decide +kernel) true

private def a8 : PreparedRow 25 9 Facts :=
  packShape (k := 6) (by decide) 36066 (by decide +kernel) 2 1 (by decide) (by decide)

private def a9 : PreparedRow 25 9 Facts :=
  packDensity (k := 6) (by decide) 34227 (by decide +kernel) false

private def a10 : PreparedRow 25 9 Facts :=
  packShape (k := 6) (by decide) 34227 (by decide +kernel) 2 1 (by decide) (by decide)

private def a11 : PreparedRow 25 9 Facts :=
  packDensity (k := 6) (by decide) 34028 (by decide +kernel) true

private def a12 : PreparedRow 25 9 Facts :=
  packShape (k := 6) (by decide) 34028 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a13 : PreparedRow 25 9 Facts :=
  packShape (k := 6) (by decide) 36076 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a14 : PreparedRow 25 9 Facts :=
  packDensity (k := 6) (by decide) 101736 (by decide +kernel) true

private def a15 : PreparedRow 25 9 Facts :=
  packShape (k := 6) (by decide) 101736 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a16 : PreparedRow 25 9 Facts :=
  packDensity (k := 6) (by decide) 36216 (by decide +kernel) true

private def a17 : PreparedRow 25 9 Facts :=
  packDensity (k := 6) (by decide) 101740 (by decide +kernel) true

private def a18 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2131093 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a19 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2132131 (by decide +kernel) true

private def a20 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2132131 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a21 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2132141 (by decide +kernel) false

private def a22 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2132275 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a23 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 6394378 (by decide +kernel) false

private def a24 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 6394378 (by decide +kernel) 2 1 (by decide) (by decide)

private def a25 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2300427 (by decide +kernel) true

private def a26 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2300427 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a27 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2136499 (by decide +kernel) false

private def a28 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2136499 (by decide +kernel) 2 1 (by decide) (by decide)

private def a29 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 6395488 (by decide +kernel) true

private def a30 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 6395488 (by decide +kernel) 2 1 (by decide) (by decide)

private def a31 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2165097 (by decide +kernel) true

private def a32 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2165097 (by decide +kernel) 2 1 (by decide) (by decide)

private def a33 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2334320 (by decide +kernel) false

private def a34 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2334320 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a35 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 6395560 (by decide +kernel) true

private def a36 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 6395560 (by decide +kernel) 2 1 (by decide) (by decide)

private def a37 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2132403 (by decide +kernel) false

private def a38 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2132337 (by decide +kernel) false

private def a39 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2132337 (by decide +kernel) 2 1 (by decide) (by decide)

private def a40 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2201100 (by decide +kernel) false

private def a41 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2201100 (by decide +kernel) 2 1 (by decide) (by decide)

private def a42 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2168333 (by decide +kernel) false

private def a43 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2201172 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a44 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2201256 (by decide +kernel) true

private def a45 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2201256 (by decide +kernel) 2 1 (by decide) (by decide)

private def a46 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2133426 (by decide +kernel) true

private def a47 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2133426 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a48 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2167307 (by decide +kernel) 2 1 (by decide) (by decide)

private def a49 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2136739 (by decide +kernel) false

private def a50 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2136739 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a51 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2202338 (by decide +kernel) true

private def a52 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2202338 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a53 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2168405 (by decide +kernel) false

private def a54 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2168405 (by decide +kernel) 2 1 (by decide) (by decide)

private def a55 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2300499 (by decide +kernel) true

private def a56 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2304779 (by decide +kernel) false

private def a57 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2304779 (by decide +kernel) 2 1 (by decide) (by decide)

private def a58 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2168489 (by decide +kernel) true

private def a59 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2168489 (by decide +kernel) 2 1 (by decide) (by decide)

private def a60 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 6467392 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a61 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 6394466 (by decide +kernel) false

private def a62 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 6463088 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a63 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 6465472 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a64 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 6395564 (by decide +kernel) 2 1 (by decide) (by decide)

private def a65 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 6403908 (by decide +kernel) true

private def a66 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 6467396 (by decide +kernel) true

private def a67 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 6403924 (by decide +kernel) 2 1 (by decide) (by decide)

private def a68 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 6395436 (by decide +kernel) true

private def a69 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 6395436 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a70 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 6463056 (by decide +kernel) true

private def a71 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 6463056 (by decide +kernel) 2 1 (by decide) (by decide)

private def a72 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2334288 (by decide +kernel) false

private def a73 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2334288 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a74 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2200150 (by decide +kernel) true

private def a75 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2200150 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a76 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2201260 (by decide +kernel) true

private def a77 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2198834 (by decide +kernel) false

private def a78 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 2198834 (by decide +kernel) 2 1 (by decide) (by decide)

private def a79 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 6395404 (by decide +kernel) false

private def a80 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 6395404 (by decide +kernel) 2 1 (by decide) (by decide)

private def a81 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 6395492 (by decide +kernel) true

private def a82 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 6395492 (by decide +kernel) 2 (-1) (by decide) (by decide)

private def a83 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 6395476 (by decide +kernel) false

private def a84 : PreparedRow 25 9 Facts :=
  packShape (k := 7) (by decide) 6395476 (by decide +kernel) 2 1 (by decide) (by decide)

private def a85 : PreparedRow 25 9 Facts :=
  packDensity (k := 7) (by decide) 2198962 (by decide +kernel) true

private def a86 : PreparedRow 25 9 Facts :=
  packRootDegree (k := 7) (by decide) 2136499 (by decide +kernel) 6 true

private def a87 : PreparedRow 25 9 Facts :=
  packRootDegree (k := 7) (by decide) 6395560 (by decide +kernel) 1 true

private def a88 : PreparedRow 25 9 Facts :=
  packRootDegree (k := 7) (by decide) 6395560 (by decide +kernel) 2 false

private def a89 : PreparedRow 25 9 Facts :=
  packRootDegree (k := 7) (by decide) 6395560 (by decide +kernel) 3 true

private def a90 : PreparedRow 25 9 Facts :=
  packRootDegree (k := 7) (by decide) 6402826 (by decide +kernel) 4 false

private def a91 : PreparedRow 25 9 Facts :=
  packRootDegree (k := 7) (by decide) 6467392 (by decide +kernel) 3 true

private def a92 : PreparedRow 25 9 Facts :=
  packRootDegree (k := 7) (by decide) 6394466 (by decide +kernel) 1 true

private def a93 : PreparedRow 25 9 Facts :=
  packRootDegree (k := 7) (by decide) 6394466 (by decide +kernel) 2 true

private def a94 : PreparedRow 25 9 Facts :=
  packRootDegree (k := 7) (by decide) 6394466 (by decide +kernel) 3 true

private def a95 : PreparedRow 25 9 Facts :=
  packRootDegree (k := 7) (by decide) 6403924 (by decide +kernel) 1 true

private def a96 : PreparedRow 25 9 Facts :=
  packRootDegree (k := 7) (by decide) 6395436 (by decide +kernel) 1 true

private def a97 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 34028 (by decide +kernel) (colorLabel 21 0 1329331071933855644766559159529243904 0)

private def a98 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 33877 (by decide +kernel) (colorLabel 3 0 22706260315496703522959018402763505664 0)

private def a99 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36076 (by decide +kernel) (colorLabel 116 0 20282719112347111160758568748288 0)

private def a100 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 33965 (by decide +kernel) (colorLabel 3 0 1417600118549480766838060349139189760 0)

private def a101 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36076 (by decide +kernel) (colorLabel 11 0 1417498389279322719240761205104640000 0)

private def a102 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6463088 (by decide +kernel) (colorLabel 23 128 1773775771484831398487198417393029516744368734611710142121115871271190528 0) (by intro p; simp [colorLabel]) (by decide)

private def a103 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2201260 (by decide +kernel) (colorLabel 85 0 26959946767584365219854838140108716628148096516494552944207598716160 6277101735386680763835789443490076019754025868411285798912)

private def a104 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2201260 (by decide +kernel) (colorLabel 85 0 26959946773861466953779994965868404622811346172536389627471091205376 0)

private def a105 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6395476 (by decide +kernel) [(16, (-4578)), (18, 69833), (20, 7274), (32, 4578), (34, (-69833)), (40, (-7274)), (68, 3341), (72, (-3341)), (80, (-3320)), (84, 1588), (96, 3320), (104, (-1588)), (132, 3341), (136, (-3341)), (144, (-3320)), (148, 1588), (160, 3320), (168, (-1588))]

private def a106 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(260, 62357), (272, 6818), (273, (-14769)), (276, (-4519)), (280, (-12502)), (281, (-18164)), (288, 6818), (289, (-14769)), (292, (-4519)), (296, (-12502)), (297, (-18164)), (304, 2322), (305, 6767), (312, 5433), (313, 15945), (320, 6818), (321, (-14769)), (324, (-4519)), (328, (-12502)), (329, (-18164)), (336, 2322), (337, 6767), (344, 5433), (345, 15945), (352, 2322), (353, 6767), (360, 5433), (361, 15945), (1040, (-6016)), (1044, 5674), (1048, (-2306)), (1056, 4207), (1057, (-7004)), (1060, 4376), (1061, 5152), (1064, 2589), (1065, (-3073)), (1072, 1816), (1080, (-6646)), (1088, 4207), (1089, (-7004)), (1092, 4376), (1093, 5152), (1096, 2589), (1097, (-3073)), (1104, 1816), (1112, (-6646)), (1120, 328), (1121, 1872), (1128, 868), (1129, 2981), (1300, (-1168)), (1304, 4040), (1312, 4376), (1313, 5152), (1316, (-2823)), (1320, (-538)), (1321, 1810), (1328, (-3)), (1336, (-8574)), (1344, 4376), (1345, 5152), (1348, (-2823)), (1352, (-538)), (1353, 1810), (1360, (-3)), (1368, (-8574)), (1560, (-698)), (1568, 2589), (1569, (-3073)), (1572, (-538)), (1573, 1810), (1576, 4931), (1584, (-1339)), (1592, (-12876)), (1600, 2589), (1601, (-3073)), (1604, (-538)), (1605, 1810), (1608, 4931), (1616, (-1339)), (1624, (-12876)), (1633, 1692), (1640, (-3131)), (2080, (-6016)), (2084, 5674), (2088, (-2306)), (2096, 1816), (2104, (-6646)), (2112, 4207), (2113, (-7004)), (2116, 4376), (2117, 5152), (2120, 2589), (2121, (-3073)), (2128, 328), (2129, 1872), (2136, 868), (2137, 2981), (2144, 1816), (2152, (-6646)), (2340, (-1168)), (2344, 4040), (2352, (-3)), (2360, (-8574)), (2368, 4376), (2369, 5152), (2372, (-2823)), (2376, (-538)), (2377, 1810), (2400, (-3)), (2408, (-8574)), (2600, (-698)), (2608, (-1339)), (2616, (-12876)), (2624, 2589), (2625, (-3073)), (2628, (-538)), (2629, 1810), (2632, 4931), (2641, 1692), (2648, (-3131)), (2656, (-1339)), (2664, (-12876)), (3128, 2298), (3136, 328), (3137, 1872), (3145, 1692), (3152, 286), (3160, 376), (3168, 286), (3176, 376), (3640, 690), (3648, 868), (3649, 2981), (3656, (-3131)), (3664, 376), (3672, 301), (3680, 376), (3688, 301), (4160, (-6016)), (4164, 5674), (4168, (-2306)), (4176, 1816), (4184, (-6646)), (4192, 1816), (4200, (-6646)), (4420, (-1168)), (4424, 4040), (4432, (-3)), (4440, (-8574)), (4448, (-3)), (4456, (-8574)), (4680, (-698)), (4688, (-1339)), (4696, (-12876)), (4704, (-1339)), (4712, (-12876)), (5208, 2298), (5216, 286), (5224, 376), (5720, 690), (5728, 376), (5736, 301), (6248, 2298), (6760, 690)]

private def a107 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, (-9715)), (8, (-3377)), (10, (-12759)), (12, 27552), (18, (-8449)), (32, (-52443)), (40, (-917)), (50, 12866), (72, (-6607)), (76, 26182), (96, (-27036)), (104, (-690)), (112, (-6722)), (128, 4506), (130, (-5155)), (132, 9634), (146, 15823), (148, 39127), (160, 478), (176, (-1235)), (192, 1536), (196, (-6924)), (212, 33116), (224, (-2085)), (240, (-37476))]

private def a108 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6463056 (by decide +kernel) [(20, (-18843)), (22, 15050), (32, 38626), (40, (-23848)), (48, (-2852)), (64, (-1478)), (66, 49468), (72, (-3876)), (104, (-15035)), (128, (-10197)), (132, 5869), (140, (-32341)), (160, 339), (168, 90), (192, 66), (200, (-58947))]

private def a109 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2300499 (by decide +kernel) [(2, (-69359)), (12, (-648)), (18, (-4)), (20, (-607)), (48, 37657), (80, 37657), (112, 48301), (130, (-4316)), (160, 194), (168, 597), (192, 194), (200, 597), (224, 4), (232, 8)]

private def a110 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1118 (by decide +kernel) [(520, 33071), (536, (-13396)), (544, 5963), (545, (-1913)), (548, 3435), (549, 6577), (552, (-22342)), (560, (-3543)), (561, (-30882)), (576, 5963), (577, (-1913)), (580, 3435), (581, 6577), (584, (-22342)), (592, (-3543)), (593, (-30882)), (1040, (-33071)), (1048, 13396), (1056, (-5963)), (1057, 1913), (1060, (-3435)), (1061, (-6577)), (1064, 3543), (1065, 30882), (1072, 22342), (1088, (-5963)), (1089, 1913), (1092, (-3435)), (1093, (-6577)), (1096, 3543), (1097, 30882), (1104, 22342), (1576, (-2749)), (1584, 2749), (1608, (-2749)), (1616, 2749), (2088, 3697), (2096, (-3697)), (2120, 338), (2121, (-2830)), (2128, (-338)), (2129, 2830), (2344, 10952), (2352, (-10952)), (2376, 4554), (2377, (-11294)), (2384, (-4554)), (2385, 11294), (2600, (-1529)), (2624, 338), (2625, (-2830)), (2628, 4554), (2629, (-11294)), (2632, 2778), (3120, 1529), (3136, (-338)), (3137, 2830), (3140, (-4554)), (3141, 11294), (3152, (-2778)), (4168, 3697), (4176, (-3697)), (4424, 10952), (4432, (-10952)), (4680, (-1529)), (5200, 1529)]

private def a111 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168405 (by decide +kernel) [(16, 31223), (18, 51061), (20, 24660), (32, (-31223)), (34, (-51061)), (40, (-24660)), (80, (-261)), (84, 27009), (96, 261), (104, (-27009)), (132, 4044), (136, (-4044)), (196, 7995), (200, (-7995))]

private def a112 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2202338 (by decide +kernel) [(4, 954), (6, 6836), (16, (-50107)), (20, (-24420)), (48, 26523), (64, (-2609)), (68, 2209), (72, 859), (80, 60127), (96, 319), (104, 5163), (112, (-39950)), (128, (-2752)), (130, 6337), (136, (-19011)), (138, 14980), (144, (-10890)), (160, (-1026)), (168, (-10141)), (176, (-5954))]

private def a113 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1118 (by decide +kernel) [(544, 1050), (545, 4115), (548, (-668)), (549, (-4262)), (552, (-14466)), (560, 1215), (561, (-5092)), (576, (-1050)), (577, (-4115)), (580, 668), (581, 4262), (584, 14466), (592, (-1215)), (593, 5092), (1056, 1050), (1057, 4115), (1060, (-668)), (1061, (-4262)), (1064, 1215), (1065, (-5092)), (1072, (-14466)), (1088, (-1050)), (1089, (-4115)), (1092, 668), (1093, 4262), (1096, (-1215)), (1097, 5092), (1104, 14466), (1569, 2814), (1572, 5323), (1573, 5957), (1576, 2414), (1584, 2414), (1601, (-2814)), (1604, (-5323)), (1605, (-5957)), (1608, (-2414)), (1616, (-2414)), (2080, 159), (2084, 148), (2088, (-2150)), (2096, (-2150)), (2116, (-743)), (2117, (-5053)), (2120, (-282)), (2121, (-4706)), (2128, (-282)), (2129, (-4706)), (2340, (-39999)), (2344, 31387), (2352, 31387), (2368, 743), (2369, 5053), (2376, 10093), (2377, 14871), (2384, 10093), (2385, 14871), (2600, 2048), (2608, 8096), (2624, 282), (2625, 4706), (2628, (-10093)), (2629, (-14871)), (3120, 2048), (3136, 282), (3137, 4706), (3140, (-10093)), (3141, (-14871)), (4160, (-159)), (4164, (-148)), (4168, 2150), (4176, 2150), (4420, 39999), (4424, (-31387)), (4432, (-31387)), (4680, (-2048)), (4688, (-8096)), (5200, (-2048))]

private def a114 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 33955 (by decide +kernel) (colorLabel 120 0 79228164082237584223928057940 0)

private def a115 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 33955 (by decide +kernel) (colorLabel 121 0 1549526502552380638292 0)

private def a116 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36076 (by decide +kernel) (colorLabel 90 0 83098379024923949819805003981783296 0)

private def a117 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 33965 (by decide +kernel) (colorLabel 53 0 101729271386250264474102504883460 0)

private def a118 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2168405 (by decide +kernel) (colorLabel 205 2 1773748817707193122751344704037378681088351714180014297188159028051902468 0) (by intro p; simp [colorLabel]) (by decide)

private def a119 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2300499 (by decide +kernel) (colorLabel 20 130 1773775771484831398582979390215008374025540101646389453891113804655235072 0) (by intro p; simp [colorLabel]) (by decide)

private def a120 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2165097 (by decide +kernel) (colorLabel 120 128 452312875648525447626148932587540332531188847281564446690726101097403122756 0) (by intro p; simp [colorLabel]) (by decide)

private def a121 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2132337 (by decide +kernel) (colorLabel 25 0 1774180170683758996681436268590597488055614392460106065132286883666067520 0)

private def a122 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2201172 (by decide +kernel) (colorLabel 13 0 6928712877189592581600972745639665007742500893677189226324506150436864 0)

private def a123 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2201260 (by decide +kernel) (colorLabel 179 0 1773748811538264681475168475411714275382671042851817023807060615018579200 0)

private def a124 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2201260 (by decide +kernel) (colorLabel 50 129 1766874031720159497613474988442219582375223344302728892986228481892287744 0) 0 7 (by decide) (by decide) (by decide) (by decide)

private def a125 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2201256 (by decide +kernel) (colorLabel 73 0 1766874031718546282562146457419791609991606908883646695617202636328009728 0)

private def a126 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2136739 (by decide +kernel) (colorLabel 6 0 1773775777660796470809109952088658163959922223668068714315235418102038528 0)

private def a127 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, 27855), (12, 6886), (16, 5349), (18, 1268), (20, 4879), (48, 3441), (50, 53340), (64, (-3919)), (68, 13477), (72, 2224), (76, 23895), (80, (-3490)), (96, (-1309)), (104, (-68816)), (112, 11360), (128, (-3141)), (130, (-6858)), (132, 4549), (136, (-1899)), (140, 16146), (162, 891), (168, (-6794)), (192, (-979)), (200, (-1326)), (224, 851), (232, (-14898))]

private def a128 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(260, 48651), (272, (-26449)), (273, (-18890)), (276, 6102), (280, (-21273)), (281, (-5045)), (288, (-26449)), (289, (-18890)), (292, 6102), (296, (-21273)), (297, (-5045)), (304, (-854)), (305, 927), (312, 2732), (313, 5729), (320, (-26449)), (321, (-18890)), (324, 6102), (328, (-21273)), (329, (-5045)), (336, (-854)), (337, 927), (344, 2732), (345, 5729), (352, (-854)), (353, 927), (360, 2732), (361, 5729), (1040, 3977), (1044, 695), (1048, 5273), (1056, 4540), (1057, 4379), (1060, (-745)), (1061, (-1405)), (1064, 1787), (1065, 15879), (1072, 1555), (1080, 1843), (1088, 4540), (1089, 4379), (1092, (-745)), (1093, (-1405)), (1096, 1787), (1097, 15879), (1104, 1555), (1112, 1843), (1120, 251), (1121, (-699)), (1128, 2), (1129, (-3617)), (1300, (-3945)), (1304, 5301), (1312, (-745)), (1313, (-1405)), (1316, (-5649)), (1320, (-787)), (1321, (-7052)), (1328, (-193)), (1336, (-12)), (1344, (-745)), (1345, (-1405)), (1348, (-5649)), (1352, (-787)), (1353, (-7052)), (1360, (-193)), (1368, (-12)), (1560, 2415), (1568, 1787), (1569, 15879), (1572, (-787)), (1573, (-7052)), (1576, 2608), (1584, 2972), (1592, 3067), (1600, 1787), (1601, 15879), (1604, (-787)), (1605, (-7052)), (1608, 2608), (1616, 2972), (1624, 3067), (1632, 743), (1633, 6597), (1640, (-1405)), (2080, 3977), (2084, 695), (2088, 5273), (2096, 1555), (2104, 1843), (2112, 4540), (2113, 4379), (2116, (-745)), (2117, (-1405)), (2120, 1787), (2121, 15879), (2128, 251), (2129, (-699)), (2136, 2), (2137, (-3617)), (2144, 1555), (2152, 1843), (2340, (-3945)), (2344, 5301), (2352, (-193)), (2360, (-12)), (2368, (-745)), (2369, (-1405)), (2372, (-5649)), (2376, (-787)), (2377, (-7052)), (2400, (-193)), (2408, (-12)), (2600, 2415), (2608, 2972), (2616, 3067), (2624, 1787), (2625, 15879), (2628, (-787)), (2629, (-7052)), (2632, 2608), (2640, 743), (2641, 6597), (2648, (-1405)), (2656, 2972), (2664, 3067), (3128, (-1812)), (3136, 251), (3137, (-699)), (3144, 743), (3145, 6597), (3152, (-168)), (3160, 955), (3168, (-168)), (3176, 955), (3640, (-1027)), (3648, 2), (3649, (-3617)), (3656, (-1405)), (3664, 955), (3672, 5321), (3680, 955), (3688, 5321), (4160, 3977), (4164, 695), (4168, 5273), (4176, 1555), (4184, 1843), (4192, 1555), (4200, 1843), (4420, (-3945)), (4424, 5301), (4432, (-193)), (4440, (-12)), (4448, (-193)), (4456, (-12)), (4680, 2415), (4688, 2972), (4696, 3067), (4704, 2972), (4712, 3067), (5208, (-1812)), (5216, (-168)), (5224, 955), (5720, (-1027)), (5728, 955), (5736, 5321), (6248, (-1812)), (6760, (-1027))]

private def a129 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(2, (-9083)), (6, (-12880)), (16, 8405), (18, 2782), (24, (-41330)), (48, (-22872)), (56, 10107), (64, 4261), (66, 2348), (68, 385), (70, 6651), (72, 28972), (80, 7449), (88, 7315), (100, (-22153)), (104, (-7949)), (112, (-12326)), (120, 21367), (128, 4261), (130, 2348), (132, 385), (134, 6651), (136, 28972), (144, 7449), (152, 7315), (164, (-22153)), (168, (-7949)), (176, (-12326)), (184, 21367), (196, 6102), (200, 6758), (228, 53843), (232, (-30))]

private def a130 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201260 (by decide +kernel) [(8, 7318), (10, (-2802)), (32, (-13974)), (34, (-11297)), (40, 9348), (42, (-14237)), (48, (-1966)), (64, (-42712)), (68, 6982), (72, 8742), (80, (-2901)), (84, 742), (96, (-3038)), (112, 13392), (128, (-4418)), (130, (-53058)), (132, 8425), (136, 9177), (138, 2870), (144, 12978), (148, 62723), (160, 3228), (162, (-410)), (176, 7964)]

private def a131 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, 157), (8, (-385)), (10, 13977), (12, 15544), (18, 3699), (32, (-6571)), (40, 494), (50, 22006), (72, 22135), (76, 53362), (96, 3921), (104, 4445), (112, (-21049)), (128, 545), (130, 9511), (132, (-7251)), (144, 1756), (146, 12981), (148, 959), (160, (-338)), (176, (-1408)), (192, 8295), (196, 6107), (208, (-3950)), (212, (-60822)), (224, 21392), (240, (-24682))]

private def a132 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 4) (by decide) 75 (by decide +kernel) [(136, (-14954)), (137, (-25547)), (140, (-4384)), (144, 21608), (145, 36915), (148, 6336), (152, 1249), (153, 7182), (160, (-6654)), (161, (-11368)), (164, (-1951)), (168, (-4054)), (169, (-23322)), (176, 2806), (177, 16140), (268, (-4384)), (272, (-6654)), (273, (-11368)), (276, (-4054)), (277, (-23322)), (280, (-1951)), (288, 21608), (289, 36915), (292, 1249), (293, 7182), (296, 6336), (304, 2806), (305, 16140), (396, (-1886)), (400, 2806), (401, 16140), (404, (-2567)), (408, 8337), (416, 2806), (417, 16140), (420, 8337), (424, (-2567)), (532, 6336), (536, (-1951)), (544, (-14954)), (545, (-25547)), (548, 1249), (549, 7182), (552, (-4054)), (553, (-23322)), (560, (-4384)), (660, 2726), (664, (-5769)), (672, (-4054)), (673, (-23322)), (676, (-5769)), (688, (-2567)), (792, (-839)), (800, 1249), (801, 7182), (808, (-5769)), (816, 8337), (1060, (-1951)), (1064, 6336), (1072, (-4384)), (1188, (-839)), (1192, (-5769)), (1200, 8337), (1320, 2726), (1328, (-2567)), (1584, (-1886))]

private def a133 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2202338 (by decide +kernel) [(4, (-5579)), (6, (-58312)), (16, (-902)), (20, (-18227)), (48, 20727), (64, 5118), (68, (-760)), (72, 6560), (80, 3661), (96, 5701), (104, (-20530)), (112, 16939), (128, 21986), (130, (-3916)), (136, 15979), (138, 3279), (144, 34885), (160, 20124), (168, 49556), (176, (-11802))]

private def a134 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201260 (by decide +kernel) [(8, (-8200)), (10, (-304)), (32, (-4010)), (34, 12782), (40, 5162), (42, 42298), (48, 5616), (64, (-8895)), (68, (-5642)), (72, (-12253)), (80, 51093), (84, 4243), (96, 580), (112, 27867), (128, (-628)), (130, (-6742)), (132, (-48757)), (136, (-1410)), (138, 15422), (144, (-10575)), (148, 6976), (160, (-16959)), (162, (-33555)), (176, 1551)]

private def a135 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2136739 (by decide +kernel) [(2, (-17862)), (4, (-17862)), (6, (-65543)), (10, (-22246)), (20, (-22246)), (64, (-1836)), (66, (-9339)), (68, (-9339)), (72, 13566), (74, 4331), (80, 13566), (84, 4331), (96, (-596)), (104, 26966), (112, 26966), (128, (-1836)), (130, (-9339)), (132, (-9339)), (136, 13566), (138, 4331), (144, 13566), (148, 4331), (160, (-596)), (168, 26966), (176, 26966)]

private def a136 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1118 (by decide +kernel) [(544, 9948), (545, 1841), (548, 6810), (549, 5240), (552, (-228)), (560, 4074), (561, 23085), (576, (-9948)), (577, (-1841)), (580, (-6810)), (581, (-5240)), (584, 228), (592, (-4074)), (593, (-23085)), (1056, 9948), (1057, 1841), (1060, 6810), (1061, 5240), (1064, 4074), (1065, 23085), (1072, (-228)), (1088, (-9948)), (1089, (-1841)), (1092, (-6810)), (1093, (-5240)), (1096, (-4074)), (1097, (-23085)), (1104, 228), (1569, 608), (1572, (-1189)), (1573, 4469), (1576, 3849), (1584, 3849), (1601, (-608)), (1604, 1189), (1605, (-4469)), (1608, (-3849)), (1616, (-3849)), (2080, (-6852)), (2084, 43059), (2088, (-4937)), (2096, (-4937)), (2116, 3750), (2117, (-3776)), (2120, 6615), (2121, (-863)), (2128, 6615), (2129, (-863)), (2340, 20357), (2344, 17097), (2352, 17097), (2368, (-3750)), (2369, 3776), (2376, (-922)), (2377, (-14544)), (2384, (-922)), (2385, (-14544)), (2600, (-1327)), (2608, (-1657)), (2624, (-6615)), (2625, 863), (2628, 922), (2629, 14544), (3120, (-1327)), (3136, (-6615)), (3137, 863), (3140, 922), (3141, 14544), (4160, 6852), (4164, (-43059)), (4168, 4937), (4176, 4937), (4420, (-20357)), (4424, (-17097)), (4432, (-17097)), (4680, 1327), (4688, 1657), (5200, 1327)]

private def a137 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 33955 (by decide +kernel) (colorLabel 42 0 1417498389588809001815389692736045072 0)

private def a138 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36066 (by decide +kernel) (colorLabel 120 0 19344362644839926745595984 0)

private def a139 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36066 (by decide +kernel) (colorLabel 52 0 20282719113822850686655332876352 0)

private def a140 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36066 (by decide +kernel) (colorLabel 90 0 1346878763037646430516731183184 0)

private def a141 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36066 (by decide +kernel) (colorLabel 52 0 1329248278504029714201237789322772544 0)

private def a142 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36066 (by decide +kernel) (colorLabel 120 0 5193564509136605389219332254335056 0)

private def a143 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36216 (by decide +kernel) (colorLabel 71 0 1334440575362544102909673688778473728 0)

private def a144 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36066 (by decide +kernel) (colorLabel 52 0 20282719113527774839070017978432 0)

private def a145 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36216 (by decide +kernel) (colorLabel 71 0 1329248278504009256834399118739702016 0)

private def a146 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2133426 (by decide +kernel) (colorLabel 216 32 454087055713485432104117175728734637603252682788168890405797012266167566400 0) (by intro p; simp [colorLabel]) (by decide)

private def a147 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6463056 (by decide +kernel) (colorLabel 151 32 1773775771483224460442939426782883479587898808686835589589674887276920832 0) (by intro p; simp [colorLabel]) (by decide)

private def a148 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6463088 (by decide +kernel) (colorLabel 232 16 1773775771483218183340828434159030641355376222050309648888221999905898496 0) (by intro p; simp [colorLabel]) (by decide)

private def a149 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2132337 (by decide +kernel) (colorLabel 236 0 452312848584911892930741147203757732715450304811597823222659364524812206084 1766847064778409437990240508967611189888094931226116083826403713363214336)

private def a150 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2201172 (by decide +kernel) (colorLabel 40 65 6901753366002652319116555999408836746449034346236021329699940557127680 0) 0 6 (by decide) (by decide) (by decide) (by decide)

private def a151 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2132131 (by decide +kernel) (colorLabel 11 0 454086597499710709556495351412035653344235683027722874943197276562636406800 1606938044258990275541962092341162602522202993782792835301376)

private def a152 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2201256 (by decide +kernel) (colorLabel 135 0 1766847071362015774015988229916609042867993343700111025240566176845660416 0)

private def a153 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201256 (by decide +kernel) [(8, (-21311)), (10, 4084), (34, 469), (40, (-14447)), (42, 973), (48, 41750), (64, 17527), (68, (-1303)), (72, 3503), (80, 21000), (84, 3774), (96, 3518), (112, 34352), (128, (-1406)), (130, 29710), (132, (-47)), (134, (-63784)), (136, 10188), (138, 8332), (144, 5121), (148, 12953), (160, (-78)), (162, 16524), (176, 3744)]

private def a154 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168489 (by decide +kernel) [(2, (-14783)), (6, (-36890)), (8, (-15501)), (10, 11355), (32, 9653), (34, (-201)), (40, 20908), (48, 22136), (72, 10094), (96, (-23689)), (104, 23769), (112, (-44140)), (128, 1368), (132, (-1097)), (136, (-246)), (144, 4971), (148, 1374), (192, (-361)), (196, (-14470)), (200, (-10558)), (208, (-489)), (212, 59192)]

private def a155 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 4) (by decide) 75 (by decide +kernel) [(132, 35347), (136, (-24446)), (137, (-22329)), (140, (-1340)), (144, (-24446)), (145, (-22329)), (148, (-1340)), (152, (-188)), (153, (-6762)), (160, (-24446)), (161, (-22329)), (164, (-1340)), (168, (-188)), (169, (-6762)), (176, (-188)), (177, (-6761)), (264, (-11782)), (268, (-10710)), (272, 24446), (273, 22329), (276, (-1394)), (277, (-4710)), (280, 6025), (288, 24446), (289, 22329), (292, (-1394)), (293, (-4710)), (296, 6025), (304, 2977), (305, 16181), (396, (-2497)), (400, (-1394)), (401, (-4710)), (404, (-2876)), (408, 2138), (416, (-1394)), (417, (-4710)), (420, (-2876)), (424, 2138), (528, (-11782)), (532, (-10710)), (536, 6025), (544, 24446), (545, 22329), (548, (-1394)), (549, (-4710)), (552, 2977), (553, 16181), (560, 6025), (660, (-2497)), (664, 2138), (672, (-1394)), (673, (-4710)), (676, (-2876)), (688, 2138), (792, 2497), (800, 2977), (801, 16181), (808, (-1401)), (816, (-1401)), (1056, (-11782)), (1060, (-10710)), (1064, 6025), (1072, 6025), (1188, (-2497)), (1192, 2138), (1200, 2138), (1320, 2497), (1328, (-1401)), (1584, 2497)]

private def a156 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6463056 (by decide +kernel) [(16, (-1483)), (18, (-3290)), (20, (-15495)), (22, 7300), (32, (-64288)), (40, (-8015)), (48, (-13243)), (64, 9595), (66, 24228), (72, (-14196)), (96, 59436), (104, (-756)), (128, (-7062)), (132, (-7093)), (136, (-293)), (140, 28137), (160, (-774)), (168, (-1732)), (192, 9), (200, 3416)]

private def a157 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6395476 (by decide +kernel) [(64, 44361), (68, (-16989)), (72, (-16989)), (76, 44704), (80, 2334), (84, 14925), (96, 2334), (104, 14925), (128, (-44361)), (132, 16989), (136, 16989), (140, (-44704)), (144, (-2334)), (148, (-14925)), (160, (-2334)), (168, (-14925))]

private def a158 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 33965 (by decide +kernel) (colorLabel 25 0 88372122453866309641446864789176324 0)

private def a159 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36216 (by decide +kernel) (colorLabel 83 0 1329249625073287284654416913340825856 0)

private def a160 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36216 (by decide +kernel) (colorLabel 45 0 5192297174070461739772666548912128 0)

private def a161 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36216 (by decide +kernel) (colorLabel 9 0 1334421639528259547863957233190895616 0)

private def a162 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2300499 (by decide +kernel) (colorLabel 132 2 1773775771483218183436609405486946342333388742690723909621309640509755392 0) (by intro p; simp [colorLabel]) (by decide)

private def a163 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6465472 (by decide +kernel) (colorLabel 15 240 1766874025136433896750911497805568136918130884123239247895351154817695744 0) (by intro p; simp [colorLabel]) (by decide)

private def a164 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2200150 (by decide +kernel) (colorLabel 171 0 1766847071771885409023705725246956793220517145596182114971001111170056208 0)

private def a165 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2201256 (by decide +kernel) (colorLabel 212 0 1773775771484825121385093270441464591402879663653037479641154295705896192 0)

private def a166 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2132131 (by decide +kernel) (colorLabel 4 3 482356581895311514408759970701867041924658410092455217134189278597323162624 0) 0 1 (by decide) (by decide) (by decide) (by decide)

private def a167 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2201100 (by decide +kernel) (colorLabel 85 0 1766847064778384330064080386980813779723413763450914937629298250682991872 0)

private def a168 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201260 (by decide +kernel) [(8, 45909), (10, (-9060)), (32, (-503)), (34, (-57869)), (40, (-11553)), (42, (-14182)), (48, 30935), (64, (-35420)), (68, 11199), (72, 13066), (80, (-7393)), (84, (-8819)), (96, (-1915)), (112, 17397), (128, 640), (130, (-19758)), (132, (-14801)), (136, (-3977)), (138, (-11145)), (144, (-3271)), (148, 17734), (160, 30), (162, 8119), (176, (-6254))]

private def a169 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, 3124), (12, (-28166)), (16, 3649), (18, 5826), (20, (-9959)), (48, (-1134)), (50, (-34715)), (64, 60853), (68, 15728), (72, 2041), (76, (-4290)), (80, 13051), (96, 11577), (104, 15602), (112, (-25002)), (128, 6228), (130, 13234), (132, (-12264)), (136, (-6175)), (140, (-15771)), (160, (-66)), (162, 2812), (168, (-41683)), (192, (-10428)), (200, 10914), (224, (-5816)), (232, (-6324))]

private def a170 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2198834 (by decide +kernel) [(4, (-4003)), (6, (-67508)), (32, (-9856)), (36, 21849), (40, 8326), (48, (-11569)), (56, 310), (64, (-9856)), (68, 21849), (72, 8326), (80, (-11569)), (88, 310), (96, (-5367)), (104, (-358)), (112, (-5901)), (120, 4709), (128, 40322), (130, 594), (136, 39754), (144, 75), (146, 23726), (152, 1206), (160, 26), (168, 122), (176, 1004), (184, (-2467)), (192, 26), (200, 122), (208, 1004), (216, (-2467))]

private def a171 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201260 (by decide +kernel) [(8, (-7362)), (10, 25188), (32, (-6550)), (34, 210), (40, 4806), (42, (-9382)), (48, (-13608)), (64, 2289), (68, (-25731)), (72, (-11302)), (80, (-958)), (84, (-75505)), (96, (-2107)), (112, 20976), (128, 2085), (130, 13649), (132, 10340), (136, 5643), (138, (-5099)), (144, 5222), (148, 39383), (160, 20), (162, 6520), (176, (-7378))]

private def a172 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201256 (by decide +kernel) [(8, (-40609)), (10, 2727), (34, (-23887)), (40, (-11616)), (42, 32627), (48, 46834), (64, (-10683)), (68, (-37438)), (72, 29095), (80, 2935), (84, 24968), (96, (-18428)), (112, 5915), (128, 4421), (130, (-1302)), (132, (-219)), (134, 19406), (136, 618), (138, 9789), (144, (-15040)), (148, (-13245)), (160, (-86)), (162, (-1380)), (176, 10659)]

private def a173 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, 3144), (8, 7481), (10, 15895), (12, 1839), (18, 19608), (32, 4291), (34, 11228), (40, (-712)), (50, (-50569)), (72, (-32259)), (76, 6296), (96, (-11615)), (104, 42537), (112, (-30879)), (128, (-15234)), (130, 85), (132, 44944), (144, (-146)), (146, (-10124)), (148, (-2278)), (160, (-70)), (176, 119), (192, (-3491)), (196, 8036), (208, (-1426)), (212, (-50)), (224, (-2825)), (240, (-12914))]

private def a174 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1118 (by decide +kernel) [(520, 20680), (528, (-21308)), (529, (-38951)), (536, 5918), (544, (-5370)), (545, (-11446)), (548, 11498), (549, 19229), (552, 3916), (560, 5083), (561, 1051), (576, (-5370)), (577, (-11446)), (580, 11498), (581, 19229), (584, 3916), (592, 5083), (593, 1051), (1040, 20680), (1048, 5918), (1056, (-5370)), (1057, (-11446)), (1060, 11498), (1061, 19229), (1064, 5083), (1065, 1051), (1072, 3916), (1088, (-5370)), (1089, (-11446)), (1092, 11498), (1093, 19229), (1096, 5083), (1097, 1051), (1104, 3916), (1568, 5848), (1569, (-14272)), (1572, (-13839)), (1573, (-739)), (1576, (-958)), (1584, (-958)), (1600, 5848), (1601, (-14272)), (1604, (-13839)), (1605, (-739)), (1608, (-958)), (1616, (-958)), (2080, 4191), (2084, 1171), (2088, (-3135)), (2096, (-3135)), (2112, 29), (2113, (-1077)), (2116, 6035), (2117, 15827), (2120, 786), (2121, (-359)), (2128, 786), (2129, (-359)), (2340, (-12162)), (2344, (-461)), (2352, (-461)), (2368, 6035), (2369, 15827), (2372, (-49166)), (2376, (-76)), (2377, 3531), (2384, (-76)), (2385, 3531), (2600, 916), (2608, 369), (2624, 786), (2625, (-359)), (2628, (-76)), (2629, 3531), (2632, 622), (3120, 916), (3136, 786), (3137, (-359)), (3140, (-76)), (3141, 3531), (3152, 622), (4160, 4191), (4164, 1171), (4168, (-3135)), (4176, (-3135)), (4420, (-12162)), (4424, (-461)), (4432, (-461)), (4680, 916), (4688, 369), (5200, 916)]

private def a175 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2133426 (by decide +kernel) [(4, 30669), (6, 26058), (32, (-2764)), (36, (-62215)), (40, (-281)), (48, (-281)), (56, 59388), (64, 4864), (66, 5633), (68, 520), (70, 9979), (72, (-4861)), (80, (-4861)), (88, (-8678)), (96, (-2342)), (104, 713), (112, 713), (120, (-11610)), (128, 4864), (130, 5633), (132, 520), (134, 9979), (136, (-4861)), (144, (-4861)), (152, (-8678)), (160, (-2342)), (168, 713), (176, 713), (184, (-11610)), (192, 36), (194, 2244), (200, (-241)), (208, (-241)), (216, (-11474))]

private def a176 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2136739 (by decide +kernel) [(2, (-36104)), (4, 36104), (10, 56515), (20, (-56515)), (66, 212), (68, (-212)), (72, (-2890)), (74, (-15067)), (80, 2890), (84, 15067), (104, 3985), (112, (-3985)), (130, 212), (132, (-212)), (136, (-2890)), (138, (-15067)), (144, 2890), (148, 15067), (168, 3985), (176, (-3985))]

private def a177 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2136739 (by decide +kernel) [(2, 45908), (4, 45908), (6, 25939), (10, (-8941)), (20, (-8941)), (64, 1204), (66, (-6709)), (68, (-6709)), (72, 11621), (74, 3488), (80, 11621), (84, 3488), (96, 721), (104, (-32324)), (112, (-32324)), (128, 1204), (130, (-6709)), (132, (-6709)), (136, 11621), (138, 3488), (144, 11621), (148, 3488), (160, 721), (168, (-32324)), (176, (-32324))]

private def a178 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132131 (by decide +kernel) [(64, (-40199)), (66, 3615), (68, 6773), (72, 23970), (74, 4800), (80, 13109), (84, 10514), (88, 2594), (96, 13109), (100, 10514), (104, 2594), (112, (-5843)), (116, (-21899)), (120, (-40442)), (128, 40199), (130, (-3615)), (132, (-6773)), (136, (-23970)), (138, (-4800)), (144, (-13109)), (148, (-10514)), (152, (-2594)), (160, (-13109)), (164, (-10514)), (168, (-2594)), (176, 5843), (180, 21899), (184, 40442)]

private def a179 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6463088 (by decide +kernel) [(16, 397), (18, (-39453)), (20, (-39453)), (22, 12812), (32, (-1739)), (40, (-45459)), (48, 66571), (64, (-2493)), (66, 661), (72, 10147), (96, (-998)), (104, (-285)), (128, (-2493)), (132, 661), (136, 10147), (160, (-998)), (168, (-285)), (192, (-29)), (200, 1)]

private def a180 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 33965 (by decide +kernel) (colorLabel 117 0 23685619396157819061508 0)

private def a181 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36066 (by decide +kernel) (colorLabel 70 0 1334440575362544084467433214696292352 0)

private def a182 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36066 (by decide +kernel) (colorLabel 70 0 1417517404328472766607873378682470400 0)

private def a183 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36066 (by decide +kernel) (colorLabel 70 0 1334440575362544084467433283416817664 0)

private def a184 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 33965 (by decide +kernel) (colorLabel 57 0 1663810779611878963496064385028 0)

private def a185 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 33955 (by decide +kernel) (colorLabel 89 0 83164613768787110738172310345220180 0)

private def a186 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6395488 (by decide +kernel) (colorLabel 7 48 1773775778066950061399788772927422920285201965351983285556050794014310400 0) (by intro p; simp [colorLabel]) (by decide)

private def a187 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6395488 (by decide +kernel) (colorLabel 200 48 1773775778065236412721433574083019640431937275224268465797796259257712640 0) (by intro p; simp [colorLabel]) (by decide)

private def a188 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2300427 (by decide +kernel) (colorLabel 105 2 1773748811538157970841447875045294034485419753680063902510219006173265988 0) (by intro p; simp [colorLabel]) (by decide)

private def a189 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2201260 (by decide +kernel) (colorLabel 120 0 6928712877183315385582654207072239674345236620722575115054911525487616 0)

private def a190 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2201260 (by decide +kernel) (colorLabel 120 0 6928706295165086100758485587195509444943216689779112580735458131051520 6582024506386559555300640566018825227597359564889763917428948992)

private def a191 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2200150 (by decide +kernel) (colorLabel 19 0 6928713314276740524639501077186286543371853830711269822621314032078848 0)

private def a192 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201256 (by decide +kernel) [(8, 20073), (10, 66755), (34, (-19908)), (40, (-455)), (42, 859), (48, 19439), (64, (-3894)), (68, 10140), (72, 2586), (80, 3332), (84, 9062), (96, (-4846)), (112, 346), (128, (-17119)), (130, (-89)), (132, (-21)), (134, (-57723)), (136, 4064), (138, (-2039)), (144, (-16752)), (148, 13525), (160, 7), (162, 3837), (176, 439)]

private def a193 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201172 (by decide +kernel) [(16, (-23213)), (18, (-35219)), (20, (-10999)), (32, (-23213)), (34, (-35219)), (40, (-10999)), (48, 15113), (50, (-8457)), (64, 16056), (68, 8320), (72, 8320), (76, 44133), (80, 6112), (84, 1512), (96, 6112), (104, 1512), (128, 17435), (130, 15896), (132, 4326), (136, 4326), (140, (-11504)), (144, 474), (146, (-4318)), (148, 23672), (160, 474), (162, (-4318)), (168, 23672), (192, 4943), (196, 10312), (200, 10312), (204, 36802)]

private def a194 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(2, (-21599)), (6, 1583), (16, 3539), (18, (-23326)), (24, 24744), (48, 33472), (56, (-33283)), (64, 29096), (66, 10764), (68, 16888), (70, 1745), (72, 3325), (80, (-572)), (88, 3841), (100, (-17852)), (104, 21932), (112, 2474), (120, 19613), (128, 29096), (130, 10764), (132, 16888), (134, 1745), (136, 3325), (144, (-572)), (152, 3841), (164, (-17852)), (168, 21932), (176, 2474), (184, 19613), (192, 5508), (196, 2477), (200, (-13360)), (224, 356), (228, (-31045)), (232, (-4522))]

private def a195 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, (-8847)), (12, 837), (16, 20946), (18, 29039), (20, (-9372)), (48, 18444), (50, (-16834)), (64, 38844), (68, (-39324)), (72, 16264), (76, 18622), (80, 68), (96, (-35735)), (104, (-29091)), (112, (-10208)), (128, (-1270)), (130, 555), (132, (-21159)), (136, 8723), (140, (-14996)), (160, 1789), (162, 24603), (168, 11143), (192, 5271), (200, 4248), (224, (-4877)), (232, (-21924))]

private def a196 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201260 (by decide +kernel) [(8, (-22428)), (10, 20494), (32, (-21036)), (34, 16301), (40, 14777), (42, (-2499)), (48, (-12044)), (64, (-49010)), (68, 10212), (72, 4375), (80, 3982), (84, (-29470)), (96, (-6668)), (112, (-2308)), (128, 3152), (130, 41067), (132, (-13946)), (136, 14951), (138, 28052), (144, (-22459)), (148, 23599), (160, 151), (162, (-4954)), (176, (-23499))]

private def a197 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201100 (by decide +kernel) [(8, 8629), (10, 9238), (12, 9238), (32, 47207), (34, (-865)), (42, 663), (50, (-15211)), (64, 47207), (68, (-865)), (76, 663), (84, (-15211)), (96, 2346), (112, (-52510)), (128, 11105), (130, (-9192)), (132, (-9192)), (136, 4131), (138, (-13832)), (140, (-13832)), (146, (-26151)), (148, (-26151)), (160, 1886), (162, (-41)), (176, 1), (178, 1270), (192, 1886), (196, (-41)), (208, 1), (212, 1270)]

private def a198 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201172 (by decide +kernel) [(16, (-25627)), (18, 21833), (20, (-26817)), (32, (-25627)), (34, 21833), (40, (-26817)), (48, (-20146)), (50, (-7369)), (64, (-29559)), (68, (-11551)), (72, (-11551)), (76, 12741), (80, (-4120)), (84, (-3237)), (96, (-4120)), (104, (-3237)), (128, 20851), (130, 51505), (132, (-10526)), (136, (-10526)), (140, 17581), (144, 131), (146, 18893), (148, (-6593)), (160, 131), (162, 18893), (168, (-6593)), (192, 3459), (196, (-1182)), (200, (-1182)), (204, (-6562))]

private def a199 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(272, (-23147)), (273, 3960), (276, 2387), (280, 12353), (281, 45276), (288, 17927), (289, (-3067)), (292, (-1848)), (296, (-9567)), (297, (-35066)), (304, 4139), (305, (-813)), (312, (-370)), (313, 429), (320, 5220), (321, (-893)), (324, (-538)), (328, (-2786)), (329, (-10210)), (336, 14216), (337, (-2791)), (344, (-1270)), (345, 1472), (352, (-18355)), (353, 3604), (360, 1640), (361, (-1901)), (1040, (-111)), (1044, (-13031)), (1048, (-6494)), (1056, 1673), (1057, (-1660)), (1060, 3045), (1061, (-2782)), (1064, (-10919)), (1065, 14052), (1072, 3460), (1080, (-189)), (1088, 5746), (1089, (-5701)), (1092, 2196), (1093, 3252), (1096, (-14899)), (1097, 2098), (1104, 4211), (1112, (-4157)), (1120, 1969), (1121, 572), (1128, 6290), (1129, 8596), (1300, (-1453)), (1304, (-10639)), (1312, (-2977)), (1313, 6553), (1316, 1956), (1320, (-838)), (1321, (-4005)), (1328, 3954), (1336, 1666), (1344, (-1962)), (1345, 9699), (1348, 6719), (1352, (-2027)), (1353, (-5351)), (1360, 4082), (1368, 2941), (1560, (-1076)), (1568, 5555), (1569, (-19597)), (1572, (-217)), (1573, 2121), (1576, (-3904)), (1584, 2369), (1592, (-3957)), (1600, (-3521)), (1601, (-21142)), (1604, (-1598)), (1605, (-1120)), (1608, (-13408)), (1616, (-1412)), (1624, (-5985)), (1632, (-57)), (1633, 8300), (1640, 4949), (2080, 86), (2084, 10092), (2088, 5030), (2096, (-2133)), (2104, (-2746)), (2112, (-7419)), (2113, 7361), (2116, (-1083)), (2117, (-6917)), (2120, 14440), (2121, 7089), (2128, (-1525)), (2129, (-443)), (2136, (-4872)), (2137, (-6657)), (2144, (-3809)), (2152, 6111), (2340, 1125), (2344, 8239), (2352, (-2969)), (2360, (-360)), (2368, 780), (2369, (-9805)), (2372, (-8676)), (2376, 2437), (2377, 5125), (2400, (-3255)), (2408, (-3208)), (2600, 833), (2608, (-4591)), (2616, 1586), (2624, 9344), (2625, 17499), (2628, 2244), (2629, 3230), (2632, 17312), (2640, 44), (2641, (-6429)), (2648, (-3833)), (2656, 3849), (2664, 6113), (3120, 467), (3128, 733), (3136, (-444)), (3137, (-129)), (3144, 13), (3145, (-1872)), (3152, 495), (3160, (-420)), (3168, (-383)), (3176, 1087), (3640, 1862), (3648, (-1419)), (3649, (-1938)), (3656, (-1116)), (3664, 625), (3672, (-882)), (3680, (-1246)), (3688, 683), (4160, 25), (4164, 2939), (4168, 1465), (4176, 349), (4184, (-5923)), (4192, (-2079)), (4200, 6902), (4420, 328), (4424, 2399), (4432, (-699)), (4440, 1543), (4448, (-1113)), (4456, (-2581)), (4680, 243), (4688, (-6219)), (4696, (-2157)), (4704, 6003), (4712, 4399), (5200, 1605), (5208, 2518), (5216, (-112)), (5224, 1666), (5720, 6397), (5728, (-1712)), (5736, 199), (6240, (-2073)), (6248, (-3251)), (6760, (-8259))]

private def a200 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2198834 (by decide +kernel) [(4, (-6906)), (6, 2436), (32, (-15183)), (36, (-2389)), (40, (-22789)), (48, (-2695)), (56, (-2569)), (64, (-15183)), (68, (-2389)), (72, (-22789)), (80, (-2695)), (88, (-2569)), (96, (-11814)), (104, 8533), (112, 6936), (120, 18173), (128, (-2831)), (130, (-48873)), (136, (-14525)), (144, 42), (146, 66051), (152, 2810), (160, (-276)), (168, (-9210)), (176, 3251), (184, (-17997)), (192, (-276)), (200, (-9210)), (208, 3251), (216, (-17997))]

private def a201 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201100 (by decide +kernel) [(10, (-17376)), (12, 17376), (32, 32972), (34, 9036), (42, 10804), (50, (-4986)), (64, (-32972)), (68, (-9036)), (76, (-10804)), (84, 4986), (130, (-56688)), (132, 56688), (138, (-4511)), (140, 4511), (146, 6913), (148, (-6913)), (160, 2251), (162, (-1832)), (176, 59), (178, (-9881)), (192, (-2251)), (196, 1832), (208, (-59)), (212, 9881)]

private def a202 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168489 (by decide +kernel) [(2, 8053), (6, (-52357)), (8, 30303), (10, (-29360)), (32, 7110), (34, 447), (40, (-3893)), (48, 9103), (72, (-29004)), (96, 30520), (104, 9510), (112, 42638), (128, 1458), (132, 11238), (136, (-1097)), (144, (-1236)), (148, 3058), (192, 183), (196, 33915), (200, 6776), (208, 707), (212, (-15701))]

private def a203 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36066 (by decide +kernel) (colorLabel 94 0 21629288366412615693358338146320 0)

private def a204 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33955 (by decide +kernel) [(32, 7416), (34, 5542), (36, 5542), (38, 4384), (40, (-40649)), (42, (-22598)), (48, (-40649)), (52, (-22598)), (56, 23202), (64, (-7416)), (66, (-5542)), (68, (-5542)), (70, (-4384)), (72, 40649), (74, 22598), (80, 40649), (84, 22598), (88, (-23202))]

private def a205 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33955 (by decide +kernel) [(32, (-13163)), (34, 753), (36, 753), (38, 6699), (40, 45054), (42, 14822), (48, 45054), (52, 14822), (56, (-16780)), (64, 13163), (66, (-753)), (68, (-753)), (70, (-6699)), (72, (-45054)), (74, (-14822)), (80, (-45054)), (84, (-14822)), (88, 16780)]

private def a206 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33955 (by decide +kernel) [(32, 3735), (34, (-3020)), (36, (-3020)), (38, 8043), (40, 40516), (42, 26806), (48, 40516), (52, 26806), (56, (-13525)), (64, (-3735)), (66, 3020), (68, 3020), (70, (-8043)), (72, (-40516)), (74, (-26806)), (80, (-40516)), (84, (-26806)), (88, 13525)]

private def a207 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33955 (by decide +kernel) [(32, 2570), (34, 1676), (36, 1676), (38, 8056), (40, 42750), (42, 24153), (48, 42750), (52, 24153), (56, (-10049)), (64, (-2570)), (66, (-1676)), (68, (-1676)), (70, (-8056)), (72, (-42750)), (74, (-24153)), (80, (-42750)), (84, (-24153)), (88, 10049)]

private def a208 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33955 (by decide +kernel) [(32, 6431), (34, (-199)), (36, (-199)), (38, (-8179)), (40, 41519), (42, 26085), (48, 41519), (52, 26085), (56, (-9119)), (64, (-6431)), (66, 199), (68, 199), (70, 8179), (72, (-41519)), (74, (-26085)), (80, (-41519)), (84, (-26085)), (88, 9119)]

private def a209 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33965 (by decide +kernel) [(32, 27906), (34, (-10266)), (36, (-33027)), (40, 1937), (42, 1293), (48, (-39373)), (52, 35192), (56, (-15198)), (64, (-27906)), (66, 10266), (68, 33027), (72, (-1937)), (74, (-1293)), (80, 39373), (84, (-35192)), (88, 15198)]

private def a210 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33965 (by decide +kernel) [(32, 6375), (34, 11363), (36, 37427), (40, (-35318)), (42, (-3491)), (48, 41048), (52, (-18156)), (56, 12461), (64, (-6375)), (66, (-11363)), (68, (-37427)), (72, 35318), (74, 3491), (80, (-41048)), (84, 18156), (88, (-12461))]

private def a211 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33955 (by decide +kernel) [(32, (-39381)), (34, 4999), (36, 4999), (38, 5177), (40, 35475), (42, (-3894)), (48, 35475), (52, (-3894)), (56, (-28725)), (64, 39381), (66, (-4999)), (68, (-4999)), (70, (-5177)), (72, (-35475)), (74, 3894), (80, (-35475)), (84, 3894), (88, 28725)]

private def a212 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33877 (by decide +kernel) [(16, (-5101)), (18, 4297), (20, 25797), (24, 25797), (28, (-21195)), (32, 7089), (34, (-5972)), (36, (-35851)), (40, (-35851)), (44, 29455), (48, (-3775)), (50, (-2756)), (52, (-7693)), (56, (-7693)), (60, 8675), (64, (-1988)), (66, 1675), (68, 10054), (72, 10054), (76, (-8260)), (80, 13461), (82, 9828), (84, 27434), (88, 27434), (92, (-30936)), (96, (-9686)), (98, (-7072)), (100, (-19740)), (104, (-19740)), (108, 22260)]

private def a213 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2165097 (by decide +kernel) (colorLabel 229 8 1606962564561788660451355554960531420094106391775782489097476 0) (by intro p; simp [colorLabel]) (by decide)

private def a214 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2300499 (by decide +kernel) (colorLabel 233 16 6277101736850055665464780748359932566470413963645311844436 0) (by intro p; simp [colorLabel]) (by decide)

private def a215 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6462984 (by decide +kernel) (colorLabel 132 40 1773775771484831398487196955534487365583963158916756311051329923775988736 0) (by intro p; simp [colorLabel]) (by decide)

private def a216 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2201172 (by decide +kernel) (colorLabel 3 0 6901752954519801780778375192218553245408612756854356267556557435240448 0)

private def a217 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2168333 (by decide +kernel) (colorLabel 50 129 6928712901293663534326779880188535420489343150669588895649120926045184 0) 0 7 (by decide) (by decide) (by decide) (by decide)

private def a218 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2132131 (by decide +kernel) (colorLabel 1 0 454086597499710414532714160926644306833757587301340028588210650819180102720 0)

private def a219 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2201256 (by decide +kernel) (colorLabel 134 9 26966528691657122510799540641042481533960801792484460629022426005504 0) 0 3 (by decide) (by decide) (by decide) (by decide)

private def a220 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2132141 (by decide +kernel) (colorLabel 245 0 26960359675336421670864680661555059263888112834744764545278591108356 0)

private def a221 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2132131 (by decide +kernel) (colorLabel 248 5 431365729219916067311322045524147717899074421188427371933871618655316 0) 0 2 (by decide) (by decide) (by decide) (by decide)

private def a222 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2167307 (by decide +kernel) (colorLabel 14 0 1773775778066950061880196054653570471312879209280779598682342241561755648 0)

private def a223 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2202338 (by decide +kernel) (colorLabel 206 0 411382416528193474466719312612225790297041814130301624592171024 0)

private def a224 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6395488 (by decide +kernel) (colorLabel 38 16 1773775778066950061495568282350796419172530513224639138556890986328358912 0) (by intro p; simp [colorLabel]) (by decide)

private def a225 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2198834 (by decide +kernel) (colorLabel 121 0 7333105493471251125886276397690268515343870357899474904444420449370176 0)

private def a226 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 6395492 (by decide +kernel) (colorLabel 50 0 1766874031308783358282051045002470967615027355952339594722182123327848448 0)

private def a227 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2133426 (by decide +kernel) (colorLabel 248 0 452312848583266488806951951222607224633535081091172962309116898660990320720 0)

private def a228 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2168489 (by decide +kernel) (colorLabel 73 0 26966528685380020773951737728556179660700610058616239485133464273984 0)

private def a229 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201172 (by decide +kernel) [(16, 1564), (18, 14632), (20, (-9697)), (32, 1564), (34, 14632), (40, (-9697)), (48, (-15199)), (50, 20351), (64, 34727), (68, (-6899)), (72, (-6899)), (76, 43718), (80, (-13485)), (84, (-24180)), (96, (-13485)), (104, (-24180)), (128, (-16802)), (130, 33083), (132, 9898), (136, 9898), (140, (-42893)), (144, (-227)), (146, (-4179)), (148, (-14018)), (160, (-227)), (162, (-4179)), (168, (-14018)), (192, 1935), (196, (-7233)), (200, (-7233)), (204, 6266)]

private def a230 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, 57171), (8, 4305), (10, (-27028)), (12, (-42947)), (18, (-1012)), (32, (-77)), (34, (-8616)), (40, (-1394)), (50, (-9631)), (72, (-13572)), (76, 15578), (96, (-11175)), (104, (-14251)), (112, 39862), (128, 8409), (130, (-649)), (132, (-33831)), (144, 38), (146, (-9969)), (148, (-1070)), (160, 26), (176, (-1763)), (192, 1625), (196, (-158)), (208, 2487), (212, (-16907)), (224, 2932), (240, (-1263))]

private def a231 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(2, 22880), (6, (-36011)), (16, 5234), (18, 4510), (24, 25333), (48, (-4626)), (56, (-49421)), (64, 13887), (66, 2757), (68, 13449), (70, 23012), (72, (-14621)), (80, (-2866)), (88, 17244), (100, 3021), (104, (-3314)), (112, 798), (120, 6611), (128, 13887), (130, 2757), (132, 13449), (134, 23012), (136, (-14621)), (144, (-2866)), (152, 17244), (164, 3021), (168, (-3314)), (176, 798), (184, 6611), (192, 4233), (196, 12772), (200, (-6594)), (224, (-14)), (228, (-42265)), (232, 5117)]

private def a232 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201100 (by decide +kernel) [(10, 17809), (12, (-17809)), (32, (-31648)), (34, (-7825)), (42, 1932), (50, 32360), (64, 31648), (68, 7825), (76, (-1932)), (84, (-32360)), (130, 23126), (132, (-23126)), (138, 23774), (140, (-23774)), (146, (-11774)), (148, 11774), (160, (-236)), (162, (-361)), (176, 3), (178, (-36474)), (192, 236), (196, 361), (208, (-3)), (212, 36474)]

private def a233 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132131 (by decide +kernel) [(2, (-39815)), (4, 17678), (6, (-11871)), (10, 6603), (20, (-24621)), (36, (-24621)), (52, 13886), (64, (-11340)), (66, (-13415)), (68, (-2564)), (72, (-2384)), (74, 27465), (80, 19100), (84, (-2967)), (88, 8414), (96, 19100), (100, (-2967)), (104, 8414), (112, 3175), (116, 20640), (120, 4618), (128, (-11340)), (130, (-13415)), (132, (-2564)), (136, (-2384)), (138, 27465), (144, 19100), (148, (-2967)), (152, 8414), (160, 19100), (164, (-2967)), (168, 8414), (176, 3175), (180, 20640), (184, 4618), (192, 858), (208, 4285), (216, 1931), (224, 4285), (232, 1931), (240, 328), (248, (-40308))]

private def a234 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(260, (-13760)), (272, 25630), (273, (-1165)), (276, (-8516)), (280, 1739), (281, (-23976)), (288, 25630), (289, (-1165)), (292, (-8516)), (296, 1739), (297, (-23976)), (304, 3915), (305, (-4762)), (312, (-8148)), (313, 17635), (320, 25630), (321, (-1165)), (324, (-8516)), (328, 1739), (329, (-23976)), (336, 3915), (337, (-4762)), (344, (-8148)), (345, 17635), (352, 3915), (353, (-4762)), (360, (-8148)), (361, 17635), (1040, 3261), (1044, 16753), (1048, (-4951)), (1056, 11496), (1057, 2211), (1060, (-6072)), (1061, (-3320)), (1064, 1363), (1065, 270), (1072, 4694), (1080, (-11015)), (1088, 11496), (1089, 2211), (1092, (-6072)), (1093, (-3320)), (1096, 1363), (1097, 270), (1104, 4694), (1112, (-11015)), (1120, (-1888)), (1121, 1373), (1128, (-415)), (1129, (-1091)), (1300, (-3089)), (1304, 7971), (1312, (-6072)), (1313, (-3320)), (1316, (-1919)), (1320, (-622)), (1321, 8015), (1328, 1969), (1336, 1403), (1344, (-6072)), (1345, (-3320)), (1348, (-1919)), (1352, (-622)), (1353, 8015), (1360, 1969), (1368, 1403), (1560, 9053), (1568, 1363), (1569, 270), (1572, (-622)), (1573, 8015), (1576, (-17031)), (1584, (-1269)), (1592, (-4347)), (1600, 1363), (1601, 270), (1604, (-622)), (1605, 8015), (1608, (-17031)), (1616, (-1269)), (1624, (-4347)), (1632, (-39)), (1633, 3740), (1640, (-4986)), (2080, 3261), (2084, 16753), (2088, (-4951)), (2096, 4694), (2104, (-11015)), (2112, 11496), (2113, 2211), (2116, (-6072)), (2117, (-3320)), (2120, 1363), (2121, 270), (2128, (-1888)), (2129, 1373), (2136, (-415)), (2137, (-1091)), (2144, 4694), (2152, (-11015)), (2340, (-3089)), (2344, 7971), (2352, 1969), (2360, 1403), (2368, (-6072)), (2369, (-3320)), (2372, (-1919)), (2376, (-622)), (2377, 8015), (2400, 1969), (2408, 1403), (2600, 9053), (2608, (-1269)), (2616, (-4347)), (2624, 1363), (2625, 270), (2628, (-622)), (2629, 8015), (2632, (-17031)), (2640, (-39)), (2641, 3740), (2648, (-4986)), (2656, (-1269)), (2664, (-4347)), (3120, 27), (3128, 3563), (3136, (-1888)), (3137, 1373), (3144, (-39)), (3145, 3740), (3152, 676), (3160, (-1039)), (3168, 676), (3176, (-1039)), (3640, 2695), (3648, (-415)), (3649, (-1091)), (3656, (-4986)), (3664, (-1039)), (3672, (-2816)), (3680, (-1039)), (3688, (-2816)), (4160, 3261), (4164, 16753), (4168, (-4951)), (4176, 4694), (4184, (-11015)), (4192, 4694), (4200, (-11015)), (4420, (-3089)), (4424, 7971), (4432, 1969), (4440, 1403), (4448, 1969), (4456, 1403), (4680, 9053), (4688, (-1269)), (4696, (-4347)), (4704, (-1269)), (4712, (-4347)), (5200, 27), (5208, 3563), (5216, 676), (5224, (-1039)), (5720, 2695), (5728, (-1039)), (5736, (-2816)), (6240, 27), (6248, 3563), (6760, 2695)]

private def a235 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2198834 (by decide +kernel) [(4, (-6804)), (6, (-15555)), (32, 8339), (36, (-9876)), (40, 7240), (48, 44954), (56, 9539), (64, 8339), (68, (-9876)), (72, 7240), (80, 44954), (88, 9539), (96, 11935), (104, 2622), (112, 3566), (120, (-24738)), (128, 7723), (130, 16851), (136, (-49456)), (144, (-134)), (146, (-29227)), (152, (-1139)), (160, (-22)), (168, (-2373)), (176, 1845), (184, 17491), (192, (-22)), (200, (-2373)), (208, 1845), (216, 17491)]

private def a236 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201256 (by decide +kernel) [(8, (-13635)), (10, (-4746)), (34, 13816), (40, (-10144)), (42, 28523), (48, 45343), (64, (-4176)), (68, (-31959)), (72, 21312), (80, 9045), (84, (-11499)), (96, 25496), (112, (-22152)), (128, 4665), (130, 3052), (132, (-506)), (134, (-26125)), (136, (-1181)), (138, (-28698)), (144, 38932), (148, (-20253)), (160, (-220)), (162, 16961), (176, 5295)]

private def a237 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(272, 8405), (273, (-8551)), (276, 2759), (280, (-5642)), (281, 5593), (288, (-27106)), (289, 27574), (292, (-8896)), (296, 18193), (297, (-18035)), (304, (-1075)), (305, 8), (312, 100), (313, (-10041)), (320, 18701), (321, (-19023)), (324, 6138), (328, (-12551)), (329, 12443), (336, 1558), (337, (-11)), (344, (-146)), (345, 14555), (352, (-483)), (353, 3), (360, 45), (361, (-4513)), (1040, (-2111)), (1044, (-3016)), (1048, (-2112)), (1056, (-4187)), (1057, (-9377)), (1060, (-7769)), (1061, (-4957)), (1064, (-2695)), (1065, 21307), (1072, (-1894)), (1080, 9607), (1088, 6069), (1089, 13592), (1092, 6589), (1093, (-1916)), (1096, 7971), (1097, (-22240)), (1104, 290), (1112, (-9367)), (1120, (-1734)), (1121, (-1050)), (1128, (-661)), (1129, (-4801)), (1300, (-834)), (1304, 942), (1312, 289), (1313, 10740), (1316, (-5395)), (1320, (-3636)), (1321, 3523), (1328, (-2236)), (1336, 2052), (1344, 4253), (1345, (-6466)), (1348, 7820), (1352, (-2648)), (1353, (-6172)), (1360, 3436), (1368, (-1372)), (1560, (-3771)), (1568, (-9706)), (1569, 6398), (1572, 10021), (1573, 5361), (1576, (-12059)), (1584, 8023), (1592, (-6060)), (1600, 10003), (1601, (-17917)), (1604, (-6607)), (1605, (-6705)), (1608, 17479), (1616, (-5596)), (1624, 10871), (1632, 227), (1633, 2761), (1640, (-2688)), (2080, 6808), (2084, 9725), (2088, 6811), (2096, 2342), (2104, 1745), (2112, (-1882)), (2113, (-4215)), (2116, 3516), (2117, 11423), (2120, (-7308)), (2121, (-3390)), (2128, 5592), (2129, 3385), (2136, 2130), (2137, 15481), (2144, 2833), (2152, (-2519)), (2340, 2691), (2344, (-3037)), (2352, (-2572)), (2360, (-713)), (2368, (-6878)), (2369, (-8824)), (2372, (-2425)), (2376, 10243), (2377, 3182), (2400, (-1297)), (2408, (-1482)), (2600, 12160), (2608, (-2383)), (2616, (-9660)), (2624, 1735), (2625, 15842), (2628, (-7373)), (2629, 811), (2632, (-5420)), (2640, (-731)), (2641, (-8903)), (2648, 8669), (2656, (-5444)), (2664, (-5855)), (3120, 495), (3128, 2067), (3136, (-3858)), (3137, (-2335)), (3144, 505), (3145, 6142), (3152, 107), (3160, 2142), (3168, (-346)), (3176, 2326), (3640, (-963)), (3648, (-1470)), (3649, (-10680)), (3656, (-5981)), (3664, (-3212)), (3672, 419), (3680, 1123), (3688, (-1351)), (4160, (-4697)), (4164, (-6709)), (4168, (-4699)), (4176, (-939)), (4184, (-7088)), (4192, (-2632)), (4200, 7622), (4420, (-1856)), (4424, 2095), (4432, 3533), (4440, (-570)), (4448, (-864)), (4456, 2085), (4680, (-8389)), (4688, (-2580)), (4696, 11915), (4704, 7979), (4712, (-1211)), (5200, (-718)), (5208, (-2996)), (5216, 239), (5224, (-3265)), (5720, 1395), (5728, 886), (5736, 932), (6240, 223), (6248, 929), (6760, (-433))]

private def a238 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2202338 (by decide +kernel) [(4, (-48315)), (6, (-33617)), (16, 2541), (20, 47229), (48, (-4515)), (64, 16580), (68, (-12310)), (72, 20533), (80, 3885), (96, 31795), (104, 3477), (112, 11704), (128, 4007), (130, (-18750)), (136, (-6523)), (138, (-1624)), (144, (-9961)), (160, 249), (168, 28291), (176, 30700)]

private def a239 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(260, 20683), (272, (-4865)), (273, (-7355)), (276, 14136), (280, (-15996)), (281, (-4496)), (288, (-4865)), (289, (-7355)), (292, 14136), (296, (-15996)), (297, (-4496)), (304, (-3996)), (305, 3310), (312, (-3532)), (313, (-17375)), (320, (-4865)), (321, (-7355)), (324, 14136), (328, (-15996)), (329, (-4496)), (336, (-3996)), (337, 3310), (344, (-3532)), (345, (-17375)), (352, (-3996)), (353, 3310), (360, (-3532)), (361, (-17375)), (1040, 7031), (1044, (-12455)), (1048, (-2326)), (1056, 1986), (1057, (-777)), (1060, 725), (1061, (-9720)), (1064, 1715), (1065, 18795), (1072, 4361), (1080, (-9282)), (1088, 1986), (1089, (-777)), (1092, 725), (1093, (-9720)), (1096, 1715), (1097, 18795), (1104, 4361), (1112, (-9282)), (1120, 6723), (1121, (-1440)), (1128, 2016), (1129, 8596), (1300, 2046), (1304, 9241), (1312, 725), (1313, (-9720)), (1316, 4049), (1320, 3006), (1321, 2414), (1328, 1), (1336, (-3418)), (1344, 725), (1345, (-9720)), (1348, 4049), (1352, 3006), (1353, 2414), (1360, 1), (1368, (-3418)), (1560, 1156), (1568, 1715), (1569, 18795), (1572, 3006), (1573, 2414), (1576, (-21222)), (1584, 9864), (1592, 2275), (1600, 1715), (1601, 18795), (1604, 3006), (1605, 2414), (1608, (-21222)), (1616, 9864), (1624, 2275), (1632, 262), (1633, 758), (1640, (-1254)), (2080, 7031), (2084, (-12455)), (2088, (-2326)), (2096, 4361), (2104, (-9282)), (2112, 1986), (2113, (-777)), (2116, 725), (2117, (-9720)), (2120, 1715), (2121, 18795), (2128, 6723), (2129, (-1440)), (2136, 2016), (2137, 8596), (2144, 4361), (2152, (-9282)), (2340, 2046), (2344, 9241), (2352, 1), (2360, (-3418)), (2368, 725), (2369, (-9720)), (2372, 4049), (2376, 3006), (2377, 2414), (2400, 1), (2408, (-3418)), (2600, 1156), (2608, 9864), (2616, 2275), (2624, 1715), (2625, 18795), (2628, 3006), (2629, 2414), (2632, (-21222)), (2640, 262), (2641, 758), (2648, (-1254)), (2656, 9864), (2664, 2275), (3120, (-167)), (3128, 1079), (3136, 6723), (3137, (-1440)), (3144, 262), (3145, 758), (3152, (-1854)), (3160, (-2545)), (3168, (-1854)), (3176, (-2545)), (3640, 445), (3648, 2016), (3649, 8596), (3656, (-1254)), (3664, (-2545)), (3672, 2756), (3680, (-2545)), (3688, 2756), (4160, 7031), (4164, (-12455)), (4168, (-2326)), (4176, 4361), (4184, (-9282)), (4192, 4361), (4200, (-9282)), (4420, 2046), (4424, 9241), (4432, 1), (4440, (-3418)), (4448, 1), (4456, (-3418)), (4680, 1156), (4688, 9864), (4696, 2275), (4704, 9864), (4712, 2275), (5200, (-167)), (5208, 1079), (5216, (-1854)), (5224, (-2545)), (5720, 445), (5728, (-2545)), (5736, 2756), (6240, (-167)), (6248, 1079), (6760, 445)]

private def a240 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132403 (by decide +kernel) [(2, (-17176)), (4, (-60139)), (6, (-8414)), (36, 17639), (64, (-2415)), (66, (-4923)), (68, 10948), (72, 33756), (80, 33756), (88, 2076), (96, (-860)), (100, (-7732)), (104, (-12960)), (112, (-12960)), (120, 4851), (128, (-2415)), (130, (-4923)), (132, 10948), (136, 33756), (144, 33756), (152, 2076), (160, (-860)), (164, (-7732)), (168, (-12960)), (176, (-12960)), (184, 4851)]

private def a241 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2334288 (by decide +kernel) [(16, 6140), (18, (-11780)), (20, (-584)), (22, (-50509)), (32, 10439), (40, 47144), (48, (-4969)), (64, 10439), (72, 47144), (80, (-4969)), (96, 114), (104, 4804), (128, 3457), (130, (-1261)), (132, (-1797)), (134, (-15762)), (136, 2435), (140, (-47345)), (160, 2921), (168, (-1853)), (192, 2921), (200, (-1853))]

private def a242 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 4) (by decide) 75 (by decide +kernel) [(132, 4969), (136, (-24758)), (137, 24246), (140, 9316), (144, (-24758)), (145, 24246), (148, 9316), (152, 2927), (153, (-11243)), (160, (-24758)), (161, 24246), (164, 9316), (168, 2927), (169, (-11243)), (176, 2927), (177, (-11243)), (264, 4969), (268, 9316), (272, (-24758)), (273, 24246), (276, 2927), (277, (-11243)), (280, 9316), (288, (-24758)), (289, 24246), (292, 2927), (293, (-11243)), (296, 9316), (304, 2927), (305, (-11243)), (396, 2061), (400, 2927), (401, (-11243)), (404, (-897)), (408, (-897)), (416, 2927), (417, (-11243)), (420, (-897)), (424, (-897)), (528, 4969), (532, 9316), (536, 9316), (544, (-24758)), (545, 24246), (548, 2927), (549, (-11243)), (552, 2927), (553, (-11243)), (560, 9316), (660, 2061), (664, (-897)), (672, 2927), (673, (-11243)), (676, (-897)), (688, (-897)), (792, 2061), (800, 2927), (801, (-11243)), (808, (-897)), (816, (-897)), (1056, 4969), (1060, 9316), (1064, 9316), (1072, 9316), (1188, 2061), (1192, (-897)), (1200, (-897)), (1320, 2061), (1328, (-897)), (1584, 2061)]

private def a243 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 34227 (by decide +kernel) (colorLabel 89 0 6655165651198204640797252386900 0)

private def a244 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36216 (by decide +kernel) (colorLabel 118 0 20282719093771239878533050269952 0)

private def a245 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(4, 26088), (6, 33865), (16, (-15073)), (20, 11012), (24, (-10992)), (32, (-15073)), (36, 11012), (40, (-10992)), (48, (-4721)), (52, 7320), (56, (-48827)), (64, 23777), (66, 33152), (70, 14915), (72, (-9854)), (74, (-18558)), (80, (-27770)), (84, 5397), (88, 18798), (96, (-27770)), (100, 5397), (104, 18798), (116, 9389), (120, 7090)]

private def a246 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(4, 25127), (6, 19636), (16, (-868)), (20, 15964), (24, (-1501)), (32, (-868)), (36, 15964), (40, (-1501)), (48, 9845), (52, 9808), (56, 5477), (64, (-14452)), (66, 42782), (70, 6247), (72, 26665), (74, (-53056)), (80, (-24811)), (84, 7954), (88, 22981), (96, (-24811)), (100, 7954), (104, 22981), (116, 8703), (120, 12261)]

private def a247 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33965 (by decide +kernel) [(2, 20017), (8, 27038), (10, 27742), (24, (-7881)), (32, 23546), (34, 17361), (36, (-12659)), (40, 18762), (42, 16497), (48, (-6191)), (52, (-38450)), (56, (-8741)), (64, 23546), (66, 17361), (68, (-12659)), (72, 18762), (74, 16497), (80, (-6191)), (84, (-38450)), (88, (-8741)), (98, 7901), (100, (-2878)), (106, 16319), (116, (-32762)), (120, (-12625))]

private def a248 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(4, (-21582)), (6, (-47263)), (16, 20757), (20, (-2393)), (24, (-14112)), (32, 20757), (36, (-2393)), (40, (-14112)), (48, 16729), (52, (-6412)), (56, (-16887)), (64, 48318), (66, (-1045)), (70, (-9570)), (72, (-5839)), (74, 20557), (80, 34157), (84, 2234), (88, (-9356)), (96, 34157), (100, 2234), (104, (-9356)), (116, (-3746)), (120, (-2526))]

private def a249 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33965 (by decide +kernel) [(2, 14125), (8, 25495), (10, 18110), (24, (-5423)), (32, 26165), (34, 16011), (36, (-9124)), (40, 22457), (42, 17468), (48, (-6915)), (52, (-37221)), (56, (-9677)), (64, 26165), (66, 16011), (68, (-9124)), (72, 22457), (74, 17468), (80, (-6915)), (84, (-37221)), (88, (-9677)), (96, (-3)), (98, 8350), (100, (-7059)), (104, (-2)), (106, 28307), (112, (-2)), (116, (-33651)), (120, (-4335))]

private def a250 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2200150 (by decide +kernel) (colorLabel 3 4 1773775778092554359857335899928280906700692973021495292731389992070352896 0) (by intro p; simp [colorLabel]) (by decide)

private def a251 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2201256 (by decide +kernel) (colorLabel 56 192 1773775778066950061400915590311069410922644451111100138472790129977066496 0) (by intro p; simp [colorLabel]) (by decide)

private def a252 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2300499 (by decide +kernel) (colorLabel 113 128 6901746348403778933804740190435136150712534405325457495759609205362768 0) (by intro p; simp [colorLabel]) (by decide)

private def a253 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2334288 (by decide +kernel) (colorLabel 104 16 1773775771483224460538346253734863093970926902368222896550751867060355072 0) (by intro p; simp [colorLabel]) (by decide)

private def a254 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2200150 (by decide +kernel) (colorLabel 150 0 1773775771510542407195342261801608013140850216911359200067088994818654208 0)

private def a255 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 6395492 (by decide +kernel) (colorLabel 205 0 1773775771071842044010528385144220977299616766844950069339883490030977024 281474976710656)

private def a256 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2300427 (by decide +kernel) (colorLabel 225 8 1878953478980958118751961811837151258076271956 0) (by intro p; simp [colorLabel]) (by decide)

private def a257 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2168333 (by decide +kernel) (colorLabel 252 0 26959948280365786164649914494750690652317264637379797169882815005956 0)

private def a258 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, 6249), (8, 38744), (10, 3840), (12, (-8882)), (18, 12755), (32, (-1931)), (34, 23695), (40, 31804), (50, 12117), (72, 18765), (76, 6707), (96, (-10140)), (104, (-11660)), (112, (-4584)), (128, (-48)), (130, (-27)), (132, 23957), (144, 359), (146, 23557), (148, 9536), (160, (-4147)), (176, 345), (192, 868), (196, 7989), (208, (-5434)), (212, (-66454)), (224, (-717)), (240, 8664)]

private def a259 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, (-6991)), (8, 1193), (10, 248), (12, (-45108)), (18, (-21831)), (32, 26640), (34, (-10821)), (40, 20436), (50, (-24009)), (72, 6268), (76, 7382), (96, 6475), (104, 26121), (112, (-25208)), (128, 46807), (130, (-888)), (132, (-19578)), (144, (-133)), (146, 24080), (148, 14967), (160, (-2878)), (176, (-862)), (192, 20263), (196, 867), (208, 7645), (212, 6941), (224, 653), (240, 16053)]

private def a260 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(260, 17030), (272, (-12241)), (273, 25934), (276, 10891), (280, 8359), (281, (-21294)), (288, (-12241)), (289, 25934), (292, 10891), (296, 8359), (297, (-21294)), (304, (-6003)), (305, (-1981)), (312, (-7682)), (313, (-9089)), (320, (-12241)), (321, 25934), (324, 10891), (328, 8359), (329, (-21294)), (336, (-6003)), (337, (-1981)), (344, (-7682)), (345, (-9089)), (352, (-6003)), (353, (-1981)), (360, (-7682)), (361, (-9089)), (1040, 9033), (1044, (-616)), (1048, 3096), (1056, (-1317)), (1057, 206), (1060, (-1422)), (1061, (-908)), (1064, (-2592)), (1065, (-8253)), (1072, (-5855)), (1080, (-1329)), (1088, (-1317)), (1089, 206), (1092, (-1422)), (1093, (-908)), (1096, (-2592)), (1097, (-8253)), (1104, (-5855)), (1112, (-1329)), (1120, 7179), (1121, (-143)), (1128, 3211), (1129, 7079), (1300, 4048), (1304, 9755), (1312, (-1422)), (1313, (-908)), (1316, 3321), (1320, 180), (1321, 4195), (1328, (-2448)), (1336, (-3427)), (1344, (-1422)), (1345, (-908)), (1348, 3321), (1352, 180), (1353, 4195), (1360, (-2448)), (1368, (-3427)), (1560, 12950), (1568, (-2592)), (1569, (-8253)), (1572, 180), (1573, 4195), (1576, (-18819)), (1584, (-1121)), (1592, (-5219)), (1600, (-2592)), (1601, (-8253)), (1604, 180), (1605, 4195), (1608, (-18819)), (1616, (-1121)), (1624, (-5219)), (1632, 306), (1633, 9084), (1640, 15651), (2080, 9033), (2084, (-616)), (2088, 3096), (2096, (-5855)), (2104, (-1329)), (2112, (-1317)), (2113, 206), (2116, (-1422)), (2117, (-908)), (2120, (-2592)), (2121, (-8253)), (2128, 7179), (2129, (-143)), (2136, 3211), (2137, 7079), (2144, (-5855)), (2152, (-1329)), (2340, 4048), (2344, 9755), (2352, (-2448)), (2360, (-3427)), (2368, (-1422)), (2369, (-908)), (2372, 3321), (2376, 180), (2377, 4195), (2400, (-2448)), (2408, (-3427)), (2600, 12950), (2608, (-1121)), (2616, (-5219)), (2624, (-2592)), (2625, (-8253)), (2628, 180), (2629, 4195), (2632, (-18819)), (2640, 306), (2641, 9084), (2648, 15651), (2656, (-1121)), (2664, (-5219)), (3120, 1012), (3128, (-6504)), (3136, 7179), (3137, (-143)), (3144, 306), (3145, 9084), (3152, (-2569)), (3160, 1073), (3168, (-2569)), (3176, 1073), (3640, (-451)), (3648, 3211), (3649, 7079), (3656, 15651), (3664, 1073), (3672, 2418), (3680, 1073), (3688, 2418), (4160, 9033), (4164, (-616)), (4168, 3096), (4176, (-5855)), (4184, (-1329)), (4192, (-5855)), (4200, (-1329)), (4420, 4048), (4424, 9755), (4432, (-2448)), (4440, (-3427)), (4448, (-2448)), (4456, (-3427)), (4680, 12950), (4688, (-1121)), (4696, (-5219)), (4704, (-1121)), (4712, (-5219)), (5200, 1012), (5208, (-6504)), (5216, (-2569)), (5224, 1073), (5720, (-451)), (5728, 1073), (5736, 2418), (6240, 1012), (6248, (-6504)), (6760, (-451))]

private def a261 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132403 (by decide +kernel) [(2, (-11370)), (4, 68427), (6, (-1221)), (36, (-12440)), (64, 9658), (66, 3325), (68, 972), (72, 2536), (80, 2536), (88, 4471), (96, (-1159)), (100, 8914), (104, 3895), (112, 3895), (120, (-47612)), (128, 9658), (130, 3325), (132, 972), (136, 2536), (144, 2536), (152, 4471), (160, (-1159)), (164, 8914), (168, 3895), (176, 3895), (184, (-47612))]

private def a262 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2202338 (by decide +kernel) [(4, 5850), (6, 23558), (16, 27787), (20, 23011), (48, 34422), (64, (-10202)), (68, (-20954)), (72, (-40176)), (80, 16289), (96, (-7862)), (104, 13124), (112, (-17337)), (128, (-9948)), (130, (-12895)), (136, 537), (138, (-27663)), (144, 674), (160, 36826), (168, (-38495)), (176, (-9893))]

private def a263 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(2, (-9467)), (6, 2957), (16, (-15240)), (18, 6650), (24, (-23388)), (48, 15495), (56, 49310), (64, 16372), (66, (-12877)), (68, (-2662)), (70, (-17151)), (72, 9808), (80, 5827), (88, 1787), (100, (-6732)), (104, (-12845)), (112, (-15813)), (120, (-1004)), (128, 16372), (130, (-12877)), (132, (-2662)), (134, (-17151)), (136, 9808), (144, 5827), (152, 1787), (164, (-6732)), (168, (-12845)), (176, (-15813)), (184, (-1004)), (192, (-23231)), (196, (-41)), (200, (-22822)), (224, 417), (228, 50702), (232, (-10748))]

private def a264 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, 34225), (8, (-1431)), (10, (-2168)), (12, (-5619)), (18, 19844), (32, (-22483)), (34, (-2739)), (40, (-17363)), (50, (-21905)), (72, (-21356)), (76, 29714), (96, 12368), (104, (-47368)), (112, (-28399)), (128, 23523), (130, (-2533)), (132, 1332), (144, (-376)), (146, 813), (148, 27251), (160, 7824), (176, (-4445)), (192, 1108), (196, (-3735)), (208, 415), (212, 94), (224, 26103), (240, (-21851))]

private def a265 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201172 (by decide +kernel) [(16, (-13709)), (18, (-6489)), (20, 20208), (32, (-13709)), (34, (-6489)), (40, 20208), (48, 14458), (50, 9442), (64, (-32596)), (68, 36908), (72, 36908), (76, (-42498)), (80, 13515), (84, (-5637)), (96, 13515), (104, (-5637)), (128, 2938), (130, (-8284)), (132, (-19780)), (136, (-19780)), (140, 11611), (144, (-224)), (146, (-6838)), (148, (-3526)), (160, (-224)), (162, (-6838)), (168, (-3526)), (192, 4862), (196, (-12891)), (200, (-12891)), (204, 30563)]

private def a266 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2198962 (by decide +kernel) [(4, (-34913)), (6, 35910), (32, (-29823)), (36, (-10983)), (40, 1443), (48, 1443), (56, 6278), (64, (-29823)), (68, (-10983)), (72, 1443), (80, 1443), (88, 6278), (96, (-27205)), (104, (-19486)), (112, (-19486)), (120, (-40094)), (128, 3684), (130, 45800), (136, (-32)), (144, (-32)), (152, (-2099)), (160, 611), (168, (-3899)), (176, (-3899)), (184, (-7075)), (192, 611), (200, (-3899)), (208, (-3899)), (216, (-7075))]

private def a267 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6463056 (by decide +kernel) [(16, 1494), (18, (-1288)), (20, (-48434)), (22, 11289), (32, 52643), (40, 8052), (48, 22991), (64, (-3451)), (66, 10108), (72, (-29319)), (96, 8567), (104, (-3001)), (128, 18952), (132, (-1688)), (136, (-517)), (140, (-41445)), (160, 15289), (168, 28019), (192, (-1352)), (200, (-1175))]

private def a268 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1118 (by decide +kernel) [(520, (-4721)), (536, 43864), (544, (-1406)), (545, 5895), (548, (-5661)), (549, 32652), (552, (-5818)), (560, (-5200)), (561, (-225)), (576, (-1406)), (577, 5895), (580, (-5661)), (581, 32652), (584, (-5818)), (592, (-5200)), (593, (-225)), (1040, 4721), (1048, (-43864)), (1056, 1406), (1057, (-5895)), (1060, 5661), (1061, (-32652)), (1064, 5200), (1065, 225), (1072, 5818), (1088, 1406), (1089, (-5895)), (1092, 5661), (1093, (-32652)), (1096, 5200), (1097, 225), (1104, 5818), (1576, 6101), (1584, (-6101)), (1608, 6101), (1616, (-6101)), (2088, 13417), (2096, (-13417)), (2120, (-4810)), (2121, (-2676)), (2128, 4810), (2129, 2676), (2344, (-4398)), (2352, 4398), (2376, 3145), (2377, 1016), (2384, (-3145)), (2385, (-1016)), (2600, 313), (2624, (-4810)), (2625, (-2676)), (2628, 3145), (2629, 1016), (2632, 10302), (3120, (-313)), (3136, 4810), (3137, 2676), (3140, (-3145)), (3141, (-1016)), (3152, (-10302)), (4168, 13417), (4176, (-13417)), (4424, (-4398)), (4432, 4398), (4680, 313), (5200, (-313))]

private def a269 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(260, (-18314)), (272, 2069), (273, (-13309)), (276, 16517), (280, 12032), (281, (-12341)), (288, 2069), (289, (-13309)), (292, 16517), (296, 12032), (297, (-12341)), (304, 9087), (305, 7212), (312, 15723), (313, 2319), (320, 2069), (321, (-13309)), (324, 16517), (328, 12032), (329, (-12341)), (336, 9087), (337, 7212), (344, 15723), (345, 2319), (352, 9087), (353, 7212), (360, 15723), (361, 2319), (1040, 14679), (1044, (-8289)), (1048, 9628), (1056, (-28638)), (1057, 6975), (1060, (-6252)), (1061, 3043), (1064, (-6171)), (1065, (-1239)), (1072, (-7468)), (1080, 3803), (1088, (-28638)), (1089, 6975), (1092, (-6252)), (1093, 3043), (1096, (-6171)), (1097, (-1239)), (1104, (-7468)), (1112, 3803), (1120, (-1266)), (1121, (-4339)), (1128, 2410), (1129, 2952), (1300, (-3195)), (1304, 2599), (1312, (-6252)), (1313, 3043), (1316, (-843)), (1320, 5573), (1321, (-2110)), (1328, (-4326)), (1336, (-1311)), (1344, (-6252)), (1345, 3043), (1348, (-843)), (1352, 5573), (1353, (-2110)), (1360, (-4326)), (1368, (-1311)), (1560, (-7827)), (1568, (-6171)), (1569, (-1239)), (1572, 5573), (1573, (-2110)), (1576, 11343), (1584, (-3270)), (1592, 1450), (1600, (-6171)), (1601, (-1239)), (1604, 5573), (1605, (-2110)), (1608, 11343), (1616, (-3270)), (1624, 1450), (1632, 6080), (1633, 7470), (1640, 281), (2080, 14679), (2084, (-8289)), (2088, 9628), (2096, (-7468)), (2104, 3803), (2112, (-28638)), (2113, 6975), (2116, (-6252)), (2117, 3043), (2120, (-6171)), (2121, (-1239)), (2128, (-1266)), (2129, (-4339)), (2136, 2410), (2137, 2952), (2144, (-7468)), (2152, 3803), (2340, (-3195)), (2344, 2599), (2352, (-4326)), (2360, (-1311)), (2368, (-6252)), (2369, 3043), (2372, (-843)), (2376, 5573), (2377, (-2110)), (2400, (-4326)), (2408, (-1311)), (2600, (-7827)), (2608, (-3270)), (2616, 1450), (2624, (-6171)), (2625, (-1239)), (2628, 5573), (2629, (-2110)), (2632, 11343), (2640, 6080), (2641, 7470), (2648, 281), (2656, (-3270)), (2664, 1450), (3120, (-1556)), (3128, 1295), (3136, (-1266)), (3137, (-4339)), (3144, 6080), (3145, 7470), (3152, (-2217)), (3160, (-2928)), (3168, (-2217)), (3176, (-2928)), (3640, (-3887)), (3648, 2410), (3649, 2952), (3656, 281), (3664, (-2928)), (3672, 2612), (3680, (-2928)), (3688, 2612), (4160, 14679), (4164, (-8289)), (4168, 9628), (4176, (-7468)), (4184, 3803), (4192, (-7468)), (4200, 3803), (4420, (-3195)), (4424, 2599), (4432, (-4326)), (4440, (-1311)), (4448, (-4326)), (4456, (-1311)), (4680, (-7827)), (4688, (-3270)), (4696, 1450), (4704, (-3270)), (4712, 1450), (5200, (-1556)), (5208, 1295), (5216, (-2217)), (5224, (-2928)), (5720, (-3887)), (5728, (-2928)), (5736, 2612), (6240, (-1556)), (6248, 1295), (6760, (-3887))]

private def a270 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6395404 (by decide +kernel) [(8, 1086), (10, (-274)), (12, 37848), (32, 1087), (34, 12118), (48, (-77)), (50, 58120), (64, (-38475)), (68, (-7397)), (72, (-2357)), (76, 4454), (80, (-73)), (84, (-19659)), (96, (-13667)), (112, 2746), (128, (-38475)), (132, (-7397)), (136, (-2357)), (140, 4454), (144, (-73)), (148, (-19659)), (160, (-13667)), (176, 2746), (192, (-3012)), (196, (-784)), (208, 8311), (212, (-26058))]

private def a271 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(4, (-7567)), (6, 21160), (16, (-16265)), (20, 2324), (24, 265), (32, (-16265)), (36, 2324), (40, 265), (48, (-34190)), (52, (-4909)), (56, 11784), (64, (-4030)), (66, (-51713)), (70, (-3861)), (72, (-8231)), (74, 37788), (80, 13167), (84, (-17558)), (88, (-33762)), (96, 13167), (100, (-17558)), (104, (-33762)), (116, (-9224)), (120, (-9687))]

private def a272 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(4, 2948), (6, 34590), (16, (-19702)), (20, 4292), (24, (-17873)), (32, (-19702)), (36, 4292), (40, (-17873)), (48, (-22576)), (52, (-15946)), (56, (-12222)), (64, 2438), (66, (-29377)), (70, 8765), (72, (-18833)), (74, 38150), (80, 7692), (84, (-16937)), (88, (-28136)), (96, 7692), (100, (-16937)), (104, (-28136)), (116, (-26964)), (120, (-25908))]

private def a273 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(4, 29508), (6, (-19441)), (16, 18466), (20, 18683), (24, 5926), (32, 18466), (36, 18683), (40, 5926), (48, 10254), (52, 10732), (56, (-5774)), (64, 3867), (66, 24039), (70, (-12567)), (72, 27351), (74, (-56570)), (80, (-8217)), (84, 13277), (88, 24536), (96, (-8217)), (100, 13277), (104, 24536), (116, 19291), (120, 16870)]

private def a274 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(4, 27497), (6, (-5354)), (16, 12082), (20, 10642), (24, 16334), (32, 12082), (36, 10642), (40, 16334), (48, 29236), (52, 9648), (56, (-18272)), (64, 11915), (66, 17639), (70, (-8536)), (72, 10852), (74, (-65263)), (80, (-13412)), (84, 7074), (88, 26295), (96, (-13412)), (100, 7074), (104, 26295), (116, 9700), (120, 6459)]

private def a275 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(4, 12291), (6, (-42377)), (16, 35802), (20, 3831), (24, 5161), (32, 35802), (36, 3831), (40, 5161), (48, 31841), (52, 7010), (56, (-8448)), (64, 21433), (66, 20630), (70, (-20938)), (72, 1874), (74, (-43423)), (80, (-1689)), (84, 10295), (88, 5801), (96, (-1689)), (100, 10295), (104, 5801), (116, 27058), (120, 6561)]

private def a276 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36076 (by decide +kernel) [(8, 12662), (10, (-5548)), (16, (-28549)), (20, 17750), (24, 1716), (32, (-28549)), (36, 17750), (40, 1716), (48, (-30910)), (52, 19751), (56, (-11018)), (64, (-27320)), (66, (-14978)), (68, 39718), (74, (-5804)), (80, (-5628)), (84, 38137), (88, (-14943)), (96, (-5628)), (100, 38137), (104, (-14943)), (116, (-5776)), (120, (-6465))]

private def a277 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33955 (by decide +kernel) [(2, 16079), (4, 16079), (6, 1188), (10, (-13015)), (20, (-13015)), (32, 25063), (34, 10286), (36, 10286), (38, 14574), (40, 14317), (42, (-10780)), (48, 14317), (52, (-10780)), (56, (-25433)), (64, 25063), (66, 10286), (68, 10286), (70, 14574), (72, 14317), (74, (-10780)), (80, 14317), (84, (-10780)), (88, (-25433)), (96, 18961), (102, 21094), (104, 22291), (106, 4353), (112, 22291), (116, 4353), (120, (-51224))]

private def a278 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(4, 26320), (6, (-9310)), (16, 2139), (20, 19873), (24, 1770), (32, 2139), (36, 19873), (40, 1770), (48, (-11213)), (52, (-11971)), (56, (-39726)), (64, 22161), (66, 10219), (70, 3912), (72, 16328), (74, (-27957)), (80, 4986), (84, 39689), (88, 25526), (96, 4986), (100, 39689), (104, 25526), (116, 18186), (120, (-8659))]

private def a279 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(4, 3686), (6, (-21909)), (16, 14237), (20, 8879), (24, 15962), (32, 14237), (36, 8879), (40, 15962), (48, 24705), (52, 14209), (56, 19035), (64, (-13464)), (66, 26793), (70, (-11464)), (72, 18012), (74, (-46443)), (80, (-8438)), (84, 17118), (88, 30820), (96, (-8438)), (100, 17118), (104, 30820), (116, 28647), (120, 17274)]

private def a280 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36076 (by decide +kernel) [(8, (-37380)), (10, (-7214)), (16, (-26161)), (20, 29168), (24, (-18808)), (32, (-26161)), (36, 29168), (40, (-18808)), (48, 2944), (52, 7532), (56, (-17337)), (64, (-25120)), (66, 10313), (68, 27274), (74, 12328), (80, (-11000)), (84, 29877), (88, (-14826)), (96, (-11000)), (100, 29877), (104, (-14826)), (116, 1063), (120, (-17487))]

private def a281 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2201100 (by decide +kernel) (colorLabel 1 96 1773775777681178220432748534684392372371304269501425070432002979483620352 0) (by intro p; simp [colorLabel]) (by decide)

private def a282 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2168333 (by decide +kernel) (colorLabel 244 8 6901746346790564172061064873784729308036750169782561598544495560103172 0) (by intro p; simp [colorLabel]) (by decide)

private def a283 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2132275 (by decide +kernel) (colorLabel 6 192 454087055820854604493941977138748262949917439861003990151524335579283324928 0) (by intro p; simp [colorLabel]) (by decide)

private def a284 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2334320 (by decide +kernel) (colorLabel 7 16 1773775771484825121385461569232951894169141570050886555142916369731813376 0) (by intro p; simp [colorLabel]) (by decide)

private def a285 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2132337 (by decide +kernel) (colorLabel 237 0 454079695648456180227746437596396559819763098672364729702463528777451634756 0)

private def a286 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2200150 (by decide +kernel) (colorLabel 19 0 1773775777681284930873416462250969042118588545614175216895146254177144832 0)

private def a287 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2168333 (by decide +kernel) (colorLabel 3 0 1766874031744263568755149573704768966023522753585789007109442262708256768 0)

private def a288 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2132131 (by decide +kernel) (colorLabel 11 0 454087055825792229214444880098736005864227023539255220733012956940539527168 0)

private def a289 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2168489 (by decide +kernel) (colorLabel 49 0 1773775778066950061399793157053598937199117461858876422079199229748708416 0)

private def a290 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 6395492 (by decide +kernel) (colorLabel 232 0 6928713286952516670121289285021811276996420255208008375582902310928384 0)

private def a291 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2200150 (by decide +kernel) (colorLabel 232 5 437087148038446816538255702225671528830541064823054514791972880 0) 0 2 (by decide) (by decide) (by decide) (by decide)

private def a292 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2133426 (by decide +kernel) (colorLabel 219 0 452313306902359830367924592293560758638690927372575976928090709855127470160 0)

private def a293 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2132141 (by decide +kernel) (colorLabel 7 0 482349707010175995441323892552217952600878022361757486704326635017230876928 0)

private def a294 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201260 (by decide +kernel) [(8, (-36173)), (10, (-9655)), (32, 4033), (34, 12774), (40, 14651), (42, 3796), (48, (-30417)), (64, 16878), (68, 27139), (72, 20631), (80, (-4154)), (84, (-36278)), (96, 13579), (112, (-10422)), (128, 8845), (130, 17765), (132, 25941), (136, 2200), (138, (-21365)), (144, (-21950)), (148, 26864), (160, (-84)), (162, 27342), (176, (-26684))]

private def a295 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(2, (-22405)), (6, 36534), (16, 21675), (18, (-4175)), (24, 17524), (48, (-27938)), (56, (-9958)), (64, 4455), (66, 3046), (68, 37843), (70, (-3970)), (72, (-10328)), (80, 2322), (88, 5990), (100, (-6272)), (104, 13945), (112, 15430), (120, (-27020)), (128, 4455), (130, 3046), (132, 37843), (134, (-3970)), (136, (-10328)), (144, 2322), (152, 5990), (164, (-6272)), (168, 13945), (176, 15430), (184, (-27020)), (192, 2015), (196, 7438), (200, 21410), (224, (-89)), (228, 3700), (232, (-17436))]

private def a296 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201256 (by decide +kernel) [(8, (-28404)), (10, (-21241)), (34, (-53891)), (40, (-2254)), (42, (-25520)), (48, 2878), (64, (-4094)), (68, 3280), (72, (-7124)), (80, (-18932)), (84, (-4681)), (96, 14695), (112, 14961), (128, 5200), (130, (-355)), (132, 90), (134, 41562), (136, 4948), (138, (-9541)), (144, (-3676)), (148, 11329), (160, (-111)), (162, (-19140)), (176, 43549)]

private def a297 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, (-20336)), (8, 2577), (10, (-687)), (12, 2574), (18, 6878), (32, 28301), (34, 3271), (40, (-7618)), (50, 19282), (72, 3399), (76, 30292), (96, (-11426)), (104, (-13281)), (112, 17461), (128, 5867), (130, (-4547)), (132, (-20125)), (144, 263), (146, (-21157)), (148, 12606), (160, (-10405)), (176, (-4142)), (192, 18710), (196, 15810), (204, 1), (208, (-424)), (212, (-62951)), (224, (-2296)), (240, 31347)]

private def a298 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(2, 46967), (6, 13445), (16, 30364), (18, 15687), (24, (-12746)), (48, (-11324)), (56, 6125), (64, 5636), (66, 6650), (68, (-26729)), (70, (-25706)), (72, (-5991)), (80, 4053), (88, 3036), (100, (-7832)), (104, 10436), (112, (-2573)), (120, (-18096)), (128, 5636), (130, 6650), (132, (-26729)), (134, (-25706)), (136, (-5991)), (144, 4053), (152, 3036), (164, (-7832)), (168, 10436), (176, (-2573)), (184, (-18096)), (192, (-7088)), (196, (-11625)), (200, (-18639)), (224, 110), (228, 3961), (232, (-39171))]

private def a299 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201260 (by decide +kernel) [(8, (-12947)), (10, (-17525)), (32, 15966), (34, (-16780)), (40, (-24451)), (42, 37858), (48, (-3729)), (64, (-1542)), (68, 22802), (72, 8941), (80, 27853), (84, 29476), (96, (-22379)), (112, 15431), (128, (-9024)), (130, 31496), (132, (-39183)), (136, (-9256)), (138, (-33322)), (144, 3829), (148, (-416)), (160, (-49)), (162, 10581), (176, (-5135))]

private def a300 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6463056 (by decide +kernel) [(16, 4048), (18, 540), (20, (-16152)), (22, 62976), (32, (-38928)), (40, (-31217)), (48, (-10918)), (64, 1065), (66, (-32811)), (72, (-20506)), (96, 1324), (104, (-31051)), (128, 4655), (132, 1736), (136, 52), (140, 23090), (160, 6686), (168, 6514), (192, (-6112)), (200, 960)]

private def a301 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132131 (by decide +kernel) [(2, 25658), (4, (-13015)), (6, 10471), (10, 24583), (20, 25071), (36, 25071), (52, (-28438)), (64, 9452), (66, (-11549)), (68, (-1299)), (72, (-5341)), (74, (-6126)), (80, 2501), (84, 41), (88, (-23047)), (96, 2501), (100, 41), (104, (-23047)), (112, (-14037)), (116, (-34055)), (120, 9379), (128, 9452), (130, (-11549)), (132, (-1299)), (136, (-5341)), (138, (-6126)), (144, 2501), (148, 41), (152, (-23047)), (160, 2501), (164, 41), (168, (-23047)), (176, (-14037)), (180, (-34055)), (184, 9379), (192, (-3753)), (200, (-149)), (208, (-15249)), (216, (-10638)), (224, (-15249)), (232, (-10638)), (240, (-268)), (248, 8170)]

private def a302 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6395404 (by decide +kernel) [(8, (-583)), (10, 68576), (12, (-17727)), (32, (-20329)), (34, 603), (48, 35), (50, 8310), (64, 3707), (68, 5986), (72, (-1896)), (76, (-16450)), (80, 20), (84, (-40549)), (96, (-11256)), (112, (-275)), (128, 3707), (132, 5986), (136, (-1896)), (140, (-16450)), (144, 20), (148, (-40549)), (160, (-11256)), (176, (-275)), (192, (-323)), (196, 522), (208, (-7894)), (212, 15744)]

private def a303 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2198962 (by decide +kernel) [(4, (-54124)), (6, 16814), (32, 41380), (36, (-4800)), (40, (-9528)), (48, (-9528)), (56, 6682), (64, 41380), (68, (-4800)), (72, (-9528)), (80, (-9528)), (88, 6682), (96, 10821), (104, (-12559)), (112, (-12559)), (120, 15794), (128, (-937)), (130, (-15145)), (136, 18047), (144, 18047), (152, (-34156)), (160, (-53)), (168, 5484), (176, 5484), (184, 2676), (192, (-53)), (200, 5484), (208, 5484), (216, 2676)]

private def a304 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, 14173), (8, 6257), (10, (-5631)), (12, (-32401)), (18, 5116), (32, 19898), (34, 10370), (40, 20543), (50, 41244), (72, 3139), (76, (-15156)), (96, (-10720)), (104, 10021), (112, (-42332)), (128, 30152), (130, 4926), (132, 2758), (144, 194), (146, 27280), (148, (-28203)), (160, (-19411)), (176, (-4965)), (192, (-698)), (196, (-5292)), (208, 1107), (212, (-2458)), (224, 10661), (240, 27335)]

private def a305 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2133426 (by decide +kernel) [(4, 17206), (6, (-22152)), (32, (-22112)), (36, 23672), (40, 10091), (48, 10091), (56, 1852), (64, 36193), (66, (-15335)), (68, 7787), (70, 7805), (72, (-1124)), (80, (-1124)), (88, 1942), (96, 666), (104, 17605), (112, 17605), (120, (-34913)), (128, 36193), (130, (-15335)), (132, 7787), (134, 7805), (136, (-1124)), (144, (-1124)), (152, 1942), (160, 666), (168, 17605), (176, 17605), (184, (-34913)), (192, 1207), (194, (-9807)), (200, (-93)), (208, (-93)), (216, 28894)]

private def a306 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, (-268)), (8, (-6608)), (10, (-23975)), (12, (-807)), (18, 20005), (32, (-506)), (34, 820), (40, (-10890)), (50, 14278), (72, (-15471)), (76, 9418), (96, (-9216)), (104, (-1628)), (112, 9799), (128, (-60255)), (130, (-950)), (132, 45113), (144, (-196)), (146, (-6966)), (148, (-14539)), (160, (-27311)), (176, (-3046)), (192, (-19649)), (196, (-10895)), (208, (-300)), (212, 6826), (224, (-581)), (240, 30197)]

private def a307 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201172 (by decide +kernel) [(16, (-21012)), (18, (-49845)), (20, (-3581)), (32, 21012), (34, 49845), (40, 3581), (68, 24375), (72, (-24375)), (80, 16484), (84, (-494)), (96, (-16484)), (104, 494), (132, 18438), (136, (-18438)), (144, (-1871)), (146, 1430), (148, (-13718)), (160, 1871), (162, (-1430)), (168, 13718), (196, 25717), (200, (-25717))]

private def a308 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132275 (by decide +kernel) [(2, (-12193)), (4, (-12193)), (6, (-4452)), (18, (-13346)), (36, (-13346)), (64, 14273), (66, (-4500)), (68, (-4500)), (72, 43264), (82, 7905), (88, (-22917)), (100, 7905), (104, (-22917)), (112, (-31603)), (120, 19319), (128, 14273), (130, (-4500)), (132, (-4500)), (136, 43264), (146, 7905), (152, (-22917)), (164, 7905), (168, (-22917)), (176, (-31603)), (184, 19319)]

private def a309 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6463088 (by decide +kernel) [(16, (-13270)), (18, (-34040)), (20, (-34040)), (22, 34864), (32, 23132), (40, 58886), (48, (-12639)), (64, 1931), (66, 1586), (72, (-30908)), (96, 7351), (104, (-6581)), (128, 1931), (132, 1586), (136, (-30908)), (160, 7351), (168, (-6581)), (192, (-7)), (200, (-3276))]

private def a310 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1118 (by decide +kernel) [(544, 5181), (545, 3699), (548, (-20076)), (549, 15511), (552, 6039), (560, 3512), (561, (-7320)), (576, (-5181)), (577, (-3699)), (580, 20076), (581, (-15511)), (584, (-6039)), (592, (-3512)), (593, 7320), (1056, 5181), (1057, 3699), (1060, (-20076)), (1061, 15511), (1064, 3512), (1065, (-7320)), (1072, 6039), (1088, (-5181)), (1089, (-3699)), (1092, 20076), (1093, (-15511)), (1096, (-3512)), (1097, 7320), (1104, (-6039)), (1568, 4303), (1569, (-9538)), (1572, 877), (1573, (-28610)), (1576, (-2155)), (1584, (-2155)), (1600, (-4303)), (1601, 9538), (1604, (-877)), (1605, 28610), (1608, 2155), (1616, 2155), (2080, (-8016)), (2084, 44658), (2088, (-2477)), (2096, (-2477)), (2116, (-6681)), (2117, (-2940)), (2120, 5573), (2121, (-4116)), (2128, 5573), (2129, (-4116)), (2340, 9260), (2344, 4303), (2352, 4303), (2368, 6681), (2369, 2940), (2376, (-4267)), (2377, 2238), (2384, (-4267)), (2385, 2238), (2600, (-7036)), (2608, 706), (2624, (-5573)), (2625, 4116), (2628, 4267), (2629, (-2238)), (3120, (-7036)), (3136, (-5573)), (3137, 4116), (3140, 4267), (3141, (-2238)), (4160, 8016), (4164, (-44658)), (4168, 2477), (4176, 2477), (4420, (-9260)), (4424, (-4303)), (4432, (-4303)), (4680, 7036), (4688, (-706)), (5200, 7036)]

private def a311 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2133426 (by decide +kernel) [(64, 33348), (66, 21024), (68, (-9303)), (70, (-23085)), (72, (-21067)), (80, (-21067)), (88, 35493), (96, 5826), (104, (-2891)), (112, (-2891)), (120, 25069), (128, (-33348)), (130, (-21024)), (132, 9303), (134, 23085), (136, 21067), (144, 21067), (152, (-35493)), (160, (-5826)), (168, 2891), (176, 2891), (184, (-25069))]

private def a312 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132141 (by decide +kernel) [(2, (-3194)), (8, (-43487)), (10, (-2429)), (24, 3039), (40, 3039), (56, (-19324)), (64, 19320), (66, 24), (68, 23175), (72, (-6403)), (80, 8389), (84, (-26599)), (88, 6178), (96, 8389), (100, (-26599)), (104, 6178), (112, (-6807)), (116, 32639), (120, (-12463)), (128, 19320), (130, 24), (132, 23175), (136, (-6403)), (144, 8389), (148, (-26599)), (152, 6178), (160, 8389), (164, (-26599)), (168, 6178), (176, (-6807)), (180, 32639), (184, (-12463))]

private def a313 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 101740 (by decide +kernel) (colorLabel 120 0 1346878763037641644338319721472 0)

private def a314 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 101740 (by decide +kernel) (colorLabel 37 0 1334440575363753323804853324552078336 0)

private def a315 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 101740 (by decide +kernel) (colorLabel 108 0 5192297169228781788573341264969728 0)

private def a316 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36216 (by decide +kernel) (colorLabel 56 0 5213926152952141230495883377770496 0)

private def a317 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 34227 (by decide +kernel) (colorLabel 121 0 1180591620996584177748 0)

private def a318 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 34227 (by decide +kernel) (colorLabel 121 0 5070602402480890852527002615892 0)

private def a319 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33965 (by decide +kernel) [(32, (-5901)), (34, (-13132)), (36, 35462), (40, (-3197)), (42, (-13132)), (48, 30142), (52, (-28965)), (56, 40062), (64, 5901), (66, 13132), (68, (-35462)), (72, 3197), (74, 13132), (80, (-30142)), (84, 28965), (88, (-40062))]

private def a320 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33965 (by decide +kernel) [(32, 13978), (34, 17633), (36, (-29680)), (40, 945), (42, 20144), (48, (-33192)), (52, 30957), (56, (-33854)), (64, (-13978)), (66, (-17633)), (68, 29680), (72, (-945)), (74, (-20144)), (80, 33192), (84, (-30957)), (88, 33854)]

private def a321 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36076 (by decide +kernel) [(8, 51696), (10, (-17207)), (16, (-10028)), (20, (-6273)), (24, 17913), (32, (-10028)), (36, (-6273)), (40, 17913), (48, (-46681)), (52, 9376), (56, 9059), (64, 13741), (66, (-24057)), (68, 39874), (74, (-6811)), (80, 11783), (84, 16142), (88, (-13142)), (96, 11783), (100, 16142), (104, (-13142)), (116, 5195), (120, 13627)]

private def a322 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33965 (by decide +kernel) [(32, 1412), (34, 10874), (36, (-37694)), (40, (-8180)), (42, 2034), (48, (-40143)), (52, 18829), (56, (-37709)), (64, (-1412)), (66, (-10874)), (68, 37694), (72, 8180), (74, (-2034)), (80, 40143), (84, (-18829)), (88, 37709)]

private def a323 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6395564 (by decide +kernel) (colorLabel 15 192 1773775778066943784393834357550776797866000822802532852983112112512434176 0) (by intro p; simp [colorLabel]) (by decide)

private def a324 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6395564 (by decide +kernel) (colorLabel 12 192 1773775777653960707018899712317248716701309847980896317191497483596857344 0) (by intro p; simp [colorLabel]) (by decide)

private def a325 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2132141 (by decide +kernel) (colorLabel 3 8 482356608861841430100624748711314621899899605299993205902826980375913299968 0) (by intro p; simp [colorLabel]) (by decide)

private def a326 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2168489 (by decide +kernel) (colorLabel 85 160 1773775771073455259254178839983498332699739862180072688354219887423390980 0) (by intro p; simp [colorLabel]) (by decide)

private def a327 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6395436 (by decide +kernel) (colorLabel 204 32 1773775771071842044010526923999395229285649518828474486489552010013049856 0) (by intro p; simp [colorLabel]) (by decide)

private def a328 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2201172 (by decide +kernel) (colorLabel 204 48 1773775778065236413104563305395245860839154023239008275328882166775218176 0) (by intro p; simp [colorLabel]) (by decide)

private def a329 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2300499 (by decide +kernel) (colorLabel 114 128 1773748811538157970841447873255744983459801323064615281531260800903155728 0) (by intro p; simp [colorLabel]) (by decide)

private def a330 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2132337 (by decide +kernel) (colorLabel 37 0 1773775773130756546144602564975438591604535998479574089172098571649155076 0)

private def a331 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2132337 (by decide +kernel) (colorLabel 37 0 1773775772719380406814301054436696295965198372233890122763703605812002820 1461501637330902918203684832716283019655932542976)

private def a332 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2200150 (by decide +kernel) (colorLabel 150 0 6901753341791870447195031306522148548777176083050631391782355389648896 0)

private def a333 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2132131 (by decide +kernel) (colorLabel 185 0 6582018229284824168619878091447140097179223143992512499483148372 0)

private def a334 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2168333 (by decide +kernel) (colorLabel 158 0 1766874025138141268423315203897835736931929504260259982774928649077391616 0)

private def a335 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201172 (by decide +kernel) [(16, (-21134)), (18, 1984), (20, 11553), (32, (-21134)), (34, 1984), (40, 11553), (48, (-30093)), (50, 3407), (64, (-52393)), (68, 11383), (72, 11383), (76, (-10195)), (80, (-3792)), (84, (-11117)), (96, (-3792)), (104, (-11117)), (128, 3204), (130, 8639), (132, (-23575)), (136, (-23575)), (140, 38074), (144, (-324)), (146, 10391), (148, 22518), (160, (-324)), (162, 10391), (168, 22518), (192, (-23288)), (196, 4604), (200, 4604), (204, (-8338))]

private def a336 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6395436 (by decide +kernel) [(8, 18205), (10, (-47315)), (32, (-20930)), (34, 2202), (42, (-4374)), (48, 636), (50, (-44523)), (64, 5429), (68, 42602), (72, 3047), (80, 628), (84, 24019), (96, 42), (112, 3997), (128, 5429), (132, 42602), (136, 3047), (144, 628), (148, 24019), (160, 42), (176, 3997), (196, 9554), (212, (-60))]

private def a337 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2202338 (by decide +kernel) [(4, 63741), (6, (-32821)), (16, (-11994)), (20, (-2405)), (48, (-13142)), (64, (-7894)), (68, 22223), (72, (-21202)), (80, 5483), (96, 16069), (104, 16116), (112, (-5021)), (128, 11398), (130, (-27478)), (134, 732), (136, 1853), (138, 24110), (144, (-259)), (160, (-756)), (168, (-1098)), (176, 3186), (200, 6114), (232, (-37934))]

private def a338 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132131 (by decide +kernel) [(2, (-8903)), (4, (-24639)), (6, (-10233)), (10, (-8393)), (20, 1490), (36, 1490), (52, (-19144)), (64, (-2526)), (66, (-21739)), (68, 2205), (72, 3127), (74, 16822), (80, 23237), (84, (-7855)), (88, (-21895)), (96, 23237), (100, (-7855)), (104, (-21895)), (112, (-17016)), (116, 10780), (120, 30873), (128, (-2526)), (130, (-21739)), (132, 2205), (136, 3127), (138, 16822), (144, 23237), (148, (-7855)), (152, (-21895)), (160, 23237), (164, (-7855)), (168, (-21895)), (176, (-17016)), (180, 10780), (184, 30873), (192, (-358)), (200, (-69)), (208, (-3272)), (216, 1739), (224, (-3272)), (232, 1739), (240, (-330)), (248, 12026)]

private def a339 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(2, 25767), (6, 25591), (16, (-9750)), (18, 2134), (24, (-9069)), (48, 28606), (56, 9989), (64, 8733), (66, 1799), (68, 9975), (70, (-13227)), (72, 18793), (80, 7886), (88, (-11717)), (100, (-24347)), (104, 2456), (112, (-12798)), (120, (-24191)), (128, 8733), (130, 1799), (132, 9975), (134, (-13227)), (136, 18793), (144, 7886), (152, (-11717)), (164, (-24347)), (168, 2456), (176, (-12798)), (184, (-24191)), (192, (-18265)), (196, (-5811)), (200, (-49200)), (224, 264), (228, (-14616)), (232, 8406)]

private def a340 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2202338 (by decide +kernel) [(4, (-20988)), (6, 12003), (16, (-44100)), (20, (-2522)), (48, (-3660)), (64, 3507), (68, 51085), (72, (-43307)), (80, 11608), (96, (-19249)), (104, 3756), (112, (-2921)), (128, (-7038)), (130, 25832), (134, (-584)), (136, 5139), (138, 26741), (144, 1624), (160, 1832), (168, (-23386)), (176, 11958), (200, (-2694)), (232, 16239)]

private def a341 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6395436 (by decide +kernel) [(8, (-32671)), (10, (-41391)), (32, (-16940)), (34, (-1765)), (42, 14885), (48, 192), (50, 48421), (64, 2245), (68, 25373), (72, (-776)), (80, 1705), (84, (-37942)), (96, 1750), (112, 5368), (128, 2245), (132, 25373), (136, (-776)), (144, 1705), (148, (-37942)), (160, 1750), (176, 5368), (196, 10721), (212, (-724))]

private def a342 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36076 (by decide +kernel) [(8, (-33762)), (10, 27157), (16, (-13866)), (20, (-5562)), (24, (-11050)), (32, (-13866)), (36, (-5562)), (40, (-11050)), (48, 12015), (52, (-4750)), (64, (-5467)), (66, 39987), (68, (-24963)), (74, 64052), (80, (-17424)), (84, (-12314)), (96, (-17424)), (100, (-12314))]

private def a343 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6395492 (by decide +kernel) [(16, 14292), (18, (-38237)), (20, (-45631)), (32, 35306), (34, (-28856)), (40, 2864), (42, 2147), (50, (-15948)), (64, (-13997)), (68, (-2487)), (72, 28982), (80, 5544), (84, 19934), (96, 10324), (104, 5559), (128, (-13997)), (132, (-2487)), (136, 28982), (144, 5544), (148, 19934), (160, 10324), (168, 5559), (192, 8605), (196, (-5383)), (200, 24222)]

private def a344 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168489 (by decide +kernel) [(2, 41780), (6, (-5665)), (8, (-7869)), (10, 6001), (32, 10085), (34, (-10297)), (40, 211), (48, (-1445)), (72, (-5035)), (96, 3149), (104, (-2619)), (112, 46786), (128, 651), (132, 31723), (134, (-17488)), (136, (-222)), (144, (-7739)), (148, 30597), (176, (-1935)), (192, (-5325)), (196, 3882), (200, (-824)), (208, 56), (212, (-57644)), (240, 2050)]

private def a345 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201172 (by decide +kernel) [(16, (-12399)), (18, 42515), (20, (-11793)), (32, 12399), (34, (-42515)), (40, 11793), (68, (-12896)), (72, 12896), (80, (-18119)), (84, 5039), (96, 18119), (104, (-5039)), (132, (-11296)), (136, 11296), (144, 9554), (146, (-25902)), (148, 36668), (160, (-9554)), (162, 25902), (168, (-36668)), (196, 12055), (200, (-12055))]

private def a346 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(64, 13198), (66, (-12150)), (68, (-36655)), (70, 12347), (72, 26810), (80, (-78)), (88, 2339), (100, (-6597)), (104, (-41056)), (112, 24705), (120, (-10881)), (128, (-13198)), (130, 12150), (132, 36655), (134, (-12347)), (136, (-26810)), (144, 78), (152, (-2339)), (164, 6597), (168, 41056), (176, (-24705)), (184, 10881)]

private def a347 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168489 (by decide +kernel) [(2, (-14353)), (6, (-16067)), (8, (-44271)), (10, 5468), (32, 44400), (34, 13), (40, (-1515)), (48, 1565), (72, 5810), (96, 13667), (104, 10278), (112, 5286), (128, (-26646)), (132, (-2793)), (134, (-27317)), (136, (-293)), (144, 5985), (148, (-8742)), (176, 19156), (192, (-17968)), (196, 50234), (200, (-8062)), (208, (-60)), (212, 15486), (240, 11017)]

private def a348 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168405 (by decide +kernel) [(2, 58726), (16, (-17587)), (18, (-15492)), (20, 12472), (32, (-17587)), (34, (-15492)), (40, 12472), (48, (-294)), (80, (-29883)), (84, 60), (96, (-29883)), (104, 60), (112, (-11384)), (128, (-316)), (130, (-47995)), (132, (-19795)), (136, (-19795)), (140, 1501), (148, 7869), (168, 7869), (192, (-1291)), (196, (-1075)), (200, (-1075)), (204, (-93)), (212, 2056), (232, 2056)]

private def a349 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2133426 (by decide +kernel) [(4, (-31219)), (6, 20894), (32, (-33005)), (36, (-34888)), (40, 11819), (48, 11819), (56, 61031), (64, (-10865)), (66, (-1205)), (68, 9287), (70, 9142), (72, 4375), (80, 4375), (88, 1479), (96, 5917), (104, 12142), (112, 12142), (120, 3330), (128, (-10865)), (130, (-1205)), (132, 9287), (134, 9142), (136, 4375), (144, 4375), (152, 1479), (160, 5917), (168, 12142), (176, 12142), (184, 3330), (192, (-1113)), (194, (-20215)), (200, (-2684)), (208, (-2684)), (216, 22634)]

private def a350 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201100 (by decide +kernel) [(10, 15159), (12, (-15159)), (32, 1671), (34, 41302), (42, 23056), (50, 7304), (64, (-1671)), (68, (-41302)), (76, (-23056)), (84, (-7304)), (130, (-4365)), (132, 4365), (138, 45273), (140, (-45273)), (146, 9920), (148, (-9920)), (160, (-7840)), (162, 15), (178, (-15749)), (192, 7840), (196, (-15)), (212, 15749)]

private def a351 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201100 (by decide +kernel) [(8, 49234), (10, 24364), (12, 24364), (32, (-27298)), (34, 17440), (42, (-28237)), (50, 22963), (64, (-27298)), (68, 17440), (76, (-28237)), (84, 22963), (96, 9579), (112, (-24454)), (128, (-19128)), (130, (-1655)), (132, (-1655)), (136, (-3831)), (138, (-6126)), (140, (-6126)), (146, (-15141)), (148, (-15141)), (160, (-658)), (162, (-2970)), (176, 12), (178, (-2558)), (192, (-658)), (196, (-2970)), (208, 12), (212, (-2558))]

private def a352 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 34028 (by decide +kernel) [(8, (-24526)), (10, (-5912)), (16, 24526), (20, 5912), (34, 34759), (36, (-34759)), (40, (-12275)), (42, 22608), (48, 12275), (52, (-22608)), (66, 34759), (68, (-34759)), (72, (-12275)), (74, 22608), (80, 12275), (84, (-22608)), (98, 17322), (100, (-17322)), (106, 17987), (116, (-17987))]

private def a353 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36076 (by decide +kernel) [(16, (-42121)), (20, (-33812)), (24, (-26183)), (32, 42121), (36, 33812), (40, 26183), (80, (-5855)), (84, (-36796)), (88, (-2962)), (96, 5855), (100, 36796), (104, 2962)]

private def a354 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33965 (by decide +kernel) [(2, (-26621)), (8, 10947), (10, (-16320)), (24, 46794), (32, (-4902)), (34, (-8047)), (36, (-26647)), (40, 13532), (42, (-11886)), (48, 23896), (52, (-1580)), (56, 35403), (64, (-4902)), (66, (-8047)), (68, (-26647)), (72, 13532), (74, (-11886)), (80, 23896), (84, (-1580)), (88, 35403), (98, (-3844)), (100, (-21033)), (106, 7521), (116, 17348), (120, 678)]

private def a355 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33965 (by decide +kernel) [(2, (-23717)), (8, 9702), (10, (-15334)), (24, 28214), (32, 13787), (34, (-8376)), (36, (-27495)), (40, 1167), (42, (-897)), (48, 42138), (52, (-4734)), (56, 33324), (64, 13787), (66, (-8376)), (68, (-27495)), (72, 1167), (74, (-897)), (80, 42138), (84, (-4734)), (88, 33324), (96, (-1)), (98, (-4693)), (100, (-12520)), (106, 16621), (116, 1529), (120, (-1106))]

private def a356 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 34227 (by decide +kernel) [(32, (-12649)), (34, (-5561)), (36, (-5561)), (38, 14759), (40, 35257), (48, 35257), (56, (-45543)), (64, 12649), (66, 5561), (68, 5561), (70, (-14759)), (72, (-35257)), (80, (-35257)), (88, 45543)]

private def a357 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2200150 (by decide +kernel) (colorLabel 51 64 6901746348397501927848862219393730306284338254139686876935300732424208 0) (by intro p; simp [colorLabel]) (by decide)

private def a358 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2201172 (by decide +kernel) (colorLabel 124 128 1773775778066950061399419012723275319913316389360288368663977690218627072 0) (by intro p; simp [colorLabel]) (by decide)

private def a359 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2165097 (by decide +kernel) (colorLabel 1 138 454087055819208679370804126038787052079478097116449829632908385695108956224 0) (by intro p; simp [colorLabel]) (by decide)

private def a360 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6395564 (by decide +kernel) (colorLabel 11 32 1773775778065336846349575367275153508287945273497634843015894442254008320 0) (by intro p; simp [colorLabel]) (by decide)

private def a361 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2131093 (by decide +kernel) (colorLabel 3 128 7719472723660866357230189775726315546996969393148811254735397522068614414336 0) (by intro p; simp [colorLabel]) (by decide)

private def a362 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6467396 (by decide +kernel) (colorLabel 75 128 1766874025136427619649199495151007040098461888058725389159774362616004608 0) (by intro p; simp [colorLabel]) (by decide)

private def a363 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6395488 (by decide +kernel) (colorLabel 23 32 1773775778066950061399788772548310251915373668783859163614984570339852288 0) (by intro p; simp [colorLabel]) (by decide)

private def a364 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2168333 (by decide +kernel) (colorLabel 213 0 385001914911128015906295795658674167511953155152680196 0)

private def a365 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2168333 (by decide +kernel) (colorLabel 34 9 1773748818145987642845305958748404480711427206324526080012652127814160384 0) 0 3 (by decide) (by decide) (by decide) (by decide)

private def a366 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2168333 (by decide +kernel) (colorLabel 92 129 1766874024725057757324834862037559949060907835559005283079484698787841284 0) 0 7 (by decide) (by decide) (by decide) (by decide)

private def a367 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 6395492 (by decide +kernel) (colorLabel 148 65 1773748817708806337801924946600621892824113582021101478951168494180499456 0) 0 6 (by decide) (by decide) (by decide) (by decide)

private def a368 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2200150 (by decide +kernel) (colorLabel 51 0 1773775777655473488537500585278039831783267099890883563574620589859541008 0)

private def a369 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2132131 (by decide +kernel) (colorLabel 185 0 28269579996814333054994623047581016711987096148099311972304158578468454484 0)

private def a370 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2198834 (by decide +kernel) (colorLabel 135 0 7360170752423817741082830917203072359020874927235441635525646023131136 0)

private def a371 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2201260 (by decide +kernel) (colorLabel 42 0 1773748817708906771526595999935188597756278175100330709876654577083744256 0)

private def a372 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2201256 (by decide +kernel) (colorLabel 7 0 1773748818118669695710903133517618289866513091535974026480127439596945664 0)

private def a373 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2201100 (by decide +kernel) (colorLabel 244 0 1773775771071842044010526923620719483469735127979379156922150591926375680 0)

private def a374 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2165097 (by decide +kernel) (colorLabel 229 0 452312848688578680066401275542048702702850095226181206229207219771367818564 0)

private def a375 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201256 (by decide +kernel) [(8, 2676), (10, 13363), (34, 13968), (40, 27432), (42, 5321), (48, 25495), (64, 2801), (68, (-3308)), (72, 5050), (80, 15231), (84, (-4415)), (96, (-340)), (112, (-3531)), (128, 11022), (130, (-14405)), (132, (-20)), (134, (-66615)), (136, (-4179)), (138, (-4660)), (144, 21307), (148, 16217), (160, 113), (162, 6764), (176, 45732), (196, (-4668)), (212, (-14084))]

private def a376 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6395404 (by decide +kernel) [(8, (-33816)), (10, 2391), (12, (-53592)), (32, (-1099)), (34, 3728), (42, (-11119)), (48, 656), (50, 72005), (64, (-5072)), (68, 5), (72, 982), (76, (-6461)), (80, (-1)), (84, (-16008)), (96, 146), (112, 692), (128, (-5072)), (132, 5), (136, 982), (140, (-6461)), (144, (-1)), (148, (-16008)), (160, 146), (176, 692), (192, (-1936)), (196, 727), (208, 429), (212, 178)]

private def a377 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1118 (by decide +kernel) [(520, (-2867)), (528, 7419), (529, (-19278)), (536, (-14871)), (544, (-290)), (545, (-5200)), (548, 8193), (549, 1086), (552, 4486), (560, 2674), (561, (-1846)), (576, (-290)), (577, (-5200)), (580, 8193), (581, 1086), (584, 4486), (592, 2674), (593, (-1846)), (612, 3189), (613, 5760), (1040, (-2867)), (1048, (-14871)), (1056, (-290)), (1057, (-5200)), (1060, 8193), (1061, 1086), (1064, 2674), (1065, (-1846)), (1072, 4486), (1088, (-290)), (1089, (-5200)), (1092, 8193), (1093, 1086), (1096, 2674), (1097, (-1846)), (1104, 4486), (1124, 3189), (1125, 5760), (1560, (-3409)), (1568, 22199), (1569, (-1598)), (1572, (-8449)), (1573, 2309), (1576, (-391)), (1584, (-391)), (1600, 22199), (1601, (-1598)), (1604, (-8449)), (1605, 2309), (1608, (-391)), (1616, (-391)), (1637, (-3116)), (2080, (-12596)), (2084, 35245), (2088, 3909), (2096, 3909), (2112, (-40551)), (2113, 10924), (2116, (-6141)), (2117, 18635), (2120, 443), (2121, (-250)), (2128, 443), (2129, (-250)), (2148, (-8617)), (2340, 5708), (2344, (-4393)), (2352, (-4393)), (2368, (-6141)), (2369, 18635), (2372, (-40046)), (2376, 1653), (2377, (-3100)), (2384, 1653), (2385, (-3100)), (2404, 507), (2600, 522), (2608, 638), (2624, 443), (2625, (-250)), (2628, 1653), (2629, (-3100)), (2632, (-405)), (2641, 2413), (2660, (-623)), (3120, 522), (3136, 443), (3137, (-250)), (3140, 1653), (3141, (-3100)), (3145, 2413), (3152, (-405)), (3172, (-623)), (4160, (-12596)), (4164, 35245), (4168, 3909), (4176, 3909), (4196, (-8617)), (4420, 5708), (4424, (-4393)), (4432, (-4393)), (4452, 507), (4680, 522), (4688, 638), (4708, (-623)), (5200, 522), (5220, (-623)), (6500, 201)]

private def a378 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201256 (by decide +kernel) [(8, (-8913)), (10, 38525), (34, 23698), (40, 5588), (42, (-23877)), (48, (-26108)), (64, (-37645)), (68, 34739), (72, 27704), (80, 19863), (84, 3771), (96, (-1615)), (112, 1101), (128, 4075), (130, 21300), (132, 127), (134, (-5008)), (136, (-33296)), (138, 10664), (144, (-22219)), (148, (-11173)), (160, (-1008)), (162, 12727), (176, (-4616)), (196, (-851)), (212, (-16324))]

private def a379 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6394378 (by decide +kernel) [(4, (-41197)), (6, (-6732)), (8, (-41197)), (10, (-6732)), (14, (-17878)), (20, 871), (22, 46720), (40, 871), (42, 46720), (64, (-18324)), (68, (-3260)), (72, (-3260)), (80, (-3588)), (84, (-52)), (96, (-3588)), (104, (-52)), (112, (-11509)), (128, (-18324)), (132, (-3260)), (136, (-3260)), (144, (-3588)), (148, (-52)), (160, (-3588)), (168, (-52)), (176, (-11509)), (192, (-6328)), (208, 11849), (224, 11849), (240, 21840)]

private def a380 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2202338 (by decide +kernel) [(4, (-11066)), (6, 38378), (16, (-33028)), (20, 7407), (48, (-8405)), (64, (-36427)), (68, (-16543)), (72, 22543), (80, (-15246)), (96, (-10862)), (104, (-18659)), (112, (-22549)), (128, (-5353)), (130, (-25783)), (134, 9364), (136, (-781)), (138, 36874), (144, 23706), (160, (-31392)), (168, (-5537)), (176, (-5511)), (200, (-6086)), (232, 9251)]

private def a381 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2198834 (by decide +kernel) [(4, 21957), (6, 11292), (32, 19974), (36, 16706), (40, 16871), (48, 9803), (56, (-333)), (64, 19974), (68, 16706), (72, 16871), (80, 9803), (88, (-333)), (96, 6463), (104, 24666), (112, 16175), (120, (-32042)), (128, (-8086)), (130, (-17567)), (134, 9763), (136, (-42393)), (144, 257), (146, (-44736)), (152, 28368), (160, 2610), (168, 6385), (176, 4670), (184, (-7835)), (192, 2610), (200, 6385), (208, 4670), (216, (-7835))]

private def a382 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2334288 (by decide +kernel) [(16, 17502), (18, 37246), (20, 27), (22, (-38972)), (32, 30661), (40, 6865), (48, 151), (64, 30661), (72, 6865), (80, 151), (96, 30426), (104, 33458), (128, 19329), (130, (-29740)), (132, 1345), (134, (-6717)), (136, 2923), (140, (-37890)), (150, (-3907)), (160, (-189)), (168, (-1299)), (192, (-189)), (200, (-1299))]

private def a383 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, (-19138)), (12, 13891), (16, 15207), (18, (-4283)), (20, (-2640)), (48, (-25750)), (50, (-36699)), (64, 29406), (68, 14591), (72, 3795), (76, 13843), (80, 7158), (96, (-30772)), (104, 24775), (112, (-24799)), (128, 10573), (130, (-14859)), (132, 1545), (136, 40629), (140, (-19173)), (146, (-4866)), (160, (-89)), (162, 9146), (168, 19371), (178, (-1578)), (192, (-3920)), (200, 24459), (224, (-6150)), (232, (-13193))]

private def a384 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6395564 (by decide +kernel) [(8, 44098), (10, 41694), (32, (-26960)), (34, (-7407)), (42, 2889), (48, (-66727)), (64, 1382), (68, (-11925)), (72, (-412)), (80, 13283), (84, 1540), (96, (-6162)), (112, 5158), (128, 1382), (132, (-11925)), (136, (-412)), (144, 13283), (148, 1540), (160, (-6162)), (176, 5158), (196, 17294), (212, (-191))]

private def a385 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(272, 5153), (273, (-13715)), (276, (-2956)), (280, 21743), (281, (-6396)), (288, (-2809)), (289, 7476), (292, 1611), (296, (-11851)), (297, 3486), (304, (-14471)), (305, 7864), (312, 7208), (313, (-10300)), (320, (-2344)), (321, 6240), (324, 1345), (328, (-9892)), (329, 2910), (336, (-17338)), (337, 9421), (344, 8636), (345, (-12341)), (352, 31810), (353, (-17285)), (360, (-15845)), (361, 22641), (1040, (-2384)), (1044, 9461), (1048, (-39768)), (1056, 8520), (1057, (-864)), (1060, 9424), (1061, 7179), (1064, (-32)), (1065, (-582)), (1072, 8457), (1080, (-1468)), (1088, 10208), (1089, (-1035)), (1092, 9079), (1093, 7525), (1096, (-410)), (1097, (-587)), (1104, 8463), (1112, (-1536)), (1120, 27667), (1121, (-3973)), (1128, (-6938)), (1129, (-2222)), (1300, (-3529)), (1304, 1383), (1312, (-7831)), (1313, (-1219)), (1316, (-45)), (1320, 2136), (1321, 1535), (1328, 1522), (1336, (-283)), (1344, (-7170)), (1345, (-384)), (1348, (-55)), (1352, 2026), (1353, 1246), (1360, 1896), (1368, (-79)), (1377, 10854), (1385, (-250)), (1560, (-2419)), (1568, (-2936)), (1569, 279), (1572, (-2018)), (1573, (-3089)), (1576, 3584), (1584, (-2797)), (1592, (-5965)), (1600, (-3145)), (1601, 224), (1604, (-1886)), (1605, (-3108)), (1608, 4294), (1616, (-3022)), (1624, (-5910)), (1632, (-5323)), (1633, (-7677)), (1640, 552), (2080, 1299), (2084, (-5157)), (2088, 21676), (2096, (-4562)), (2104, 269), (2112, (-18728)), (2113, 1898), (2116, (-2254)), (2117, (-6795)), (2120, 3177), (2121, 358), (2128, (-15080)), (2129, 2166), (2136, 3782), (2137, 1211), (2144, (-4661)), (2152, 1369), (2340, 1924), (2344, (-754)), (2352, 2087), (2360, 1745), (2368, (-1248)), (2369, (-6306)), (2372, 100), (2376, (-250)), (2377, 1573), (2385, (-5916)), (2393, 137), (2400, (-3950)), (2408, (-1548)), (2600, 1318), (2608, (-228)), (2616, 3679), (2624, 3347), (2625, 308), (2628, (-8)), (2629, 1843), (2632, (-7878)), (2640, 2902), (2641, 4184), (2648, (-301)), (2656, 3399), (2664, 2794), (3120, 884), (3128, 365), (3136, (-12587)), (3137, 1807), (3141, (-4938)), (3144, 2422), (3145, 3492), (3152, 1941), (3160, 356), (3168, (-1058)), (3176, (-460)), (3640, (-1227)), (3648, 3156), (3649, 1011), (3653, 114), (3656, (-251)), (3664, 322), (3672, (-1495)), (3680, 91), (3688, 815), (4160, 1085), (4164, (-4304)), (4168, 18092), (4176, (-3796)), (4184, 99), (4192, (-3901)), (4200, 1268), (4420, 1606), (4424, (-629)), (4432, 2428), (4440, 1830), (4448, (-3983)), (4456, (-1666)), (4680, 1100), (4688, (-602)), (4696, 3171), (4704, 3250), (4712, 2231), (5200, 1059), (5208, 437), (5216, (-883)), (5224, (-446)), (5720, (-1470)), (5728, 138), (5736, 680), (6240, (-1944)), (6248, (-802)), (6760, 2698)]

private def a386 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, (-8712)), (8, 10852), (10, (-6761)), (12, (-27007)), (18, 2820), (32, (-15095)), (34, 17991), (40, (-15973)), (50, 873), (72, 37663), (76, 11616), (96, (-23539)), (104, 23831), (112, (-26317)), (128, 11213), (130, (-4950)), (132, (-13677)), (140, 23902), (144, 946), (146, 25633), (148, 7483), (160, (-30947)), (176, 11321), (192, 19426), (196, (-1011)), (204, (-2555)), (208, 28386), (212, 3188), (224, 5227), (240, 30187)]

private def a387 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, 15544), (12, 23314), (16, (-3313)), (18, 4470), (20, 19973), (48, 33654), (50, (-18704)), (64, (-22503)), (68, 5044), (72, 1809), (76, (-3044)), (80, 14102), (96, (-19508)), (104, (-3870)), (112, 18449), (128, (-9620)), (130, (-40372)), (132, (-5103)), (136, 30654), (140, 40716), (146, 20219), (160, (-39)), (162, 5004), (168, (-5167)), (178, (-29828)), (192, 5379), (200, 1395), (224, 8818), (232, 4300)]

private def a388 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201256 (by decide +kernel) [(8, 21560), (10, (-29832)), (34, (-9607)), (40, 20817), (42, 37138), (48, (-24421)), (64, (-29912)), (68, 21295), (72, 31378), (80, (-12108)), (84, (-9491)), (96, (-3953)), (112, (-11407)), (128, 401), (130, 24561), (132, (-290)), (134, (-13761)), (136, 39792), (138, 6386), (144, (-13403)), (148, 4741), (160, (-1425)), (162, 8445), (176, 11397), (196, (-5159)), (212, 24077)]

private def a389 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201100 (by decide +kernel) [(8, 36151), (10, 25449), (12, 25449), (32, (-401)), (34, (-685)), (42, (-10492)), (50, (-8639)), (64, (-401)), (68, (-685)), (76, (-10492)), (84, (-8639)), (96, (-856)), (112, (-36935)), (128, 792), (130, 12473), (132, 12473), (136, 1150), (138, 6062), (140, 6062), (144, (-5)), (146, 21424), (148, 21424), (160, (-1722)), (162, 7108), (176, (-28)), (178, (-46102)), (192, (-1722)), (196, 7108), (208, (-28)), (212, (-46102))]

private def a390 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2133426 (by decide +kernel) [(4, (-16028)), (6, (-6227)), (32, (-41050)), (36, (-26014)), (40, (-32354)), (48, (-32354)), (56, 33605), (64, (-782)), (66, 13086), (68, 1280), (70, 20831), (72, 8174), (80, 8174), (88, (-922)), (96, 1066), (104, 132), (112, 132), (120, 2751), (128, (-782)), (130, 13086), (132, 1280), (134, 20831), (136, 8174), (144, 8174), (152, (-922)), (160, 1066), (168, 132), (176, 132), (184, 2751), (192, 279), (194, 27462), (200, 22677), (208, 22677), (216, 28907)]

private def a391 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(272, 12949), (273, 7802), (276, 30241), (280, 34517), (281, (-3842)), (288, (-7203)), (289, (-4340)), (292, (-16822)), (296, (-19200)), (297, 2137), (304, 149), (305, 2705), (312, 6030), (313, 2170), (320, (-5746)), (321, (-3462)), (324, (-13419)), (328, (-15317)), (329, 1705), (336, 187), (337, 3391), (344, 7559), (345, 2720), (352, (-336)), (353, (-6097)), (360, (-13589)), (361, (-4891)), (1040, (-12508)), (1044, (-5702)), (1048, 13921), (1056, (-454)), (1057, (-4588)), (1060, (-2282)), (1061, 1377), (1064, 6263), (1065, 3230), (1072, (-3149)), (1080, 8927), (1088, (-569)), (1089, (-5752)), (1092, (-1640)), (1093, (-547)), (1096, 6725), (1097, 3549), (1104, (-2826)), (1112, 8811), (1120, (-2607)), (1121, (-10098)), (1128, (-11156)), (1129, 14360), (1300, 2904), (1304, 4478), (1312, 5215), (1313, (-12574)), (1316, (-2293)), (1320, 3445), (1321, (-3985)), (1328, 1665), (1336, 1817), (1344, 5316), (1345, (-13489)), (1348, (-2874)), (1352, 4643), (1353, (-3809)), (1360, 1904), (1368, 911), (1377, (-2756)), (1385, (-9234)), (1560, 3111), (1568, (-647)), (1569, 162), (1572, 5438), (1573, 3301), (1576, (-5948)), (1584, 1827), (1592, (-8719)), (1600, 315), (1601, 703), (1604, 6492), (1605, 2950), (1608, (-7457)), (1616, 2175), (1624, (-9297)), (1632, (-8717)), (1633, (-6478)), (1640, (-33423)), (2080, 6958), (2084, 3172), (2088, (-7744)), (2096, 3733), (2104, (-5674)), (2112, 1023), (2113, 10340), (2116, (-3034)), (2117, 12113), (2120, (-6578)), (2121, (-3933)), (2128, 1450), (2129, 5617), (2136, 6205), (2137, (-7988)), (2144, (-409)), (2152, (-4193)), (2340, (-1615)), (2344, (-2491)), (2352, 541), (2360, (-6571)), (2368, (-3576)), (2369, 13121), (2372, 5167), (2376, (-9937)), (2377, 1035), (2385, 1533), (2393, 5137), (2400, (-2526)), (2408, 5053), (2600, (-1730)), (2608, 1120), (2616, 1303), (2624, (-6078)), (2625, (-3711)), (2628, (-10081)), (2629, 508), (2632, 13405), (2640, 4849), (2641, 3603), (2648, 18592), (2656, (-3346)), (2664, 8719), (3120, 1359), (3128, (-4511)), (3136, 1157), (3137, 4481), (3141, 1223), (3144, 3868), (3145, 2875), (3152, (-237)), (3160, 12), (3168, 132), (3176, (-1724)), (3640, (-1563)), (3648, 4950), (3649, (-6372)), (3653, 4097), (3656, 14831), (3664, (-268)), (3672, 1357), (3680, 1867), (3688, (-755)), (4160, 5550), (4164, 2530), (4168, (-6177)), (4176, 3558), (4184, (-4733)), (4192, (-907)), (4200, (-3138)), (4420, (-1288)), (4424, (-1987)), (4432, 861), (4440, (-6870)), (4448, (-2444)), (4456, 5660), (4680, (-1380)), (4688, 1519), (4704, (-3295)), (4712, 7994), (5200, 1704), (5208, (-5655)), (5216, 105), (5224, (-1879)), (5720, (-1960)), (5728, 1993), (5736, (-602)), (6240, (-3063)), (6248, 10166), (6760, 3523)]

private def a392 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6395436 (by decide +kernel) [(8, (-5456)), (10, 36111), (32, (-66726)), (34, (-10695)), (42, 2203), (48, (-24870)), (50, 36588), (64, (-1460)), (68, 23142), (72, (-5804)), (80, 2324), (84, (-2626)), (96, (-11439)), (112, 446), (128, (-1460)), (132, 23142), (136, (-5804)), (144, 2324), (148, (-2626)), (160, (-11439)), (176, 446), (196, 8487), (212, (-25219))]

private def a393 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 101740 (by decide +kernel) (colorLabel 27 0 1334441921931822130657633889341669376 0)

private def a394 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33955 (by decide +kernel) [(2, (-1971)), (4, 1971), (10, 37579), (20, (-37579)), (34, 10325), (36, (-10325)), (40, 31245), (42, 23431), (48, (-31245)), (52, (-23431)), (66, 10325), (68, (-10325)), (72, 31245), (74, 23431), (80, (-31245)), (84, (-23431)), (104, 13538), (106, 11697), (112, (-13538)), (116, (-11697))]

private def a395 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 5) (by decide) 1101 (by decide +kernel) [(2, 38880), (8, (-539)), (10, 29892), (12, (-23533)), (16, (-539)), (18, 29892), (20, (-23533)), (24, (-13908)), (26, 17004), (28, (-23171)), (32, (-539)), (34, 29892), (36, (-23533)), (40, (-13908)), (42, 17004), (44, (-23171)), (48, (-13908)), (50, 17004), (52, (-23171)), (56, (-20475)), (58, 10117), (60, (-23780))]

private def a396 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(4, (-1608)), (6, 30552), (16, (-28193)), (20, (-21323)), (24, 20587), (32, (-28193)), (36, (-21323)), (40, 20587), (48, (-3555)), (52, (-10304)), (56, 7753), (64, (-24102)), (66, 29243), (70, 15843), (72, 11816), (74, (-7502)), (80, (-24283)), (84, 7222), (88, 34391), (96, (-24283)), (100, 7222), (104, 34391), (116, 7), (120, 2520)]

private def a397 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(4, 17185), (6, (-8631)), (16, 23783), (20, 27777), (24, (-31157)), (32, 23783), (36, 27777), (40, (-31157)), (48, 4499), (52, 7603), (56, (-21290)), (64, 20902), (66, (-7332)), (70, (-2467)), (72, (-22234)), (74, (-6822)), (80, 14407), (84, 10537), (88, (-36035)), (96, 14407), (100, 10537), (104, (-36035)), (116, (-192)), (120, (-14529))]

private def a398 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(4, (-22469)), (6, 24407), (16, (-30969)), (20, (-19425)), (24, 12791), (32, (-30969)), (36, (-19425)), (40, 12791), (48, (-12118)), (52, (-3130)), (56, 28392), (64, (-38041)), (66, 15936), (70, 22761), (72, 11865), (74, 22079), (80, (-4153)), (84, (-3133)), (88, 28923), (96, (-4153)), (100, (-3133)), (104, 28923), (116, (-6258)), (120, 17971)]

private def a399 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(4, (-7519)), (6, (-30704)), (16, 33551), (20, 9355), (24, (-8818)), (32, 33551), (36, 9355), (40, (-8818)), (48, 5688), (52, 1811), (56, 19371), (64, (-4466)), (66, (-28540)), (70, (-31768)), (72, (-9086)), (74, 5693), (80, 19282), (84, (-6754)), (88, (-39320)), (96, 19282), (100, (-6754)), (104, (-39320)), (116, (-431)), (120, (-11056))]

private def a400 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33955 (by decide +kernel) [(2, 25713), (4, 25713), (6, 24262), (10, (-243)), (20, (-243)), (32, 15225), (34, 18899), (36, 18899), (38, 18331), (40, (-2839)), (42, (-5311)), (48, (-2839)), (52, (-5311)), (56, (-39755)), (64, 15225), (66, 18899), (68, 18899), (70, 18331), (72, (-2839)), (74, (-5311)), (80, (-2839)), (84, (-5311)), (88, (-39755)), (96, (-8665)), (102, 8622), (104, (-1060)), (106, 6282), (112, (-1060)), (116, 6282), (120, (-44587))]

private def a401 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 34028 (by decide +kernel) [(8, 43158), (10, 21534), (16, (-43158)), (20, (-21534)), (34, (-4428)), (36, 4428), (40, 12853), (42, 21192), (48, (-12853)), (52, (-21192)), (66, (-4428)), (68, 4428), (72, 12853), (74, 21192), (80, (-12853)), (84, (-21192)), (98, (-34729)), (100, 34729), (106, 14135), (116, (-14135))]

private def a402 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(4, 21660), (6, (-20495)), (16, 25973), (20, 31068), (24, (-18892)), (32, 25973), (36, 31068), (40, (-18892)), (48, 25000), (52, 3586), (56, (-36357)), (64, 34741), (66, (-8516)), (68, (-1)), (70, (-15001)), (72, (-12297)), (74, (-24008)), (80, 9023), (84, 39), (88, (-19301)), (96, 9023), (100, 39), (104, (-19301)), (116, (-68)), (120, (-4208))]

private def a403 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2132131 (by decide +kernel) (colorLabel 1 2 454086624466651976279283838689520655384085611293427324439657652626666816576 0) (by intro p; simp [colorLabel]) (by decide)

private def a404 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2133426 (by decide +kernel) (colorLabel 3 4 454087055819210581332630298969160530262354002871338464962739957379972988944 0) (by intro p; simp [colorLabel]) (by decide)

private def a405 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2167307 (by decide +kernel) (colorLabel 14 128 1773775778090953698914438151912865160384682653715397478817746501365940224 0) (by intro p; simp [colorLabel]) (by decide)

private def a406 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6395492 (by decide +kernel) (colorLabel 11 32 1773775778065336846349575367275153168005598634968775012865811313253744640 0) (by intro p; simp [colorLabel]) (by decide)

private def a407 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6394378 (by decide +kernel) (colorLabel 51 4 6928713314276740524633654734726543855768416919810039310278277812208912 0) (by intro p; simp [colorLabel]) (by decide)

private def a408 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2300499 (by decide +kernel) (colorLabel 14 128 1773775771483224460538346255095092855081734091784067898817457640210169856 0) (by intro p; simp [colorLabel]) (by decide)

private def a409 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2201260 (by decide +kernel) (colorLabel 244 0 26959948274088684427801710135503143289950215377779419005607905068288 0)

private def a410 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2132337 (by decide +kernel) (colorLabel 90 0 452313306904005341226867485760388436189282060551951971574935223802238402624 0)

private def a411 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6465472 (by decide +kernel) (colorLabel 128 16 1766874025138034557693457023903998937864025127968182519562400744117108736 0) (by intro p; simp [colorLabel]) (by decide)

private def a412 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2201172 (by decide +kernel) (colorLabel 114 0 7020812749091449816816628496830802799761604597337736356171874304 0)

private def a413 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2168333 (by decide +kernel) (colorLabel 13 0 1766874031744163135127383386565584262776211131679881778835402215953530880 0)

private def a414 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2200150 (by decide +kernel) (colorLabel 171 0 6607829671716515171224892994508091744534248225262985028151087120 0)

private def a415 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2198834 (by decide +kernel) (colorLabel 23 0 454079722713305445195398503879486805032292740946632326987247374385289363456 431359146674410236738056267589608537469453268084109688012152684675072)

private def a416 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2132131 (by decide +kernel) (colorLabel 3 0 482356608855670882167196255391920761922745257118784149194376659201506148352 0)

private def a417 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(2, 15899), (6, (-4904)), (16, (-16518)), (18, (-12936)), (24, 39341), (48, 40795), (56, (-21437)), (64, (-27448)), (66, (-1523)), (68, (-4321)), (70, 14413), (72, (-21348)), (80, (-4322)), (88, 17078), (96, (-9804)), (100, (-7996)), (104, 16278), (112, 5816), (120, (-854)), (128, (-27448)), (130, (-1523)), (132, (-4321)), (134, 14413), (136, (-21348)), (144, (-4322)), (152, 17078), (160, (-9804)), (164, (-7996)), (168, 16278), (176, 5816), (184, (-854)), (192, (-7217)), (196, 14583), (200, (-8839)), (224, (-96)), (228, (-19091)), (232, 22105)]

private def a418 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, 10797), (12, (-20450)), (16, (-11397)), (18, (-21467)), (20, (-1623)), (48, (-14883)), (50, 13647), (64, 13209), (68, 32349), (72, 20087), (76, (-9837)), (80, (-4204)), (96, (-37879)), (104, (-29202)), (112, 8414), (128, 715), (130, 41657), (132, (-9782)), (136, (-39291)), (140, 6396), (146, 18746), (160, (-123)), (162, 3882), (168, 20120), (178, (-9576)), (192, 2814), (200, 2445), (224, 2001), (232, 8355)]

private def a419 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, 35188), (8, 30590), (10, (-5944)), (12, (-25152)), (18, 21001), (32, (-21642)), (34, 17402), (40, (-3795)), (50, (-13155)), (72, (-20259)), (76, 8356), (96, (-17559)), (104, (-11694)), (112, 15580), (128, (-19222)), (130, 15069), (132, 6436), (140, 7610), (144, (-904)), (146, 10743), (148, 47247), (160, 1519), (176, (-2692)), (192, (-13758)), (196, (-2045)), (204, (-22982)), (208, 2878), (212, (-28229)), (224, (-1284)), (240, (-2835))]

private def a420 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, (-46612)), (12, (-20163)), (16, 30195), (18, 38937), (20, (-13800)), (48, (-455)), (50, 11090), (64, 8413), (68, (-18390)), (72, 12213), (76, 3889), (80, 11618), (96, 7068), (104, 1620), (112, 392), (128, (-27453)), (130, 16897), (132, 13133), (136, (-32599)), (140, (-7869)), (146, (-28547)), (160, 87), (162, (-7265)), (168, 25171), (178, 3738), (192, 2553), (200, (-4050)), (224, (-3915)), (232, 5346)]

private def a421 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201260 (by decide +kernel) [(8, 3264), (10, (-8092)), (32, 23905), (34, (-39878)), (40, (-9248)), (42, 16601), (48, (-11456)), (64, 41697), (68, 8376), (72, 37381), (80, (-26107)), (84, (-21817)), (96, (-8823)), (112, 37345), (128, (-21180)), (130, (-10326)), (132, (-9536)), (136, (-1438)), (138, (-18665)), (144, 3470), (148, 5964), (160, 823), (162, 12949), (176, 1158), (196, 14213), (212, 4206)]

private def a422 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(2, 31921), (6, 6568), (16, 3482), (18, 43832), (24, 33634), (48, (-27295)), (56, 7684), (64, (-11056)), (66, (-411)), (68, (-5083)), (70, (-4666)), (72, 11484), (80, 3468), (88, (-1385)), (96, 1618), (100, (-24705)), (104, 1050), (112, (-1558)), (120, (-8745)), (128, (-11056)), (130, (-411)), (132, (-5083)), (134, (-4666)), (136, 11484), (144, 3468), (152, (-1385)), (160, 1618), (164, (-24705)), (168, 1050), (176, (-1558)), (184, (-8745)), (192, (-11014)), (196, (-43081)), (200, 18208), (224, 835), (228, (-27154)), (232, (-2206))]

private def a423 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201260 (by decide +kernel) [(8, (-5203)), (10, (-19875)), (32, 33937), (34, 10008), (40, 2817), (42, (-4313)), (48, 27667), (64, 6155), (68, (-29278)), (72, (-31066)), (80, (-22323)), (84, (-41836)), (96, 4127), (112, (-6713)), (128, 13979), (130, 10043), (132, 17604), (136, (-11240)), (138, (-16152)), (144, 42404), (148, 16155), (160, 1344), (162, 662), (176, (-11071)), (196, (-13613)), (212, 746)]

private def a424 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(260, (-4925)), (272, (-17180)), (273, (-26948)), (276, (-9184)), (280, 26118), (281, 15507), (288, (-17180)), (289, (-26948)), (292, (-9184)), (296, 26118), (297, 15507), (304, (-6710)), (305, 5174), (312, 8815), (313, (-3810)), (320, (-17180)), (321, (-26948)), (324, (-9184)), (328, 26118), (329, 15507), (336, (-6710)), (337, 5174), (344, 8815), (345, (-3810)), (352, (-6710)), (353, 5174), (360, 8815), (361, (-3810)), (1040, (-1562)), (1044, (-3527)), (1048, 2536), (1056, (-13928)), (1057, (-8279)), (1060, (-1776)), (1061, (-248)), (1064, 6909), (1065, 10181), (1072, (-3160)), (1080, 5648), (1088, (-13928)), (1089, (-8279)), (1092, (-1776)), (1093, (-248)), (1096, 6909), (1097, 10181), (1104, (-3160)), (1112, 5648), (1120, 1701), (1121, 5415), (1128, (-1983)), (1129, 4488), (1300, (-1334)), (1304, 1829), (1312, (-1776)), (1313, (-248)), (1316, (-1672)), (1320, 1758), (1321, (-7001)), (1328, (-1489)), (1336, (-2296)), (1344, (-1776)), (1345, (-248)), (1348, (-1672)), (1352, 1758), (1353, (-7001)), (1360, (-1489)), (1368, (-2296)), (1377, (-3065)), (1385, 5974), (1560, (-5693)), (1568, 6909), (1569, 10181), (1572, 1758), (1573, (-7001)), (1576, 5166), (1584, (-272)), (1592, 5133), (1600, 6909), (1601, 10181), (1604, 1758), (1605, (-7001)), (1608, 5166), (1616, (-272)), (1624, 5133), (1632, (-2509)), (1633, (-3628)), (1640, 211), (2080, (-1562)), (2084, (-3527)), (2088, 2536), (2096, (-3160)), (2104, 5648), (2112, (-13928)), (2113, (-8279)), (2116, (-1776)), (2117, (-248)), (2120, 6909), (2121, 10181), (2128, 1701), (2129, 5415), (2136, (-1983)), (2137, 4488), (2144, (-3160)), (2152, 5648), (2340, (-1334)), (2344, 1829), (2352, (-1489)), (2360, (-2296)), (2368, (-1776)), (2369, (-248)), (2372, (-1672)), (2376, 1758), (2377, (-7001)), (2385, (-3065)), (2393, 5974), (2400, (-1489)), (2408, (-2296)), (2600, (-5693)), (2608, (-272)), (2616, 5133), (2624, 6909), (2625, 10181), (2628, 1758), (2629, (-7001)), (2632, 5166), (2640, (-2509)), (2641, (-3628)), (2648, 211), (2656, (-272)), (2664, 5133), (3120, (-1053)), (3128, 5152), (3136, 1701), (3137, 5415), (3141, (-3065)), (3144, (-2509)), (3145, (-3628)), (3152, (-3692)), (3160, 5051), (3168, (-3692)), (3176, 5051), (3640, (-604)), (3648, (-1983)), (3649, 4488), (3653, 5974), (3656, 211), (3664, 5051), (3672, 1859), (3680, 5051), (3688, 1859), (4160, (-1562)), (4164, (-3527)), (4168, 2536), (4176, (-3160)), (4184, 5648), (4192, (-3160)), (4200, 5648), (4420, (-1334)), (4424, 1829), (4432, (-1489)), (4440, (-2296)), (4448, (-1489)), (4456, (-2296)), (4680, (-5693)), (4688, (-272)), (4696, 5133), (4704, (-272)), (4712, 5133), (5200, (-1053)), (5208, 5152), (5216, (-3692)), (5224, 5051), (5720, (-604)), (5728, 5051), (5736, 1859), (6240, (-1053)), (6248, 5152), (6760, (-604))]

private def a425 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 5) (by decide) 1101 (by decide +kernel) [(2, 36658), (8, 8711), (10, 29188), (12, (-33396)), (16, 8711), (18, 29188), (20, (-33396)), (24, (-5062)), (28, (-28578)), (32, 8711), (34, 29188), (36, (-33396)), (40, (-5062)), (44, (-28578)), (48, (-5062)), (52, (-28578))]

private def a426 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(272, (-1874)), (273, 10471), (276, (-3074)), (280, 9427), (281, (-8939)), (288, 5170), (289, (-28882)), (292, 8480), (296, (-26002)), (297, 24657), (304, 13516), (305, (-5628)), (312, (-797)), (313, (-5453)), (320, (-3296)), (321, 18411), (324, (-5405)), (328, 16575), (329, (-15717)), (336, (-21203)), (337, 8829), (344, 1250), (345, 8555), (352, 7687), (353, (-3201)), (360, (-453)), (361, (-3102)), (1040, (-568)), (1044, (-2960)), (1048, 685), (1056, 23336), (1057, (-8783)), (1060, 705), (1061, (-996)), (1064, 17018), (1065, 5969), (1072, 3486), (1080, (-3603)), (1088, (-36609)), (1089, 13778), (1092, (-2011)), (1093, (-1617)), (1096, (-10098)), (1097, (-955)), (1104, (-1339)), (1112, (-1437)), (1120, (-938)), (1121, 1015), (1128, 2187), (1129, 216), (1300, 1760), (1304, (-3509)), (1312, 2029), (1313, 3656), (1316, 2081), (1320, 958), (1321, (-5388)), (1328, 1499), (1336, (-375)), (1344, (-2278)), (1345, (-2556)), (1348, (-3264)), (1352, (-1089)), (1353, 3515), (1360, 303), (1368, 2636), (1377, (-3716)), (1385, 812), (1560, (-2206)), (1568, (-7267)), (1569, (-6334)), (1572, 353), (1573, 1835), (1576, 2735), (1584, 1257), (1592, 14676), (1600, (-5199)), (1601, 1528), (1604, (-967)), (1605, 2058), (1608, (-4290)), (1616, (-1886)), (1624, (-7136)), (1632, (-1043)), (1633, 2568), (1640, 4190), (2080, 1566), (2084, 8163), (2088, (-1890)), (2096, (-2556)), (2104, 6769), (2112, 13273), (2113, (-4995)), (2116, 1573), (2117, 3552), (2120, (-11819)), (2121, (-7497)), (2128, 2586), (2129, (-2799)), (2136, (-6032)), (2137, (-597)), (2144, (-3366)), (2152, 7132), (2340, (-4853)), (2344, 9679), (2352, (-2385)), (2360, (-3371)), (2368, (-18)), (2369, (-2039)), (2372, 1183), (2376, 9), (2377, 3330), (2385, 10250), (2393, (-2240)), (2400, (-2586)), (2408, (-2866)), (2600, 6085), (2608, 1132), (2616, (-8568)), (2624, 17365), (2625, 7289), (2628, 736), (2629, (-5351)), (2632, 1556), (2640, 2877), (2641, (-7084)), (2648, (-11557)), (2656, 604), (2664, (-12230)), (3120, (-1092)), (3128, 1389), (3136, (-1648)), (3137, 1784), (3141, (-6534)), (3144, (-1834)), (3145, 4515), (3152, 1188), (3160, (-1000)), (3168, (-3276)), (3176, (-3758)), (3640, 198), (3648, 3845), (3649, 381), (3653, 1428), (3656, 7367), (3664, 3453), (3672, (-1699)), (3680, (-3010)), (3688, 4687), (4160, (-998)), (4164, (-5204)), (4168, 1205), (4176, (-120)), (4184, (-3530)), (4192, 3895), (4200, (-5332)), (4420, 3094), (4424, (-6170)), (4432, 1087), (4440, 3241), (4448, 2082), (4456, 735), (4680, (-3879)), (4688, (-1861)), (4696, (-2446)), (4704, 754), (4712, 15704), (5200, 1712), (5208, (-2179)), (5216, 2089), (5224, 4010), (5720, (-310)), (5728, 304), (5736, (-2988)), (6240, (-621)), (6248, 790), (6760, 112)]

private def a427 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6395564 (by decide +kernel) [(8, (-18005)), (10, 43638), (32, 34880), (34, 29974), (42, (-6880)), (48, (-53846)), (64, (-12690)), (68, (-15318)), (72, 3664), (80, 157), (84, (-5046)), (96, 3309), (112, 5791), (128, (-12690)), (132, (-15318)), (136, 3664), (144, 157), (148, (-5046)), (160, 3309), (176, 5791), (196, 41850), (212, (-441))]

private def a428 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201100 (by decide +kernel) [(8, 5974), (10, (-16816)), (12, (-16816)), (32, (-11117)), (34, (-11584)), (42, 36991), (48, 18670), (50, (-34819)), (64, (-11117)), (68, (-11584)), (76, 36991), (80, 18670), (84, (-34819)), (96, 24667), (112, (-19763)), (128, 24747), (130, 6039), (132, 6039), (136, 1316), (138, 19764), (140, 19764), (144, (-398)), (146, 11586), (148, 11586), (160, (-3563)), (162, (-1259)), (176, 5), (178, 11408), (192, (-3563)), (196, (-1259)), (208, 5), (212, 11408)]

private def a429 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, (-2196)), (12, 25256), (16, (-6131)), (18, (-2361)), (20, (-24967)), (48, (-14851)), (50, (-23125)), (64, 22835), (68, (-3525)), (72, 14720), (76, 32381), (80, (-22448)), (96, (-13348)), (104, 2723), (112, (-15500)), (128, (-32726)), (130, 16876), (132, 35129), (136, 14337), (140, (-23456)), (146, 18439), (160, 27), (162, 18247), (168, (-3850)), (178, (-20721)), (192, (-4622)), (200, 201), (224, (-2573)), (232, (-26757))]

private def a430 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1118 (by decide +kernel) [(544, (-30849)), (545, (-9126)), (548, 463), (549, 9990), (552, (-4614)), (560, (-2982)), (561, (-10745)), (576, 30849), (577, 9126), (580, (-463)), (581, (-9990)), (584, 4614), (592, 2982), (593, 10745), (1056, (-30849)), (1057, (-9126)), (1060, 463), (1061, 9990), (1064, (-2982)), (1065, (-10745)), (1072, (-4614)), (1088, 30849), (1089, 9126), (1092, (-463)), (1093, (-9990)), (1096, 2982), (1097, 10745), (1104, 4614), (1568, (-2545)), (1569, 3566), (1572, (-261)), (1573, 7975), (1576, (-1838)), (1584, (-1838)), (1600, 2545), (1601, (-3566)), (1604, 261), (1605, (-7975)), (1608, 1838), (1616, 1838), (2080, (-9200)), (2084, (-12421)), (2088, 3830), (2096, 3830), (2116, 6889), (2117, 30156), (2120, 14128), (2121, 5749), (2128, 14128), (2129, 5749), (2148, (-12770)), (2340, (-8016)), (2344, (-2178)), (2352, (-2178)), (2368, (-6889)), (2369, (-30156)), (2376, (-8466)), (2377, 10320), (2384, (-8466)), (2385, 10320), (2404, (-6168)), (2600, 529), (2608, (-1352)), (2624, (-14128)), (2625, (-5749)), (2628, 8466), (2629, (-10320)), (2660, (-3551)), (3120, 529), (3136, (-14128)), (3137, (-5749)), (3140, 8466), (3141, (-10320)), (3172, (-3551)), (4160, 9200), (4164, 12421), (4168, (-3830)), (4176, (-3830)), (4196, 12770), (4420, 8016), (4424, 2178), (4432, 2178), (4452, 6168), (4680, (-529)), (4688, 1352), (4708, 3551), (5200, (-529)), (5220, 3551)]

private def a431 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(260, 18863), (272, (-12082)), (273, 15528), (276, 11618), (280, 18244), (281, (-812)), (288, (-12082)), (289, 15528), (292, 11618), (296, 18244), (297, (-812)), (304, (-6739)), (305, (-5550)), (312, (-759)), (313, 1192), (320, (-12082)), (321, 15528), (324, 11618), (328, 18244), (329, (-812)), (336, (-6739)), (337, (-5550)), (344, (-759)), (345, 1192), (352, (-6739)), (353, (-5550)), (360, (-759)), (361, 1192), (1040, 7091), (1044, 5086), (1048, (-19882)), (1056, (-8305)), (1057, 7048), (1060, (-590)), (1061, 2126), (1064, (-6972)), (1065, (-6935)), (1072, 360), (1080, 1565), (1088, (-8305)), (1089, 7048), (1092, (-590)), (1093, 2126), (1096, (-6972)), (1097, (-6935)), (1104, 360), (1112, 1565), (1120, 10532), (1121, (-3036)), (1128, (-1966)), (1129, (-3647)), (1300, 6102), (1304, 11502), (1312, (-590)), (1313, 2126), (1316, (-3357)), (1320, 387), (1321, 3851), (1328, (-4025)), (1336, 2088), (1344, (-590)), (1345, 2126), (1348, (-3357)), (1352, 387), (1353, 3851), (1360, (-4025)), (1368, 2088), (1377, (-7219)), (1385, 14352), (1560, (-6385)), (1568, (-6972)), (1569, (-6935)), (1572, 387), (1573, 3851), (1576, 9703), (1584, (-5044)), (1592, (-8526)), (1600, (-6972)), (1601, (-6935)), (1604, 387), (1605, 3851), (1608, 9703), (1616, (-5044)), (1624, (-8526)), (1632, 2774), (1633, (-21356)), (1640, 4224), (2080, 7091), (2084, 5086), (2088, (-19882)), (2096, 360), (2104, 1565), (2112, (-8305)), (2113, 7048), (2116, (-590)), (2117, 2126), (2120, (-6972)), (2121, (-6935)), (2128, 10532), (2129, (-3036)), (2136, (-1966)), (2137, (-3647)), (2144, 360), (2152, 1565), (2340, 6102), (2344, 11502), (2352, (-4025)), (2360, 2088), (2368, (-590)), (2369, 2126), (2372, (-3357)), (2376, 387), (2377, 3851), (2385, (-7219)), (2393, 14352), (2400, (-4025)), (2408, 2088), (2600, (-6385)), (2608, (-5044)), (2616, (-8526)), (2624, (-6972)), (2625, (-6935)), (2628, 387), (2629, 3851), (2632, 9703), (2640, 2774), (2641, (-21356)), (2648, 4224), (2656, (-5044)), (2664, (-8526)), (3120, (-1178)), (3128, 700), (3136, 10532), (3137, (-3036)), (3141, (-7219)), (3144, 2774), (3145, (-21356)), (3152, (-1223)), (3160, (-2791)), (3168, (-1223)), (3176, (-2791)), (3640, (-1438)), (3648, (-1966)), (3649, (-3647)), (3653, 14352), (3656, 4224), (3664, (-2791)), (3672, 1180), (3680, (-2791)), (3688, 1180), (4160, 7091), (4164, 5086), (4168, (-19882)), (4176, 360), (4184, 1565), (4192, 360), (4200, 1565), (4420, 6102), (4424, 11502), (4432, (-4025)), (4440, 2088), (4448, (-4025)), (4456, 2088), (4680, (-6385)), (4688, (-5044)), (4696, (-8526)), (4704, (-5044)), (4712, (-8526)), (5200, (-1178)), (5208, 700), (5216, (-1223)), (5224, (-2791)), (5720, (-1438)), (5728, (-2791)), (5736, 1180), (6240, (-1178)), (6248, 700), (6760, (-1438))]

private def a432 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168489 (by decide +kernel) [(2, (-3867)), (6, 29491), (8, 50620), (10, (-432)), (32, 11084), (34, 9471), (40, (-1394)), (48, 3735), (72, (-28521)), (96, (-5599)), (104, 5234), (112, (-10789)), (128, (-8779)), (132, (-33337)), (134, (-169)), (136, 4227), (144, (-9392)), (148, 9808), (176, (-3520)), (192, 511), (196, 23290), (200, (-49898)), (208, (-1041)), (212, (-24812)), (240, 16835)]

private def a433 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201100 (by decide +kernel) [(10, 1132), (12, (-1132)), (32, (-14769)), (34, (-42765)), (42, (-11127)), (48, (-594)), (50, 8556), (64, 14769), (68, 42765), (76, 11127), (80, 594), (84, (-8556)), (130, 24144), (132, (-24144)), (138, (-6964)), (140, 6964), (146, (-26777)), (148, 26777), (160, (-6051)), (162, 9050), (176, (-40)), (178, (-35881)), (192, 6051), (196, (-9050)), (208, 40), (212, 35881)]

private def a434 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, 431), (8, (-12682)), (10, (-6931)), (12, (-25598)), (18, 24704), (32, 5936), (34, (-7990)), (40, (-21935)), (50, 5323), (72, (-10838)), (76, (-8142)), (96, (-14587)), (104, 6834), (112, 27737), (128, (-12828)), (130, (-49396)), (132, (-10840)), (140, (-8111)), (144, 653), (146, (-16837)), (148, 5127), (160, 20544), (176, (-6428)), (192, (-24344)), (196, 20189), (204, 18209), (208, (-14786)), (212, 22414), (224, (-27493)), (240, 18280)]

private def a435 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2133426 (by decide +kernel) [(4, 35777), (6, 29140), (32, (-35272)), (36, (-15794)), (40, (-15384)), (48, (-15384)), (56, (-22561)), (64, 2684), (66, (-18312)), (68, (-8955)), (70, (-15685)), (72, 11106), (80, 11106), (88, 36004), (96, (-14050)), (104, 2751), (112, 2751), (120, (-7853)), (128, 2684), (130, (-18312)), (132, (-8955)), (134, (-15685)), (136, 11106), (144, 11106), (152, 36004), (160, (-14050)), (168, 2751), (176, 2751), (184, (-7853)), (192, 525), (194, (-13742)), (200, 219), (208, 219), (216, 15300)]

private def a436 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2165097 (by decide +kernel) [(2, (-63586)), (6, (-19716)), (8, (-11261)), (10, 29147), (16, (-11261)), (18, 29147), (24, (-8968)), (40, 14638), (48, 14638), (56, (-5639)), (72, 14638), (80, 14638), (88, (-5639)), (104, 21048), (112, 21048), (120, 22078), (128, (-807)), (132, 2804), (134, 16264), (136, 966), (144, 966), (160, 6789), (164, (-15288)), (168, 2339), (176, 2339), (192, 6789), (196, (-15288)), (200, 2339), (208, 2339), (224, 886), (228, 19377), (232, (-2011)), (240, (-2011))]

private def a437 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2202338 (by decide +kernel) [(4, (-17106)), (6, 32765), (16, 28095), (20, (-26423)), (48, (-4777)), (64, 490), (68, (-10484)), (72, (-10344)), (80, (-10679)), (96, 36791), (104, (-611)), (112, 15907), (128, 1117), (130, 9208), (134, 340), (136, 391), (138, (-28157)), (144, (-56975)), (160, 6814), (168, 25882), (176, 7506), (200, (-13764)), (232, (-9898))]

private def a438 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2198834 (by decide +kernel) [(4, (-51797)), (6, (-6167)), (32, (-2601)), (36, (-995)), (40, (-15674)), (48, 22481), (56, (-10522)), (64, (-2601)), (68, (-995)), (72, (-15674)), (80, 22481), (88, (-10522)), (96, (-22810)), (104, 6501), (112, 4052), (120, 3501), (128, (-26628)), (130, 32272), (134, (-11496)), (136, (-10858)), (144, 474), (146, 22606), (152, 30187), (160, (-2320)), (168, 23127), (176, 11587), (184, 9395), (192, (-2320)), (200, 23127), (208, 11587), (216, 9395)]

private def a439 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(260, (-4132)), (272, 10171), (273, (-11664)), (276, (-11049)), (280, 7495), (281, (-5853)), (288, 10171), (289, (-11664)), (292, (-11049)), (296, 7495), (297, (-5853)), (304, (-4463)), (305, 3675), (312, 1627), (313, (-3055)), (320, 10171), (321, (-11664)), (324, (-11049)), (328, 7495), (329, (-5853)), (336, (-4463)), (337, 3675), (344, 1627), (345, (-3055)), (352, (-4463)), (353, 3675), (360, 1627), (361, (-3055)), (1040, 7014), (1044, 7329), (1048, (-17029)), (1056, 25758), (1057, (-18728)), (1060, (-6833)), (1061, 11243), (1064, (-4825)), (1065, (-3343)), (1072, (-2015)), (1080, (-2710)), (1088, 25758), (1089, (-18728)), (1092, (-6833)), (1093, 11243), (1096, (-4825)), (1097, (-3343)), (1104, (-2015)), (1112, (-2710)), (1120, (-5053)), (1121, 9218), (1128, 4001), (1129, 15125), (1300, (-3779)), (1304, 1191), (1312, (-6833)), (1313, 11243), (1316, (-3498)), (1320, 930), (1321, (-1371)), (1328, 2730), (1336, 2978), (1344, (-6833)), (1345, 11243), (1348, (-3498)), (1352, 930), (1353, (-1371)), (1360, 2730), (1368, 2978), (1377, (-3872)), (1385, 363), (1560, 12603), (1568, (-4825)), (1569, (-3343)), (1572, 930), (1573, (-1371)), (1576, 6688), (1584, (-2493)), (1592, (-10452)), (1600, (-4825)), (1601, (-3343)), (1604, 930), (1605, (-1371)), (1608, 6688), (1616, (-2493)), (1624, (-10452)), (1632, 2578), (1633, (-1533)), (1640, (-9052)), (2080, 7014), (2084, 7329), (2088, (-17029)), (2096, (-2015)), (2104, (-2710)), (2112, 25758), (2113, (-18728)), (2116, (-6833)), (2117, 11243), (2120, (-4825)), (2121, (-3343)), (2128, (-5053)), (2129, 9218), (2136, 4001), (2137, 15125), (2144, (-2015)), (2152, (-2710)), (2340, (-3779)), (2344, 1191), (2352, 2730), (2360, 2978), (2368, (-6833)), (2369, 11243), (2372, (-3498)), (2376, 930), (2377, (-1371)), (2385, (-3872)), (2393, 363), (2400, 2730), (2408, 2978), (2600, 12603), (2608, (-2493)), (2616, (-10452)), (2624, (-4825)), (2625, (-3343)), (2628, 930), (2629, (-1371)), (2632, 6688), (2640, 2578), (2641, (-1533)), (2648, (-9052)), (2656, (-2493)), (2664, (-10452)), (3120, 88), (3128, 2696), (3136, (-5053)), (3137, 9218), (3141, (-3872)), (3144, 2578), (3145, (-1533)), (3152, 1124), (3160, (-984)), (3168, 1124), (3176, (-984)), (3640, (-1041)), (3648, 4001), (3649, 15125), (3653, 363), (3656, (-9052)), (3664, (-984)), (3672, 3442), (3680, (-984)), (3688, 3442), (4160, 7014), (4164, 7329), (4168, (-17029)), (4176, (-2015)), (4184, (-2710)), (4192, (-2015)), (4200, (-2710)), (4420, (-3779)), (4424, 1191), (4432, 2730), (4440, 2978), (4448, 2730), (4456, 2978), (4680, 12603), (4688, (-2493)), (4696, (-10452)), (4704, (-2493)), (4712, (-10452)), (5200, 88), (5208, 2696), (5216, 1124), (5224, (-984)), (5720, (-1041)), (5728, (-984)), (5736, 3442), (6240, 88), (6248, 2696), (6760, (-1041))]

private def a440 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132141 (by decide +kernel) [(2, 59948), (8, (-1819)), (10, (-980)), (24, (-13919)), (40, (-13919)), (56, (-12774)), (64, (-3905)), (66, 9334), (68, (-5193)), (72, (-37638)), (80, 942), (84, (-5240)), (88, (-10304)), (96, 942), (100, (-5240)), (104, (-10304)), (112, (-31687)), (116, 1387), (120, (-5173)), (128, (-3905)), (130, 9334), (132, (-5193)), (136, (-37638)), (144, 942), (148, (-5240)), (152, (-10304)), (160, 942), (164, (-5240)), (168, (-10304)), (176, (-31687)), (180, 1387), (184, (-5173)), (196, 8343), (212, 5028), (228, 5028), (244, 5981)]

private def a441 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(260, 33693), (272, (-2736)), (273, (-13130)), (276, (-7267)), (280, (-9174)), (281, 12017), (288, (-2736)), (289, (-13130)), (292, (-7267)), (296, (-9174)), (297, 12017), (304, (-14149)), (305, 8993), (312, (-2288)), (313, 9458), (320, (-2736)), (321, (-13130)), (324, (-7267)), (328, (-9174)), (329, 12017), (336, (-14149)), (337, 8993), (344, (-2288)), (345, 9458), (352, (-14149)), (353, 8993), (360, (-2288)), (361, 9458), (1040, 788), (1044, 7253), (1048, 1042), (1056, 9023), (1057, 10374), (1060, 4430), (1061, 949), (1064, 3150), (1065, (-21278)), (1072, (-1052)), (1080, 2580), (1088, 9023), (1089, 10374), (1092, 4430), (1093, 949), (1096, 3150), (1097, (-21278)), (1104, (-1052)), (1112, 2580), (1120, 5314), (1121, 6441), (1128, (-3062)), (1129, (-3453)), (1300, (-5726)), (1304, 1572), (1312, 4430), (1313, 949), (1316, 2374), (1320, (-2632)), (1321, 960), (1328, (-3077)), (1336, 3008), (1344, 4430), (1345, 949), (1348, 2374), (1352, (-2632)), (1353, 960), (1360, (-3077)), (1368, 3008), (1377, 4609), (1385, (-450)), (1560, (-5519)), (1568, 3150), (1569, (-21278)), (1572, (-2632)), (1573, 960), (1576, 15190), (1584, (-3984)), (1592, 8653), (1600, 3150), (1601, (-21278)), (1604, (-2632)), (1605, 960), (1608, 15190), (1616, (-3984)), (1624, 8653), (1632, 1429), (1633, 10322), (1640, 420), (2080, 788), (2084, 7253), (2088, 1042), (2096, (-1052)), (2104, 2580), (2112, 9023), (2113, 10374), (2116, 4430), (2117, 949), (2120, 3150), (2121, (-21278)), (2128, 5314), (2129, 6441), (2136, (-3062)), (2137, (-3453)), (2144, (-1052)), (2152, 2580), (2340, (-5726)), (2344, 1572), (2352, (-3077)), (2360, 3008), (2368, 4430), (2369, 949), (2372, 2374), (2376, (-2632)), (2377, 960), (2385, 4609), (2393, (-450)), (2400, (-3077)), (2408, 3008), (2600, (-5519)), (2608, (-3984)), (2616, 8653), (2624, 3150), (2625, (-21278)), (2628, (-2632)), (2629, 960), (2632, 15190), (2640, 1429), (2641, 10322), (2648, 420), (2656, (-3984)), (2664, 8653), (3120, 908), (3128, (-1585)), (3136, 5314), (3137, 6441), (3141, 4609), (3144, 1429), (3145, 10322), (3152, (-4291)), (3160, 1293), (3168, (-4291)), (3176, 1293), (3640, (-4461)), (3648, (-3062)), (3649, (-3453)), (3653, (-450)), (3656, 420), (3664, 1293), (3672, (-9491)), (3680, 1293), (3688, (-9491)), (4160, 788), (4164, 7253), (4168, 1042), (4176, (-1052)), (4184, 2580), (4192, (-1052)), (4200, 2580), (4420, (-5726)), (4424, 1572), (4432, (-3077)), (4440, 3008), (4448, (-3077)), (4456, 3008), (4680, (-5519)), (4688, (-3984)), (4696, 8653), (4704, (-3984)), (4712, 8653), (5200, 908), (5208, (-1585)), (5216, (-4291)), (5224, 1293), (5720, (-4461)), (5728, 1293), (5736, (-9491)), (6240, 908), (6248, (-1585)), (6760, (-4461))]

private def a442 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36076 (by decide +kernel) (colorLabel 37 0 1334440654611277319288309053866968064 0)

private def a443 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 5) (by decide) 1118 (by decide +kernel) [(4, 51756), (8, (-51756)), (20, 30061), (24, (-30061)), (36, 30061), (40, (-30061)), (52, 22672), (56, (-22672))]

private def a444 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33965 (by decide +kernel) [(2, 6159), (8, (-14317)), (10, (-16415)), (24, (-8069)), (32, (-11569)), (34, (-3928)), (36, (-16205)), (40, (-40237)), (42, (-4885)), (48, 29275), (52, 23221), (56, 27398), (64, (-11569)), (66, (-3928)), (68, (-16205)), (72, (-40237)), (74, (-4885)), (80, 29275), (84, 23221), (88, 27398), (98, (-15268)), (100, 21523), (106, (-4209)), (116, (-16961)), (120, 4182)]

private def a445 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33955 (by decide +kernel) [(2, (-13933)), (4, (-13933)), (6, (-32947)), (10, 26421), (20, 26421), (32, (-33728)), (34, (-10069)), (36, (-10069)), (38, (-15416)), (40, (-606)), (42, 11753), (48, (-606)), (52, 11753), (56, 22864), (64, (-33728)), (66, (-10069)), (68, (-10069)), (70, (-15416)), (72, (-606)), (74, 11753), (80, (-606)), (84, 11753), (88, 22864), (96, (-40283)), (102, (-8096)), (104, (-10688)), (106, (-6221)), (112, (-10688)), (116, (-6221)), (120, 19504)]

private def a446 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33965 (by decide +kernel) [(2, (-20063)), (8, 36499), (10, (-861)), (24, 34603), (32, 11209), (34, (-28180)), (36, 1171), (40, 24039), (42, 20599), (48, (-2674)), (52, (-15495)), (56, (-15979)), (64, 11209), (66, (-28180)), (68, 1171), (72, 24039), (74, 20599), (80, (-2674)), (84, (-15495)), (88, (-15979)), (98, 2077), (100, (-39300)), (106, (-5976)), (116, 4099), (120, 24781)]

private def a447 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36076 (by decide +kernel) [(16, (-26284)), (20, (-48138)), (24, (-989)), (32, 26284), (36, 48138), (40, 989), (80, (-44504)), (84, 1809), (88, (-2653)), (96, 44504), (100, (-1809)), (104, 2653)]

private def a448 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33955 (by decide +kernel) [(2, (-13655)), (4, (-13655)), (6, (-27630)), (10, 15565), (20, 15565), (32, (-39775)), (34, (-10353)), (36, (-10353)), (38, (-15356)), (40, (-859)), (42, 17128), (48, (-859)), (52, 17128), (56, 35617), (64, (-39775)), (66, (-10353)), (68, (-10353)), (70, (-15356)), (72, (-859)), (74, 17128), (80, (-859)), (84, 17128), (88, 35617), (96, 10221), (102, (-10172)), (104, (-11086)), (106, (-6201)), (112, (-11086)), (116, (-6201)), (120, 8397)]

private def a449 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33965 (by decide +kernel) [(2, 16448), (8, 9797), (10, 20321), (24, (-24625)), (32, 22948), (34, 20006), (36, 10263), (40, 29009), (42, 14571), (48, (-23717)), (52, (-27242)), (56, (-26388)), (64, 22948), (66, 20006), (68, 10263), (72, 29009), (74, 14571), (80, (-23717)), (84, (-27242)), (88, (-26388)), (98, 13547), (100, (-6524)), (106, 6182), (116, (-11038)), (120, (-7343))]

private def a450 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 5) (by decide) 1118 (by decide +kernel) [(16, (-41458)), (18, (-38182)), (20, (-26296)), (24, (-26296)), (28, (-20986)), (32, 41458), (34, 38182), (36, 26296), (40, 26296), (44, 20986)]

private def a451 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(16, 50273), (20, 22981), (24, 25450), (32, (-50273)), (36, (-22981)), (40, (-25450)), (80, 30385), (84, 7255), (88, 17914), (96, (-30385)), (100, (-7255)), (104, (-17914))]

private def a452 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33965 (by decide +kernel) [(2, 35826), (8, (-15335)), (10, (-7992)), (24, (-14956)), (32, 16597), (34, 22105), (36, (-26334)), (40, (-13377)), (42, 11666), (48, 27258), (52, (-15845)), (56, 8925), (64, 16597), (66, 22105), (68, (-26334)), (72, (-13377)), (74, 11666), (80, 27258), (84, (-15845)), (88, 8925), (98, (-21448)), (100, 8540), (106, 23760), (116, (-35298)), (120, (-12559))]

private def a453 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2168489 (by decide +kernel) (colorLabel 200 32 6928712875482220815659700652923974418414204379986882019706633243852868 0) (by intro p; simp [colorLabel]) (by decide)

private def a454 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6463056 (by decide +kernel) (colorLabel 141 64 1773775771483218183436610866964780581387820459149619474250027458487451648 0) (by intro p; simp [colorLabel]) (by decide)

private def a455 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6463056 (by decide +kernel) (colorLabel 50 64 1773775771484831398582977927196903695786580680762026582195893399792386048 0) (by intro p; simp [colorLabel]) (by decide)

private def a456 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6462984 (by decide +kernel) (colorLabel 32 200 1773775771073448982054785914252723558465371536110792630150132899552187648 0) (by intro p; simp [colorLabel]) (by decide)

private def a457 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2300499 (by decide +kernel) (colorLabel 121 128 26960358049567167613997420949258775315221245082197388832652541296724 0) (by intro p; simp [colorLabel]) (by decide)

private def a458 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2201260 (by decide +kernel) (colorLabel 149 0 412989354478166609591180098405342412584600564964836255050237184 0)

private def a459 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2201260 (by decide +kernel) (colorLabel 149 0 412983077376437068916966947357059703410160255420285512644035584 0)

private def a460 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2200150 (by decide +kernel) (colorLabel 242 0 1766847071360408835969857056045045775507386704639273395163187544155295760 411376139330301510561043040837868249387219684681043327343132672)

private def a461 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2201100 (by decide +kernel) (colorLabel 104 0 1766847071797590141015114636295505268209479197014983517822752250356831232 0)

private def a462 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 6395492 (by decide +kernel) (colorLabel 43 0 1766847065189860902637147631358756021823166067274388257273213392371318784 0)

private def a463 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, (-4904)), (8, 4136), (10, (-15862)), (12, (-3629)), (18, (-49125)), (32, 28256), (34, 1420), (40, (-1503)), (48, (-13353)), (50, 7004), (72, (-176)), (76, (-43903)), (96, 1580), (104, 12474), (112, 5167), (128, 2415), (130, (-13820)), (132, (-4589)), (140, 44362), (144, (-14671)), (146, (-1126)), (148, 9280), (160, 1930), (176, 13336), (192, (-9443)), (196, (-296)), (204, (-2025)), (208, (-7547)), (212, 36254), (224, 1071), (240, 1581)]

private def a464 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, (-13491)), (12, 24098), (16, 36095), (18, (-7836)), (20, 22548), (48, 11798), (50, 16068), (64, (-1631)), (68, (-3019)), (72, (-23163)), (76, 1757), (80, 11322), (96, (-10441)), (104, (-50200)), (112, 5384), (128, 4741), (130, 2671), (132, 22967), (136, 6817), (140, (-20438)), (146, (-15663)), (160, 436), (162, (-18468)), (168, 18459), (178, 4626), (192, (-12361)), (200, 1708), (224, (-1441)), (232, 38753)]

private def a465 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2202338 (by decide +kernel) [(4, 4824), (6, (-33639)), (16, (-28962)), (20, 22102), (48, (-16289)), (64, 12601), (68, (-30755)), (72, (-5781)), (80, 7135), (96, 15013), (104, (-7658)), (112, (-19550)), (128, 20603), (130, 1296), (134, 24106), (136, (-1018)), (138, 57039), (144, 11722), (160, 17854), (168, (-16596)), (176, 10897), (200, (-6549)), (232, 15565)]

private def a466 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201256 (by decide +kernel) [(8, 8316), (10, 130), (32, (-13500)), (34, (-51761)), (40, (-14117)), (42, 14338), (48, 34679), (64, 10998), (68, 25748), (72, 2011), (80, 17942), (84, 18730), (96, 19011), (112, 30228), (128, 29529), (130, (-12867)), (132, (-309)), (134, (-25043)), (136, (-1683)), (138, (-16961)), (144, (-17031)), (148, (-18375)), (162, (-4295)), (176, (-8573)), (196, (-4489)), (212, 5572)]

private def a467 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, (-17485)), (8, (-11573)), (10, (-49502)), (12, 7211), (18, (-15568)), (32, (-13490)), (34, (-6523)), (40, 8061), (48, 42544), (50, (-9272)), (72, 24256), (76, 27191), (96, (-3459)), (104, (-3109)), (112, 22993), (128, 3744), (130, 6905), (132, (-13410)), (140, 36914), (144, 18176), (146, 18844), (148, 4994), (160, (-5751)), (176, (-2461)), (192, 3854), (196, 2951), (204, (-1528)), (208, 2415), (212, (-18421)), (224, (-1676)), (240, (-4947))]

private def a468 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201100 (by decide +kernel) [(8, (-2539)), (10, (-42980)), (12, (-42980)), (32, 37672), (34, (-7476)), (40, 11069), (42, (-13409)), (48, (-21170)), (50, (-13259)), (64, 37672), (68, (-7476)), (72, 11069), (76, (-13409)), (80, (-21170)), (84, (-13259)), (96, (-486)), (112, (-9143)), (128, 11949), (130, 8256), (132, 8256), (136, (-4370)), (138, 1144), (140, 1144), (146, 21064), (148, 21064), (160, 2451), (162, (-1023)), (176, (-717)), (178, 10231), (192, 2451), (196, (-1023)), (208, (-717)), (212, 10231)]

private def a469 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33965 (by decide +kernel) [(2, 30340), (8, (-54682)), (10, (-8771)), (24, (-12906)), (32, 2511), (34, 24737), (36, (-24777)), (40, (-20345)), (48, 28299), (52, 16571), (56, 10565), (64, 2511), (66, 24737), (68, (-24777)), (72, (-20345)), (80, 28299), (84, 16571), (88, 10565), (100, (-8475)), (116, (-10395))]

private def a470 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168489 (by decide +kernel) [(2, 18943), (6, (-40037)), (8, 50243), (10, (-8717)), (32, (-12159)), (34, (-1256)), (40, (-979)), (48, 12686), (72, 21122), (96, 32959), (104, (-3005)), (112, (-19555)), (128, 2638), (132, (-1679)), (134, (-45012)), (136, 2336), (144, (-16348)), (148, (-4468)), (176, 519), (196, (-29342)), (200, (-2450)), (208, 2613), (212, (-236)), (240, (-239))]

private def a471 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201172 (by decide +kernel) [(16, (-10573)), (18, (-7785)), (20, (-39088)), (32, (-10573)), (34, (-7785)), (40, (-39088)), (48, 14065), (50, 26438), (64, (-13663)), (68, (-3697)), (72, (-3697)), (76, 1334), (80, 6741), (84, 5858), (96, 6741), (104, 5858), (128, 10303), (130, 37560), (132, (-4000)), (136, (-4000)), (140, 15399), (144, 534), (146, 19778), (148, 31955), (160, 534), (162, 19778), (168, 31955), (192, (-14501)), (196, 15880), (200, 15880), (204, (-1250))]

private def a472 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(2, (-31664)), (6, (-9047)), (16, 24694), (18, (-9998)), (24, 49949), (48, 2202), (56, 11553), (64, (-2869)), (66, (-18302)), (68, (-15206)), (70, (-25743)), (72, (-216)), (80, (-2079)), (88, 12606), (96, 10804), (100, 17090), (104, 12614), (112, 255), (120, (-17967)), (128, (-2869)), (130, (-18302)), (132, (-15206)), (134, (-25743)), (136, (-216)), (144, (-2079)), (152, 12606), (160, 10804), (164, 17090), (168, 12614), (176, 255), (184, (-17967)), (192, (-64)), (196, (-2906)), (200, (-6362)), (228, (-10403)), (232, (-28862))]

private def a473 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201256 (by decide +kernel) [(8, (-11855)), (10, (-4976)), (32, 19174), (34, 21237), (40, 3126), (42, (-6394)), (48, 4618), (64, (-11015)), (68, (-928)), (72, (-6923)), (80, 2625), (84, (-5630)), (96, 54791), (112, 1287), (128, (-3009)), (130, 1823), (132, 495), (134, (-26259)), (136, 1804), (138, 2021), (144, (-47751)), (148, 22014), (162, 40457), (176, 21169), (196, 9449), (212, 9123)]

private def a474 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201100 (by decide +kernel) [(10, 7413), (12, (-7413)), (32, 23363), (34, (-35580)), (40, 25073), (42, 14935), (48, (-3578)), (50, 20433), (64, (-23363)), (68, 35580), (72, (-25073)), (76, (-14935)), (80, 3578), (84, (-20433)), (130, (-8563)), (132, 8563), (138, 13759), (140, (-13759)), (146, (-35458)), (148, 35458), (160, 6175), (162, (-1834)), (176, (-566)), (178, 17018), (192, (-6175)), (196, 1834), (208, 566), (212, (-17018))]

private def a475 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, 7689), (12, 9703), (16, 2490), (18, (-10584)), (20, (-13490)), (48, (-26584)), (50, (-4859)), (64, 35143), (68, (-852)), (72, 50860), (76, (-858)), (80, 10936), (96, (-7479)), (104, (-26474)), (112, (-477)), (128, 21937), (130, 28986), (132, 9708), (136, 15976), (140, (-14686)), (146, 806), (160, (-394)), (162, (-16871)), (168, (-31409)), (178, (-9134)), (192, 29201), (200, 4555), (224, 238), (232, (-973))]

private def a476 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201256 (by decide +kernel) [(8, 975), (10, 1937), (32, (-38808)), (34, 80), (40, (-13033)), (42, 667), (48, 33673), (64, (-14989)), (68, (-30293)), (72, (-11164)), (80, (-46896)), (84, (-662)), (96, 3940), (112, 25367), (128, (-102)), (130, 12890), (132, (-53)), (134, (-4711)), (136, (-4221)), (138, (-366)), (144, 5912), (148, 46287), (162, (-1560)), (176, (-12362)), (196, (-14397)), (212, (-17695))]

private def a477 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(272, (-16442)), (273, (-33369)), (276, 6012), (280, (-9356)), (281, (-3529)), (288, 1408), (289, 2858), (292, (-515)), (296, 801), (297, 302), (304, (-7850)), (305, (-5769)), (312, (-8519)), (313, (-13441)), (320, 15034), (321, 30511), (324, (-5498)), (328, 8554), (329, 3227), (336, (-735)), (337, (-540)), (344, (-798)), (345, (-1259)), (352, 8585), (353, 6309), (360, 9316), (361, 14700), (1040, (-9583)), (1044, (-12994)), (1048, (-17210)), (1056, 21345), (1057, 744), (1060, 3156), (1061, 160), (1064, (-10871)), (1065, (-21559)), (1072, (-543)), (1080, (-2636)), (1088, 2000), (1089, 70), (1092, (-4269)), (1093, 1564), (1096, (-10966)), (1097, (-626)), (1104, (-2714)), (1112, 617), (1120, 2839), (1121, 29), (1128, 5738), (1129, (-638)), (1300, 9056), (1304, 1002), (1312, 8624), (1313, (-1696)), (1316, 2742), (1320, (-3451)), (1321, (-1826)), (1328, 163), (1336, 3419), (1344, 5373), (1345, (-1708)), (1348, 257), (1352, 424), (1353, 1696), (1360, 567), (1368, (-1771)), (1377, (-6836)), (1385, 2434), (1560, 1719), (1568, 1045), (1569, (-23229)), (1572, (-4345)), (1573, (-4062)), (1576, (-1871)), (1584, (-8285)), (1592, (-10303)), (1600, 10046), (1601, (-3570)), (1604, (-1154)), (1605, (-2248)), (1608, (-175)), (1616, (-5233)), (1624, (-10571)), (1632, 3522), (1633, 4990), (1640, 1497), (2080, 821), (2084, 1113), (2088, 1474), (2096, 2647), (2104, (-3670)), (2112, (-23345)), (2113, (-813)), (2116, (-8528)), (2117, 1548), (2120, 826), (2121, 25129), (2128, (-243)), (2129, (-2)), (2136, (-491)), (2137, 55), (2144, (-2368)), (2152, 3843), (2340, (-776)), (2344, (-86)), (2352, (-498)), (2360, 5925), (2368, (-4355)), (2369, 132), (2372, (-2998)), (2376, 4605), (2377, 4073), (2385, 586), (2393, (-208)), (2400, 435), (2408, (-6066)), (2600, (-147)), (2608, (-2946)), (2616, 1204), (2624, 9921), (2625, 23855), (2628, 3922), (2629, 2366), (2632, 2046), (2640, (-302)), (2641, (-427)), (2648, (-128)), (2656, 4104), (2664, 584), (3120, 2020), (3128, (-5405)), (3136, (-2596)), (3137, (-27)), (3141, 6251), (3144, (-3221)), (3145, (-4563)), (3152, (-3813)), (3160, (-2094)), (3168, 327), (3176, 668), (3640, (-3121)), (3648, (-5246)), (3649, 583), (3653, (-2225)), (3656, (-1369)), (3664, (-2502)), (3672, 3468), (3680, (-275)), (3688, (-297)), (4160, 8762), (4164, 11881), (4168, 15736), (4176, 2911), (4184, (-1207)), (4192, 67), (4200, 3053), (4420, (-8280)), (4424, (-916)), (4432, (-599)), (4440, 2647), (4448, (-70)), (4456, (-4154)), (4680, (-1571)), (4688, 4181), (4696, 9718), (4704, 8179), (4712, 9367), (5200, 189), (5208, (-506)), (5216, 3486), (5224, 2369), (5720, (-292)), (5728, 1834), (5736, (-3171)), (6240, (-2209)), (6248, 5911), (6760, 3414)]

private def a478 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168489 (by decide +kernel) [(2, (-42230)), (6, 13383), (8, (-5741)), (10, 5689), (32, (-80)), (34, (-5674)), (40, (-9235)), (48, (-16624)), (72, 1808), (96, 50673), (104, 19771), (112, 5315), (128, 6468), (132, 15149), (134, 7222), (136, 3358), (144, (-53141)), (148, 25869), (176, (-5360)), (196, 1727), (200, 25234), (208, 3194), (212, (-8992)), (240, 802)]

private def a479 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(260, 13393), (272, 6479), (273, 3213), (276, (-213)), (280, 6808), (281, (-3380)), (288, 6479), (289, 3213), (292, (-213)), (296, 6808), (297, (-3380)), (304, (-5507)), (305, 4589), (312, 2271), (313, 6266), (320, 6479), (321, 3213), (324, (-213)), (328, 6808), (329, (-3380)), (336, (-5507)), (337, 4589), (344, 2271), (345, 6266), (352, (-5507)), (353, 4589), (360, 2271), (361, 6266), (1040, (-7242)), (1044, (-23270)), (1048, 19895), (1056, (-32226)), (1057, (-13885)), (1060, (-249)), (1061, (-4575)), (1064, 1643), (1065, 1111), (1072, 776), (1080, (-369)), (1088, (-32226)), (1089, (-13885)), (1092, (-249)), (1093, (-4575)), (1096, 1643), (1097, 1111), (1104, 776), (1112, (-369)), (1120, 5820), (1121, (-4247)), (1128, (-2448)), (1129, (-4273)), (1300, (-1523)), (1304, 6990), (1312, (-249)), (1313, (-4575)), (1316, 646), (1320, 3997), (1321, 5030), (1328, (-5123)), (1336, 4645), (1344, (-249)), (1345, (-4575)), (1348, 646), (1352, 3997), (1353, 5030), (1360, (-5123)), (1368, 4645), (1377, 4846), (1385, 3933), (1560, 5032), (1568, 1643), (1569, 1111), (1572, 3997), (1573, 5030), (1576, 5709), (1584, (-5126)), (1592, (-101)), (1600, 1643), (1601, 1111), (1604, 3997), (1605, 5030), (1608, 5709), (1616, (-5126)), (1624, (-101)), (1632, 3586), (1633, (-12171)), (1640, (-12437)), (2080, (-7242)), (2084, (-23270)), (2088, 19895), (2096, 776), (2104, (-369)), (2112, (-32226)), (2113, (-13885)), (2116, (-249)), (2117, (-4575)), (2120, 1643), (2121, 1111), (2128, 5820), (2129, (-4247)), (2136, (-2448)), (2137, (-4273)), (2144, 776), (2152, (-369)), (2340, (-1523)), (2344, 6990), (2352, (-5123)), (2360, 4645), (2368, (-249)), (2369, (-4575)), (2372, 646), (2376, 3997), (2377, 5030), (2385, 4846), (2393, 3933), (2400, (-5123)), (2408, 4645), (2600, 5032), (2608, (-5126)), (2616, (-101)), (2624, 1643), (2625, 1111), (2628, 3997), (2629, 5030), (2632, 5709), (2640, 3586), (2641, (-12171)), (2648, (-12437)), (2656, (-5126)), (2664, (-101)), (3120, 1485), (3128, 685), (3136, 5820), (3137, (-4247)), (3141, 4846), (3144, 3586), (3145, (-12171)), (3152, 3349), (3160, (-1585)), (3168, 3349), (3176, (-1585)), (3640, 226), (3648, (-2448)), (3649, (-4273)), (3653, 3933), (3656, (-12437)), (3664, (-1585)), (3672, 2277), (3680, (-1585)), (3688, 2277), (4160, (-7242)), (4164, (-23270)), (4168, 19895), (4176, 776), (4184, (-369)), (4192, 776), (4200, (-369)), (4420, (-1523)), (4424, 6990), (4432, (-5123)), (4440, 4645), (4448, (-5123)), (4456, 4645), (4680, 5032), (4688, (-5126)), (4696, (-101)), (4704, (-5126)), (4712, (-101)), (5200, 1485), (5208, 685), (5216, 3349), (5224, (-1585)), (5720, 226), (5728, (-1585)), (5736, 2277), (6240, 1485), (6248, 685), (6760, 226)]

private def a480 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(2, (-15627)), (6, (-8166)), (16, (-28737)), (18, (-37972)), (24, (-27125)), (48, 10269), (56, 4286), (64, 16669), (66, (-24268)), (68, 11196), (70, (-20072)), (72, 26016), (80, (-525)), (88, 7629), (96, (-17044)), (100, 13716), (104, (-8610)), (112, (-10951)), (120, 11458), (128, 16669), (130, (-24268)), (132, 11196), (134, (-20072)), (136, 26016), (144, (-525)), (152, 7629), (160, (-17044)), (164, 13716), (168, (-8610)), (176, (-10951)), (184, 11458), (192, (-401)), (196, (-4086)), (200, (-19813)), (228, 16740), (232, 1891)]

private def a481 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201100 (by decide +kernel) [(8, 9302), (10, (-13216)), (12, (-13216)), (32, (-4644)), (34, 7887), (40, 2277), (42, (-28365)), (48, (-1028)), (50, 32108), (64, (-4644)), (68, 7887), (72, 2277), (76, (-28365)), (80, (-1028)), (84, 32108), (96, 14625), (112, 11181), (128, (-46799)), (130, (-13781)), (132, (-13781)), (136, 35076), (138, (-11981)), (140, (-11981)), (146, 16368), (148, 16368), (160, 11514), (162, 3916), (176, 137), (178, (-15086)), (192, 11514), (196, 3916), (208, 137), (212, (-15086))]

private def a482 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2198834 (by decide +kernel) [(4, (-22498)), (6, (-20959)), (32, (-2081)), (36, 18169), (40, (-32527)), (48, (-6984)), (56, (-13045)), (64, (-2081)), (68, 18169), (72, (-32527)), (80, (-6984)), (88, (-13045)), (104, (-9118)), (112, (-13125)), (120, 1628), (128, (-6180)), (130, (-2346)), (134, 27990), (136, (-3017)), (146, 49624), (152, (-17807)), (160, 11032), (168, 22525), (176, 1110), (184, 18671), (192, 11032), (200, 22525), (208, 1110), (216, 18671)]

private def a483 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201260 (by decide +kernel) [(8, 35379), (10, (-20079)), (32, 16791), (34, (-15460)), (40, 3988), (42, (-9007)), (48, (-22960)), (64, 8420), (68, 19264), (72, 36916), (80, 28810), (84, 10490), (96, (-6095)), (112, 20629), (128, 2198), (130, (-29690)), (132, (-14478)), (136, (-14037)), (138, 31750), (144, (-3431)), (148, (-3956)), (160, 11562), (162, (-37634)), (176, 6339), (196, (-3953)), (212, 7630)]

private def a484 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6463056 (by decide +kernel) [(16, (-52175)), (18, (-1892)), (20, (-26638)), (22, 24674), (32, (-23421)), (40, (-2201)), (48, (-18873)), (64, (-13755)), (66, 9467), (72, 3519), (82, (-21939)), (96, 9762), (104, (-8610)), (128, (-3735)), (132, (-2755)), (136, (-30944)), (140, 54456), (148, (-8358)), (160, (-8939)), (168, (-999)), (192, 1725), (200, (-2442))]

private def a485 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201100 (by decide +kernel) [(10, 20204), (12, (-20204)), (32, 2200), (34, 18335), (40, 12228), (42, 22178), (48, (-23859)), (50, 29187), (64, (-2200)), (68, (-18335)), (72, (-12228)), (76, (-22178)), (80, 23859), (84, (-29187)), (130, 37138), (132, (-37138)), (138, 8570), (140, (-8570)), (146, 6061), (148, (-6061)), (160, (-16526)), (162, 4260), (176, (-65)), (178, (-20189)), (192, 16526), (196, (-4260)), (208, 65), (212, 20189)]

private def a486 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132131 (by decide +kernel) [(2, (-53428)), (4, 1892), (6, (-3199)), (10, (-7760)), (20, (-11032)), (36, (-11032)), (52, (-25283)), (64, 1636), (66, 5244), (68, 1614), (72, 37947), (74, 19204), (80, 17595), (84, 1596), (88, (-2706)), (96, 17595), (100, 1596), (104, (-2706)), (112, (-2158)), (116, (-11146)), (120, 15468), (128, 1636), (130, 5244), (132, 1614), (136, 37947), (138, 19204), (144, 17595), (148, 1596), (152, (-2706)), (160, 17595), (164, 1596), (168, (-2706)), (176, (-2158)), (180, (-11146)), (184, 15468), (192, 3062), (200, 841), (208, 7529), (216, 9710), (224, 7529), (232, 9710), (240, 1168), (248, (-13349))]

private def a487 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6395404 (by decide +kernel) [(8, 56923), (10, (-11823)), (12, 23830), (32, 7295), (34, 2026), (42, 20824), (50, 13578), (64, 13126), (68, (-3571)), (72, (-5461)), (76, (-12211)), (80, (-436)), (84, (-45486)), (96, (-9959)), (112, 572), (128, 13126), (132, (-3571)), (136, (-5461)), (140, (-12211)), (144, (-436)), (148, (-45486)), (160, (-9959)), (176, 572), (192, (-4445)), (212, 17077)]

private def a488 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1118 (by decide +kernel) [(520, 25554), (536, (-335)), (544, 23144), (545, 13579), (548, (-6648)), (549, 24915), (552, 17191), (560, (-13839)), (561, 5738), (576, 23144), (577, 13579), (580, (-6648)), (581, 24915), (584, 17191), (592, (-13839)), (593, 5738), (612, 5617), (613, (-411)), (1040, (-25554)), (1048, 335), (1056, (-23144)), (1057, (-13579)), (1060, 6648), (1061, (-24915)), (1064, 13839), (1065, (-5738)), (1072, (-17191)), (1088, (-23144)), (1089, (-13579)), (1092, 6648), (1093, (-24915)), (1096, 13839), (1097, (-5738)), (1104, (-17191)), (1124, (-5617)), (1125, 411), (1576, (-2202)), (1584, 2202), (1608, (-2202)), (1616, 2202), (2088, (-1914)), (2096, 1914), (2120, 5762), (2121, 5193), (2128, (-5762)), (2129, (-5193)), (2344, (-9202)), (2352, 9202), (2376, 5619), (2377, (-1010)), (2384, (-5619)), (2385, 1010), (2600, (-343)), (2624, 5762), (2625, 5193), (2628, 5619), (2629, (-1010)), (2632, 6511), (2660, (-6738)), (3120, 343), (3136, (-5762)), (3137, (-5193)), (3140, (-5619)), (3141, 1010), (3152, (-6511)), (3172, 6738), (4168, (-1914)), (4176, 1914), (4424, (-9202)), (4432, 9202), (4680, (-343)), (4708, (-6738)), (5200, 343), (5220, 6738)]

private def a489 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132275 (by decide +kernel) [(2, (-12473)), (4, (-12473)), (6, (-27411)), (18, 41814), (36, 41814), (64, (-13182)), (66, (-8507)), (68, (-8507)), (72, (-23174)), (80, (-20902)), (82, 6447), (88, 12288), (96, (-20902)), (100, 6447), (104, 12288), (112, (-2787)), (120, (-22571)), (128, (-13182)), (130, (-8507)), (132, (-8507)), (136, (-23174)), (144, (-20902)), (146, 6447), (152, 12288), (160, (-20902)), (164, 6447), (168, 12288), (176, (-2787)), (184, (-22571)), (200, (-4474)), (216, 8467), (232, 8467), (248, 3720)]

private def a490 : PreparedRow 25 9 Facts :=
  packCut (k := 6) (by decide) 36066 (by decide +kernel) (colorLabel 33 0 1417497042710065130412614126438252608 0)

private def a491 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36216 (by decide +kernel) [(8, 5969), (16, (-17111)), (18, (-10171)), (24, (-13891)), (32, (-17111)), (36, (-10171)), (40, (-13891)), (48, (-28212)), (56, (-14068)), (64, 20806), (66, (-23835)), (68, (-23835)), (70, 58428), (72, 30251), (82, (-24621)), (88, (-8427)), (100, (-24621)), (104, (-8427)), (112, 4137), (120, (-22862))]

private def a492 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36216 (by decide +kernel) [(8, 5894), (16, 7288), (18, 5713), (24, (-11673)), (32, 7288), (36, 5713), (40, (-11673)), (48, (-5618)), (56, 8033), (64, (-12229)), (66, 42797), (68, 42797), (70, (-48399)), (72, (-31928)), (82, 30237), (88, 12973), (100, 30237), (104, 12973), (112, (-2704)), (120, 8844)]

private def a493 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36216 (by decide +kernel) [(8, 3403), (16, (-7963)), (18, (-11771)), (24, 3791), (32, (-7963)), (36, (-11771)), (40, 3791), (48, (-9797)), (56, (-22710)), (64, 39724), (66, (-31005)), (68, (-31005)), (70, 41249), (72, 33407), (82, (-26703)), (88, (-17610)), (100, (-26703)), (104, (-17610)), (112, 4330), (120, (-23681))]

private def a494 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36216 (by decide +kernel) [(8, 8424), (16, 9194), (18, 15596), (24, 5091), (32, 9194), (36, 15596), (40, 5091), (48, 19219), (56, 22228), (64, (-48508)), (66, 11410), (68, 11410), (70, (-56812)), (72, (-29699)), (82, 14033), (88, 11479), (100, 14033), (104, 11479), (112, (-10162)), (120, 29572)]

private def a495 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36216 (by decide +kernel) [(8, (-7746)), (16, (-17247)), (18, (-8868)), (24, 842), (32, (-17247)), (36, (-8868)), (40, 842), (48, (-15769)), (56, (-8422)), (64, 18017), (66, (-20252)), (68, (-20252)), (70, 60016), (72, 29588), (82, (-16494)), (88, (-15828)), (100, (-16494)), (104, (-15828)), (112, 1521), (120, (-46872))]

private def a496 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36216 (by decide +kernel) [(8, 24302), (16, 17897), (18, 5408), (24, 5957), (32, 17897), (36, 5408), (40, 5957), (48, 29359), (56, 12497), (64, (-24515)), (66, 5909), (68, 5909), (70, (-75806)), (72, (-14671)), (82, 18083), (88, 6818), (100, 18083), (104, 6818), (112, 680), (120, 15532)]

private def a497 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36076 (by decide +kernel) [(8, 16647), (10, (-5538)), (16, 9624), (20, (-38154)), (24, (-2040)), (32, 9624), (36, (-38154)), (40, (-2040)), (48, (-28396)), (52, (-11046)), (56, 6911), (64, 48519), (66, 28909), (68, 7011), (74, 12482), (80, 23120), (84, (-16913)), (88, 11785), (96, 23120), (100, (-16913)), (104, 11785), (116, 6612), (120, 15924)]

private def a498 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36076 (by decide +kernel) [(8, 9880), (10, 5041), (16, 10070), (20, (-31824)), (24, 10727), (32, 10070), (36, (-31824)), (40, 10727), (48, 29961), (52, (-44954)), (56, 3554), (64, 39524), (66, 24437), (68, (-31176)), (74, 10497), (80, 16630), (84, (-9721)), (88, 11861), (96, 16630), (100, (-9721)), (104, 11861), (116, (-13933)), (120, 5314)]

private def a499 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36076 (by decide +kernel) [(8, 12365), (10, 21831), (16, (-30242)), (20, 20793), (24, 1048), (32, (-30242)), (36, 20793), (40, 1048), (48, (-30393)), (52, 22147), (56, (-325)), (64, (-60148)), (66, (-14455)), (68, 21294), (74, 14982), (80, (-14201)), (84, 10291), (88, (-6559)), (96, (-14201)), (100, 10291), (104, (-6559)), (116, (-6798)), (120, (-2853))]

private def a500 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 4) (by decide) 75 (by decide +kernel) [(132, 24069), (136, (-1435)), (137, (-18661)), (140, 2974), (144, (-1435)), (145, (-18661)), (148, 2974), (152, (-13729)), (153, 9657), (156, 5599), (160, (-1435)), (161, (-18661)), (164, 2974), (168, (-13729)), (169, 9657), (172, 5599), (176, (-13729)), (177, 9657), (180, 5599), (185, 5456), (188, 3012), (264, 24069), (268, 2974), (272, (-1435)), (273, (-18661)), (276, (-13729)), (277, 9657), (280, 2974), (284, 5599), (288, (-1435)), (289, (-18661)), (292, (-13729)), (293, 9657), (296, 2974), (300, 5599), (304, (-13729)), (305, 9657), (309, 5456), (312, 5599), (316, 3012), (396, 6013), (400, (-13729)), (401, 9657), (404, 6695), (408, 6695), (412, (-5819)), (416, (-13729)), (417, 9657), (420, 6695), (424, 6695), (428, (-5819)), (433, (-4861)), (436, (-5091)), (440, (-5091)), (444, (-1523)), (528, 24069), (532, 2974), (536, 2974), (540, 5599), (544, (-1435)), (545, (-18661)), (548, (-13729)), (549, 9657), (552, (-13729)), (553, 9657), (557, 5456), (560, 2974), (564, 5599), (568, 5599), (572, 3012), (660, 6013), (664, 6695), (668, (-5819)), (672, (-13729)), (673, 9657), (676, 6695), (681, (-4861)), (684, (-5091)), (688, 6695), (692, (-5819)), (696, (-5091)), (700, (-1523)), (792, 6013), (796, (-5819)), (800, (-13729)), (801, 9657), (805, (-4861)), (808, 6695), (812, (-5091)), (816, 6695), (820, (-5091)), (824, (-5819)), (828, (-1523)), (924, (-156)), (929, 5456), (932, (-5091)), (936, (-5091)), (940, (-30)), (944, (-5091)), (948, (-30)), (952, (-30)), (956, 1131), (1056, 24069), (1060, 2974), (1064, 2974), (1068, 5599), (1072, 2974), (1076, 5599), (1080, 5599), (1084, 3012), (1188, 6013), (1192, 6695), (1196, (-5819)), (1200, 6695), (1204, (-5819)), (1208, (-5091)), (1212, (-1523)), (1320, 6013), (1324, (-5819)), (1328, 6695), (1332, (-5091)), (1336, (-5819)), (1340, (-1523)), (1452, (-156)), (1456, (-5091)), (1460, (-30)), (1464, (-30)), (1468, 1131), (1584, 6013), (1588, (-5819)), (1592, (-5819)), (1596, (-1523)), (1716, (-156)), (1720, (-30)), (1724, 1131), (1848, (-156)), (1852, 1131), (1980, 341)]

private def a501 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2201100 (by decide +kernel) (colorLabel 212 8 6928706319175000237488644414894527722669659850073961717999896774051072 0) (by intro p; simp [colorLabel]) (by decide)

private def a502 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6395564 (by decide +kernel) (colorLabel 7 8 1773775778066950061495569744231540633655403748059345303668137005867335936 0) (by intro p; simp [colorLabel]) (by decide)

private def a503 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2132275 (by decide +kernel) (colorLabel 54 192 1774207237589421299535276720492474454935869653581125569951474858902683668 0) (by intro p; simp [colorLabel]) (by decide)

private def a504 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6463088 (by decide +kernel) (colorLabel 7 192 1773775771483218183436983550261499402010568034678907209385165624979030016 0) (by intro p; simp [colorLabel]) (by decide)

private def a505 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2168333 (by decide +kernel) (colorLabel 42 0 1773775778091054132159080454036459941535686345784288767001497963518492672 0)

private def a506 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2200150 (by decide +kernel) (colorLabel 150 0 1773775777655467211435765198595787941208511286821252061891935118328598528 0)

private def a507 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2202338 (by decide +kernel) (colorLabel 139 0 6901746759874074885543876374538040370428771862271466881479952856842256 0)

private def a508 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2201260 (by decide +kernel) (colorLabel 11 0 1766874031308777081277600514832852317488411088890335013543583073779580928 0)

private def a509 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2201172 (by decide +kernel) (colorLabel 85 0 1773748811152499117321032901314620488213553834926075574599889610040410112 0)

private def a510 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2201256 (by decide +kernel) (colorLabel 206 0 1773748818118575539184878179312623985198006793828459587024541946191282176 0)

private def a511 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2201100 (by decide +kernel) (colorLabel 104 0 26966967486177217233496606373417651898543062339694705949699081240576 0)

private def a512 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2167307 (by decide +kernel) (colorLabel 252 0 25717285811383117813464632499173478768228472635076428687476052 0)

private def a513 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2202338 (by decide +kernel) (colorLabel 112 129 1766847064778384329583671645162534267887520386180011141286546444986089552 0) 0 7 (by decide) (by decide) (by decide) (by decide)

private def a514 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 6463056 (by decide +kernel) (colorLabel 141 0 411376139330302972040385071065339223448277811580500560884006912 0)

private def a515 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2133426 (by decide +kernel) (colorLabel 57 0 452319750435338478791546066124332869415603360087070754854348018318191886400 0)

private def a516 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2132131 (by decide +kernel) (colorLabel 117 0 28276454894695381578618953020089690021406663168587136539713667640646960196 0)

private def a517 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2200150 (by decide +kernel) (colorLabel 4 17 6928706706447069287030647962331436529056147427399968944573174987620352 0) 0 4 (by decide) (by decide) (by decide) (by decide)

private def a518 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2168405 (by decide +kernel) (colorLabel 114 0 1773775777679571282386994428233599900018192095084535678937223675023196160 0)

private def a519 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2132141 (by decide +kernel) (colorLabel 198 0 452312848688580293283175922042738223300046895140013030997431543759143698688 0)

private def a520 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 6395476 (by decide +kernel) (colorLabel 232 0 6582118663008371327173033524207123033948360266445090429330522112 0)

private def a521 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2198962 (by decide +kernel) (colorLabel 89 0 6901746346897299133044944540616496951216339556695185705408730457178176 0)

private def a522 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 6463056 (by decide +kernel) (colorLabel 48 65 6901746759779918263730643358724700348698925388231240046225403246804992 0) 0 6 (by decide) (by decide) (by decide) (by decide)

private def a523 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2132275 (by decide +kernel) (colorLabel 198 0 454080127009248434545141265264724656617128794659478689165214634713958055936 0)

private def a524 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 6395492 (by decide +kernel) (colorLabel 232 0 1766874024725057757420608526122000433557557242107009184045463199517310976 0)

private def a525 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2168489 (by decide +kernel) (colorLabel 42 0 1773748817708900494423364035578146026239974514192788835770874455664885824 0)

private def a526 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2201256 (by decide +kernel) (colorLabel 9 66 1766874031307075986705812685167611782264533861333784511034856808361492480 0) 1 6 (by decide) (by decide) (by decide) (by decide)

private def a527 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2201260 (by decide +kernel) (colorLabel 84 129 1773748811126781831512276103370105978681651216736761551540601999719400704 0) 0 7 (by decide) (by decide) (by decide) (by decide)

private def a528 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2198834 (by decide +kernel) (colorLabel 135 0 454079695753770147907083078235867276446829225899792031184769545687179198464 0)

private def a529 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2133426 (by decide +kernel) (colorLabel 40 5 452313307008083529561320381835231862625320896495305473432453680401024548928 0) 0 2 (by decide) (by decide) (by decide) (by decide)

private def a530 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 6395476 (by decide +kernel) (colorLabel 204 33 1773775777653860273391132063923390013162427945546708621329337240612306944 0) 0 5 (by decide) (by decide) (by decide) (by decide)

private def a531 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, 20239), (12, (-23192)), (16, (-10820)), (18, 13690), (20, 7066), (48, 21535), (50, (-39604)), (64, 9689), (68, (-19186)), (72, (-11194)), (76, (-19120)), (80, 4477), (96, 466), (104, (-30003)), (112, 10008), (128, 32115), (130, 9725), (132, 25465), (136, 9628), (140, (-11638)), (146, (-4014)), (160, (-532)), (162, 38126), (168, (-20342)), (178, (-15451)), (192, (-16567)), (200, 9874), (224, 3997), (232, 13396)]

private def a532 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201260 (by decide +kernel) [(8, (-15649)), (10, 25873), (32, 3763), (34, 43076), (40, 8719), (42, (-21489)), (48, (-14111)), (64, 4031), (68, 6607), (72, (-1711)), (80, (-34389)), (84, 44084), (96, 754), (112, (-13367)), (128, 4101), (130, (-6393)), (132, 27016), (136, (-6952)), (138, (-5621)), (144, (-532)), (148, (-38936)), (160, (-16662)), (162, (-11091)), (176, (-14396)), (196, (-8673)), (212, (-6650))]

private def a533 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(2, 50535), (6, 20759), (16, (-8289)), (18, (-382)), (24, (-42235)), (48, 19800), (56, (-2712)), (64, (-11776)), (66, 6438), (68, (-12158)), (70, 11821), (72, (-30794)), (80, (-7226)), (88, (-12567)), (96, 11485), (100, 10253), (104, (-11765)), (112, 8744), (120, 10506), (128, (-11776)), (130, 6438), (132, (-12158)), (134, 11821), (136, (-30794)), (144, (-7226)), (152, (-12567)), (160, 11485), (164, 10253), (168, (-11765)), (176, 8744), (184, 10506), (192, (-47)), (196, 1886), (200, 1445), (228, (-17731)), (232, (-8152))]

private def a534 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, (-14651)), (12, (-25853)), (16, 17951), (18, 10473), (20, 3126), (48, (-7126)), (50, 24021), (64, (-30429)), (68, (-13687)), (72, (-1429)), (76, 10371), (80, (-14595)), (96, 38820), (104, (-23051)), (112, 8399), (128, (-2438)), (130, 36391), (132, (-16477)), (136, (-10402)), (140, (-18112)), (146, 16079), (160, 450), (162, 27008), (168, 4465), (178, 27556), (192, (-6202)), (200, 9160), (224, 5385), (232, (-23365))]

private def a535 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(2, (-32085)), (6, (-1618)), (16, (-3820)), (18, (-38849)), (24, 17796), (48, 41402), (56, (-19498)), (64, (-8493)), (66, 23463), (68, 4168), (70, 22583), (72, (-20629)), (80, 11215), (88, 4644), (96, (-16298)), (100, 13047), (104, 7812), (112, (-3313)), (120, 1097), (128, (-8493)), (130, 23463), (132, 4168), (134, 22583), (136, (-20629)), (144, 11215), (152, 4644), (160, (-16298)), (164, 13047), (168, 7812), (176, (-3313)), (184, 1097), (192, 33), (196, 2111), (200, (-10553)), (228, (-3862)), (232, 20940)]

private def a536 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201260 (by decide +kernel) [(8, 42684), (10, 35218), (32, (-26468)), (34, (-13064)), (40, 4553), (42, (-8957)), (48, 28149), (64, 5149), (68, (-12089)), (72, (-2802)), (80, (-3158)), (84, 2695), (96, 8499), (112, (-10141)), (128, 5667), (130, (-7934)), (132, (-36048)), (136, 10781), (138, 21625), (144, (-31104)), (148, (-33611)), (160, 2541), (162, 8079), (176, (-5051)), (196, (-21430)), (212, 12982)]

private def a537 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, (-36286)), (8, 16952), (10, 7904), (12, 22109), (18, (-11563)), (32, 3854), (34, (-5192)), (40, 10970), (48, 3036), (50, (-30083)), (72, (-26829)), (76, 16325), (96, 13509), (104, (-8052)), (112, 2435), (128, 15884), (130, (-4502)), (132, 43303), (140, (-21567)), (144, 38221), (146, 489), (148, (-6300)), (160, 10955), (176, 7943), (192, (-6444)), (196, 1401), (204, (-14932)), (208, 3645), (212, (-21746)), (224, 5382), (240, 17795)]

private def a538 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2202338 (by decide +kernel) [(4, 50159), (6, (-2528)), (16, 10205), (20, 7952), (48, 31566), (64, (-4419)), (68, (-10749)), (72, (-16139)), (80, (-28)), (96, (-11032)), (104, (-11931)), (112, (-2674)), (128, (-18561)), (130, (-18880)), (134, (-56886)), (136, (-6939)), (138, (-22028)), (144, (-17131)), (160, 12974), (168, 6634), (176, (-12929)), (200, 9789), (232, 20199)]

private def a539 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201100 (by decide +kernel) [(10, (-17094)), (12, 17094), (32, 33225), (34, 27621), (40, 5955), (42, 17198), (48, 8220), (50, (-25729)), (64, (-33225)), (68, (-27621)), (72, (-5955)), (76, (-17198)), (80, (-8220)), (84, 25729), (130, 13742), (132, (-13742)), (138, (-7490)), (140, 7490), (146, (-21366)), (148, 21366), (160, (-5316)), (162, 536), (176, (-742)), (178, (-32399)), (192, 5316), (196, (-536)), (208, 742), (212, 32399)]

private def a540 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(260, (-21420)), (272, (-33775)), (273, 18984), (276, 9535), (280, (-4003)), (281, 8166), (288, (-33775)), (289, 18984), (292, 9535), (296, (-4003)), (297, 8166), (304, 8853), (305, 1284), (312, (-223)), (313, 12677), (320, (-33775)), (321, 18984), (324, 9535), (328, (-4003)), (329, 8166), (336, 8853), (337, 1284), (344, (-223)), (345, 12677), (352, 8853), (353, 1284), (360, (-223)), (361, 12677), (1040, 105), (1044, (-7182)), (1048, (-140)), (1056, 17865), (1057, 4772), (1060, 8042), (1061, (-11297)), (1064, (-1986)), (1065, 2196), (1072, 453), (1080, 2650), (1088, 17865), (1089, 4772), (1092, 8042), (1093, (-11297)), (1096, (-1986)), (1097, 2196), (1104, 453), (1112, 2650), (1120, (-1500)), (1121, (-2890)), (1128, (-127)), (1129, 2547), (1300, (-813)), (1304, 5029), (1312, 8042), (1313, (-11297)), (1316, 3720), (1320, 1034), (1321, 2220), (1328, (-1068)), (1336, (-1690)), (1344, 8042), (1345, (-11297)), (1348, 3720), (1352, 1034), (1353, 2220), (1360, (-1068)), (1368, (-1690)), (1377, (-8272)), (1385, (-8252)), (1560, (-799)), (1568, (-1986)), (1569, 2196), (1572, 1034), (1573, 2220), (1576, (-8758)), (1584, 133), (1592, 3353), (1600, (-1986)), (1601, 2196), (1604, 1034), (1605, 2220), (1608, (-8758)), (1616, 133), (1624, 3353), (1632, (-1315)), (1633, (-10133)), (1640, 4374), (2080, 105), (2084, (-7182)), (2088, (-140)), (2096, 453), (2104, 2650), (2112, 17865), (2113, 4772), (2116, 8042), (2117, (-11297)), (2120, (-1986)), (2121, 2196), (2128, (-1500)), (2129, (-2890)), (2136, (-127)), (2137, 2547), (2144, 453), (2152, 2650), (2340, (-813)), (2344, 5029), (2352, (-1068)), (2360, (-1690)), (2368, 8042), (2369, (-11297)), (2372, 3720), (2376, 1034), (2377, 2220), (2385, (-8272)), (2393, (-8252)), (2400, (-1068)), (2408, (-1690)), (2600, (-799)), (2608, 133), (2616, 3353), (2624, (-1986)), (2625, 2196), (2628, 1034), (2629, 2220), (2632, (-8758)), (2640, (-1315)), (2641, (-10133)), (2648, 4374), (2656, 133), (2664, 3353), (3120, (-484)), (3128, 2012), (3136, (-1500)), (3137, (-2890)), (3141, (-8272)), (3144, (-1315)), (3145, (-10133)), (3152, 493), (3160, (-186)), (3168, 493), (3176, (-186)), (3640, 1827), (3648, (-127)), (3649, 2547), (3653, (-8252)), (3656, 4374), (3664, (-186)), (3672, 3160), (3680, (-186)), (3688, 3160), (4160, 105), (4164, (-7182)), (4168, (-140)), (4176, 453), (4184, 2650), (4192, 453), (4200, 2650), (4420, (-813)), (4424, 5029), (4432, (-1068)), (4440, (-1690)), (4448, (-1068)), (4456, (-1690)), (4680, (-799)), (4688, 133), (4696, 3353), (4704, 133), (4712, 3353), (5200, (-484)), (5208, 2012), (5216, 493), (5224, (-186)), (5720, 1827), (5728, (-186)), (5736, 3160), (6240, (-484)), (6248, 2012), (6760, 1827)]

private def a541 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168405 (by decide +kernel) [(2, (-56811)), (16, 17376), (18, (-2906)), (20, 33347), (32, 17376), (34, (-2906)), (40, 33347), (48, (-8857)), (80, 329), (84, 9347), (96, 329), (104, 9347), (112, 13116), (128, 3036), (130, (-18793)), (132, (-3560)), (136, (-3560)), (140, (-2084)), (148, 26886), (168, 26886), (192, (-3085)), (196, (-4928)), (200, (-4928)), (204, (-11818)), (212, 27081), (232, 27081)]

private def a542 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2202338 (by decide +kernel) [(4, (-12271)), (6, 19323), (16, 33090), (20, 13825), (48, (-11882)), (64, 836), (68, (-3015)), (72, 2839), (80, 4470), (96, (-11541)), (104, (-12168)), (112, 6587), (128, (-1607)), (130, 28099), (134, 16425), (136, 4671), (138, (-49949)), (144, (-19989)), (160, (-32067)), (168, 42027), (176, 9535), (200, 9420), (232, 27089)]

private def a543 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, (-7512)), (12, 3978), (16, 9761), (18, 46129), (20, 3091), (48, 14030), (50, (-6687)), (64, (-14084)), (68, (-18648)), (72, (-16716)), (76, (-25856)), (80, 30717), (96, 15876), (104, 23478), (112, (-10191)), (128, (-33592)), (130, (-18143)), (132, 18972), (136, (-16691)), (140, 2542), (146, 30692), (160, 363), (162, (-8397)), (168, (-27783)), (178, 5681), (192, 11772), (200, 6128), (224, 47), (232, (-3648))]

private def a544 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6395404 (by decide +kernel) [(8, (-17014)), (10, 8005), (12, 12238), (32, (-17635)), (34, (-18831)), (42, 36732), (50, 38062), (64, (-50344)), (68, (-1545)), (72, 160), (76, (-9205)), (80, 1227), (84, 16011), (96, 1965), (112, (-1295)), (128, (-50344)), (132, (-1545)), (136, 160), (140, (-9205)), (144, 1227), (148, 16011), (160, 1965), (176, (-1295)), (192, 6860), (212, 14696)]

private def a545 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132131 (by decide +kernel) [(2, 8236), (4, (-36284)), (6, (-5375)), (10, 27565), (20, (-12817)), (36, (-12817)), (52, 21444), (64, 13848), (66, 12219), (68, (-9079)), (72, 449), (74, 12473), (80, (-13034)), (84, 2468), (88, 17616), (96, (-13034)), (100, 2468), (104, 17616), (112, 16343), (116, 18061), (120, (-36489)), (128, 13848), (130, 12219), (132, (-9079)), (136, 449), (138, 12473), (144, (-13034)), (148, 2468), (152, 17616), (160, (-13034)), (164, 2468), (168, 17616), (176, 16343), (180, 18061), (184, (-36489)), (192, (-286)), (200, (-1822)), (208, (-3867)), (216, (-3723)), (224, (-3867)), (232, (-3723)), (240, (-4917)), (248, 348)]

private def a546 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168489 (by decide +kernel) [(2, 39628), (6, 8413), (8, (-2011)), (10, 31325), (32, 27432), (34, 39616), (40, 5450), (48, (-1391)), (72, (-30960)), (96, (-20977)), (104, (-12283)), (112, 20224), (128, 7278), (132, (-12739)), (134, (-214)), (136, (-7599)), (144, (-18932)), (148, 8303), (176, 13378), (196, (-7688)), (200, (-21491)), (208, 9105), (212, (-38869)), (240, 8216)]

private def a547 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201172 (by decide +kernel) [(16, 26409), (18, (-18100)), (20, 11039), (32, 26409), (34, (-18100)), (40, 11039), (48, 11000), (50, 7879), (64, 27594), (68, (-21782)), (72, (-21782)), (76, 10537), (80, 15098), (84, (-18132)), (96, 15098), (104, (-18132)), (128, 8132), (130, (-1018)), (132, 33427), (136, 33427), (140, (-36188)), (144, 194), (146, (-11614)), (148, 203), (160, 194), (162, (-11614)), (168, 203), (192, (-1029)), (196, (-14246)), (200, (-14246)), (204, (-17320))]

private def a548 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(64, 31888), (66, 14697), (68, (-29576)), (70, 16459), (72, 35251), (80, 2906), (88, 3227), (96, 2944), (100, 26470), (104, (-6633)), (112, 2219), (120, (-24531)), (128, (-31888)), (130, (-14697)), (132, 29576), (134, (-16459)), (136, (-35251)), (144, (-2906)), (152, (-3227)), (160, (-2944)), (164, (-26470)), (168, 6633), (176, (-2219)), (184, 24531)]

private def a549 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201100 (by decide +kernel) [(8, (-38316)), (10, 22694), (12, 22694), (32, (-37284)), (34, 3371), (40, 2324), (42, 6364), (48, (-19514)), (50, 598), (64, (-37284)), (68, 3371), (72, 2324), (76, 6364), (80, (-19514)), (84, 598), (96, (-25627)), (112, 20508), (128, 9654), (130, 15804), (132, 15804), (136, 28879), (138, 17813), (140, 17813), (146, (-1036)), (148, (-1036)), (160, (-12686)), (162, (-2540)), (176, 1058), (178, 13546), (192, (-12686)), (196, (-2540)), (208, 1058), (212, 13546)]

private def a550 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1118 (by decide +kernel) [(520, 21255), (528, (-23021)), (529, 17757), (536, (-3501)), (544, (-19666)), (545, (-11399)), (548, 6556), (549, 5362), (552, 3036), (560, 10464), (561, (-10889)), (576, (-19666)), (577, (-11399)), (580, 6556), (581, 5362), (584, 3036), (592, 10464), (593, (-10889)), (612, 9410), (613, 9760), (1040, 21255), (1048, (-3501)), (1056, (-19666)), (1057, (-11399)), (1060, 6556), (1061, 5362), (1064, 10464), (1065, (-10889)), (1072, 3036), (1088, (-19666)), (1089, (-11399)), (1092, 6556), (1093, 5362), (1096, 10464), (1097, (-10889)), (1104, 3036), (1124, 9410), (1125, 9760), (1568, 19), (1569, 9036), (1572, 8035), (1573, 4828), (1576, 1741), (1584, 1741), (1600, 19), (1601, 9036), (1604, 8035), (1605, 4828), (1608, 1741), (1616, 1741), (2080, 9507), (2084, 12264), (2088, (-3027)), (2096, (-3027)), (2112, (-727)), (2113, (-3752)), (2116, (-21307)), (2117, (-5986)), (2120, 1591), (2121, 3506), (2128, 1591), (2129, 3506), (2148, (-11908)), (2340, 9159), (2344, (-3081)), (2352, (-3081)), (2368, (-21307)), (2369, (-5986)), (2372, (-27037)), (2376, 159), (2377, 3751), (2384, 159), (2385, 3751), (2404, 19697), (2600, 812), (2608, (-3002)), (2624, 1591), (2625, 3506), (2628, 159), (2629, 3751), (2632, (-2647)), (2641, (-9395)), (2660, (-9609)), (3120, 812), (3136, 1591), (3137, 3506), (3140, 159), (3141, 3751), (3145, (-9395)), (3152, (-2647)), (3172, (-9609)), (4160, 9507), (4164, 12264), (4168, (-3027)), (4176, (-3027)), (4196, (-11908)), (4420, 9159), (4424, (-3081)), (4432, (-3081)), (4452, 19697), (4680, 812), (4688, (-3002)), (4708, (-9609)), (5200, 812), (5220, (-9609))]

private def a551 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201256 (by decide +kernel) [(8, (-39107)), (10, (-27798)), (32, 15429), (34, 31846), (40, 9328), (42, (-33349)), (48, (-14553)), (64, (-2372)), (68, 23159), (72, 3085), (80, 16596), (84, 361), (96, 12783), (112, 16236), (128, 1151), (130, (-4385)), (132, 2379), (134, (-14862)), (136, (-5006)), (138, 3342), (144, 25230), (148, 30776), (162, 32837), (176, 13771), (196, 25196), (212, 3308)]

private def a552 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132141 (by decide +kernel) [(64, 10547), (66, 16779), (68, (-5509)), (72, 818), (80, (-29897)), (84, (-16234)), (88, 5302), (96, (-29897)), (100, (-16234)), (104, 5302), (112, 15691), (116, 39419), (120, 20128), (128, (-10547)), (130, (-16779)), (132, 5509), (136, (-818)), (144, 29897), (148, 16234), (152, (-5302)), (160, 29897), (164, 16234), (168, (-5302)), (176, (-15691)), (180, (-39419)), (184, (-20128))]

private def a553 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(272, (-112)), (273, 96), (276, (-115)), (280, 143), (281, (-28)), (288, (-21906)), (289, 18622), (292, (-22324)), (296, 27960), (297, (-5422)), (304, (-583)), (305, 8448), (312, (-1830)), (313, 8832), (320, 22018), (321, (-18717)), (324, 22439), (328, (-28103)), (329, 5450), (336, 580), (337, (-8405)), (344, 1820), (345, (-8787)), (352, 3), (353, (-43)), (360, 9), (361, (-45)), (1044, (-46)), (1048, 90), (1056, 7953), (1057, (-7128)), (1060, 9909), (1061, 4028), (1064, (-4772)), (1065, 7152), (1072, 8266), (1080, (-2932)), (1088, (-7912)), (1089, 7092), (1092, (-9849)), (1093, (-3925)), (1096, 4728), (1097, (-7216)), (1104, (-8175)), (1112, 2968), (1120, (-10)), (1121, (-4)), (1128, 9), (1129, 67), (1300, (-8)), (1304, 2), (1312, 10780), (1313, 12035), (1316, (-3674)), (1320, (-555)), (1321, 1506), (1328, (-7915)), (1336, (-6936)), (1344, (-10734)), (1345, (-12056)), (1348, 3655), (1352, 633), (1353, (-1527)), (1360, 7903), (1368, 6896), (1377, 20), (1385, (-4)), (1560, 20), (1568, (-6656)), (1569, (-2591)), (1572, 7306), (1573, (-1252)), (1576, (-16751)), (1584, 3925), (1592, 3995), (1600, 6641), (1601, 2678), (1604, (-7350)), (1605, 1274), (1608, 16666), (1616, (-3918)), (1624, (-4079)), (1632, 1), (1633, (-47)), (1640, (-48)), (2080, 77), (2084, (-9002)), (2088, 17487), (2096, 12958), (2104, 2042), (2112, (-41)), (2113, 36), (2116, 825), (2117, 8028), (2120, (-1869)), (2121, (-9830)), (2128, (-2030)), (2129, (-765)), (2136, 1806), (2137, 13115), (2144, 4675), (2152, 5014), (2340, (-1538)), (2344, 381), (2352, (-5168)), (2360, (-7327)), (2368, (-931)), (2369, (-8110)), (2372, 19), (2376, 7905), (2377, (-2780)), (2385, 3934), (2393, (-815)), (2400, 2802), (2408, (-358)), (2600, 3839), (2608, 2627), (2616, (-6145)), (2624, 1927), (2625, 9807), (2628, (-7939)), (2629, 2778), (2632, 86), (2640, 139), (2641, (-9121)), (2648, (-9416)), (2656, (-1324)), (2664, (-10214)), (3120, 153), (3128, (-987)), (3136, 2040), (3137, 769), (3141, (-3954)), (3144, (-140)), (3145, 9168), (3152, 15), (3160, 600), (3168, 2855), (3176, 4577), (3640, 1054), (3648, (-1815)), (3649, (-13183)), (3653, 819), (3656, 9465), (3664, (-556)), (3672, 2), (3680, 3994), (3688, 395), (4160, (-77)), (4164, 9048), (4168, (-17577)), (4176, (-12941)), (4184, (-2083)), (4192, (-4783)), (4200, (-5010)), (4420, 1546), (4424, (-382)), (4432, 5113), (4440, 7294), (4448, (-2736)), (4456, 431), (4680, (-3859)), (4688, (-2600)), (4696, 6218), (4704, 1291), (4712, 10225), (5200, (-152)), (5208, 982), (5216, (-2869)), (5224, (-4594)), (5720, (-1048)), (5728, (-4021)), (5736, (-397)), (6240, (-1)), (6248, 5), (6760, (-5))]

private def a554 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1118 (by decide +kernel) [(520, (-32253)), (536, 26886), (544, 16077), (545, (-7557)), (548, 15763), (549, (-5002)), (552, 23309), (560, 2020), (561, 2463), (576, 16077), (577, (-7557)), (580, 15763), (581, (-5002)), (584, 23309), (592, 2020), (593, 2463), (612, (-2994)), (613, (-16636)), (1040, 32253), (1048, (-26886)), (1056, (-16077)), (1057, 7557), (1060, (-15763)), (1061, 5002), (1064, (-2020)), (1065, (-2463)), (1072, (-23309)), (1088, (-16077)), (1089, 7557), (1092, (-15763)), (1093, 5002), (1096, (-2020)), (1097, (-2463)), (1104, (-23309)), (1124, 2994), (1125, 16636), (1576, (-256)), (1584, 256), (1608, (-256)), (1616, 256), (2088, (-3758)), (2096, 3758), (2120, (-5073)), (2121, (-6965)), (2128, 5073), (2129, 6965), (2344, 5368), (2352, (-5368)), (2376, (-5765)), (2377, (-7950)), (2384, 5765), (2385, 7950), (2600, (-4201)), (2624, (-5073)), (2625, (-6965)), (2628, (-5765)), (2629, (-7950)), (2632, (-9865)), (2660, 7285), (3120, 4201), (3136, 5073), (3137, 6965), (3140, 5765), (3141, 7950), (3152, 9865), (3172, (-7285)), (4168, (-3758)), (4176, 3758), (4424, 5368), (4432, (-5368)), (4680, (-4201)), (4708, 7285), (5200, 4201), (5220, (-7285))]

private def a555 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1118 (by decide +kernel) [(520, 1934), (528, (-26992)), (529, (-21423)), (536, (-7345)), (544, 6078), (545, 17575), (548, (-2041)), (549, (-4093)), (552, 21151), (560, (-4592)), (561, (-14463)), (576, 6078), (577, 17575), (580, (-2041)), (581, (-4093)), (584, 21151), (592, (-4592)), (593, (-14463)), (612, (-16500)), (613, (-4725)), (1040, 1934), (1048, (-7345)), (1056, 6078), (1057, 17575), (1060, (-2041)), (1061, (-4093)), (1064, (-4592)), (1065, (-14463)), (1072, 21151), (1088, 6078), (1089, 17575), (1092, (-2041)), (1093, (-4093)), (1096, (-4592)), (1097, (-14463)), (1104, 21151), (1124, (-16500)), (1125, (-4725)), (1568, 2167), (1569, (-6889)), (1572, (-279)), (1573, 4995), (1576, 6796), (1584, 6796), (1600, 2167), (1601, (-6889)), (1604, (-279)), (1605, 4995), (1608, 6796), (1616, 6796), (2080, (-7822)), (2084, 22771), (2088, (-2537)), (2096, (-2537)), (2112, 5051), (2113, (-2994)), (2116, (-10748)), (2117, 7905), (2120, (-3684)), (2121, (-2808)), (2128, (-3684)), (2129, (-2808)), (2148, 19611), (2340, 7238), (2344, (-7129)), (2352, (-7129)), (2368, (-10748)), (2369, 7905), (2372, (-10925)), (2376, (-1777)), (2377, 10178), (2384, (-1777)), (2385, 10178), (2404, (-6330)), (2600, 2145), (2608, 1414), (2624, (-3684)), (2625, (-2808)), (2628, (-1777)), (2629, 10178), (2632, 3283), (2641, 5544), (2660, (-5492)), (3120, 2145), (3136, (-3684)), (3137, (-2808)), (3140, (-1777)), (3141, 10178), (3145, 5544), (3152, 3283), (3172, (-5492)), (4160, (-7822)), (4164, 22771), (4168, (-2537)), (4176, (-2537)), (4196, 19611), (4420, 7238), (4424, (-7129)), (4432, (-7129)), (4452, (-6330)), (4680, 2145), (4688, 1414), (4708, (-5492)), (5200, 2145), (5220, (-5492))]

private def a556 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2136739 (by decide +kernel) [(2, 18230), (4, 18230), (6, (-11149)), (10, (-37023)), (20, (-37023)), (64, 30713), (66, (-12860)), (68, (-12860)), (72, 25526), (74, 932), (80, 25526), (84, 932), (96, (-13180)), (104, (-4633)), (112, (-4633)), (128, 30713), (130, (-12860)), (132, (-12860)), (136, 25526), (138, 932), (144, 25526), (148, 932), (160, (-13180)), (168, (-4633)), (176, (-4633)), (232, (-20957)), (240, (-20957))]

private def a557 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6395564 (by decide +kernel) [(8, 53286), (10, 14276), (32, (-22809)), (34, (-12397)), (48, (-32864)), (64, 25048), (68, 5615), (72, (-40872)), (80, (-6277)), (84, 2421), (96, 2811), (112, (-14793)), (128, 25048), (132, 5615), (136, (-40872)), (144, (-6277)), (148, 2421), (160, 2811), (176, (-14793))]

private def a558 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33965 (by decide +kernel) [(2, 41921), (8, 533), (10, 36216), (24, (-8301)), (32, (-12329)), (34, 9324), (36, 5718), (40, (-7366)), (42, (-175)), (48, (-39561)), (52, (-12097)), (56, (-32062)), (64, (-12329)), (66, 9324), (68, 5718), (72, (-7366)), (74, (-175)), (80, (-39561)), (84, (-12097)), (88, (-32062)), (98, 4036), (100, (-26160)), (106, 2310), (116, (-737)), (120, (-4964))]

private def a559 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(4, 28552), (6, (-6552)), (16, (-4771)), (20, 27152), (24, (-9454)), (32, (-4771)), (36, 27152), (40, (-9454)), (48, (-4771)), (52, 4714), (56, (-43240)), (64, 48754), (66, (-1522)), (70, (-10504)), (72, 31141), (74, (-23050)), (80, 12691), (84, 371), (88, 22900), (96, 12691), (100, 371), (104, 22900), (116, 12715), (120, 2186)]

private def a560 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(4, 14744), (6, 18045), (16, (-37024)), (20, 11548), (24, 20288), (32, (-37024)), (36, 11548), (40, 20288), (48, (-19329)), (52, (-11614)), (56, (-25899)), (64, 26288), (66, (-11640)), (70, 11439), (72, 30048), (74, 2663), (80, (-22860)), (84, (-1406)), (88, 25302), (96, (-22860)), (100, (-1406)), (104, 25302), (116, 3419), (120, (-15419))]

private def a561 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 34028 (by decide +kernel) [(8, (-35122)), (10, (-19580)), (16, (-35122)), (20, (-19580)), (24, (-18168)), (32, 23205), (34, 20979), (36, 20979), (40, 5149), (42, (-9064)), (48, 5149), (52, (-9064)), (56, (-1310)), (64, 23205), (66, 20979), (68, 20979), (72, 5149), (74, (-9064)), (80, 5149), (84, (-9064)), (88, (-1310)), (96, (-1748)), (98, 39347), (100, 39347), (106, 5165), (116, 5165), (120, 2791)]

private def a562 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 4) (by decide) 75 (by decide +kernel) [(132, (-20585)), (136, (-16728)), (137, 4747), (140, (-11283)), (144, (-16745)), (145, 4752), (148, (-11297)), (152, (-12869)), (153, 19053), (156, 435), (160, (-16773)), (161, 4760), (164, (-11319)), (168, (-12886)), (169, 19058), (172, 434), (176, (-12897)), (177, 19061), (180, 433), (185, 19096), (188, (-9394)), (264, 6879), (268, (-14087)), (272, 16773), (273, (-4760)), (276, (-2450)), (277, (-4258)), (280, 12719), (284, (-746)), (288, 16745), (289, (-4752)), (292, (-2467)), (293, (-4252)), (296, 12696), (300, (-747)), (304, 17833), (305, (-10595)), (309, (-6381)), (312, 1058), (316, 3139), (396, (-2920)), (400, (-2455)), (401, (-4246)), (404, 13779), (408, 3173), (412, (-316)), (416, (-2481)), (417, (-4221)), (420, 13798), (424, 3192), (428, (-318)), (436, 1524), (440, 2309), (444, (-2449)), (528, 6865), (532, (-14099)), (536, 12720), (540, (-745)), (544, 16728), (545, (-4747)), (548, (-2483)), (549, (-4237)), (552, 17828), (553, (-10583)), (557, (-6368)), (560, 12684), (564, (-748)), (568, 1059), (572, 3133), (660, (-2923)), (664, 3178), (668, (-315)), (672, (-2491)), (673, (-4217)), (676, 13810), (684, 1526), (688, 3210), (692, (-320)), (696, 2310), (700, (-2452)), (792, 2928), (796, (-1383)), (800, 17819), (801, (-10564)), (808, (-20195)), (812, (-1921)), (816, (-20190)), (820, (-1922)), (824, 2019), (828, 2456), (924, (-1070)), (929, (-6347)), (932, 1530), (936, (-1918)), (940, (-1298)), (944, (-1916)), (948, (-1299)), (952, 1301), (956, (-734)), (1056, 6842), (1060, (-14119)), (1064, 12700), (1068, (-746)), (1072, 12686), (1076, (-747)), (1080, 1060), (1084, 3122), (1188, (-2928)), (1192, 3207), (1196, (-317)), (1200, 3219), (1204, (-319)), (1208, 2313), (1212, (-2456)), (1320, 2923), (1324, (-1385)), (1328, (-20181)), (1332, (-1919)), (1336, 2020), (1340, 2452), (1452, (-1074)), (1456, (-1917)), (1460, (-1301)), (1464, 1299), (1468, (-737)), (1584, 2920), (1588, (-1387)), (1592, 2021), (1596, 2449), (1716, (-1076)), (1720, 1298), (1724, (-738)), (1848, 3220), (1852, 2209)]

private def a563 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 36066 (by decide +kernel) [(4, (-9516)), (6, 22296), (16, (-8383)), (20, (-13010)), (24, 25148), (32, (-8383)), (36, (-13010)), (40, 25148), (48, 8374), (52, (-2183)), (56, 49996), (64, (-59276)), (66, (-142)), (70, 9362), (72, (-6499)), (74, (-12389)), (80, (-23812)), (84, (-1881)), (88, 7512), (96, (-23812)), (100, (-1881)), (104, 7512), (116, 3254), (120, 5685)]

private def a564 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 34028 (by decide +kernel) [(8, (-26466)), (10, (-17447)), (16, (-26466)), (20, (-17447)), (24, (-23015)), (32, 28445), (34, 21615), (36, 21615), (40, (-4354)), (42, (-20236)), (48, (-4354)), (52, (-20236)), (56, (-224)), (64, 28445), (66, 21615), (68, 21615), (72, (-4354)), (74, (-20236)), (80, (-4354)), (84, (-20236)), (88, (-224)), (96, 4044), (98, 29411), (100, 29411), (106, 15980), (116, 15980), (120, 1611)]

private def a565 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 4) (by decide) 75 (by decide +kernel) [(132, (-8570)), (136, 4750), (137, 4282), (140, 12355), (144, 3516), (145, 3170), (148, 13277), (152, (-5403)), (153, (-15183)), (156, (-12430)), (160, 11666), (161, 10517), (164, 7191), (168, (-3287)), (169, (-28245)), (172, (-5590)), (176, (-3607)), (177, (-26267)), (180, (-6626)), (185, 4539), (188, 17372), (264, 4486), (268, (-11869)), (272, (-11666)), (273, (-10517)), (276, 2155), (277, 12097), (280, 388), (284, 4332), (288, (-3516)), (289, (-3170)), (292, 4272), (293, (-965)), (296, (-5697)), (300, 11171), (304, 9), (305, 25344), (309, (-2376)), (312, (-2604)), (316, (-9092)), (396, 4253), (400, 2770), (401, 14315), (404, 14022), (408, (-1931)), (412, (-2210)), (416, 829), (417, (-13392)), (420, (-2995)), (424, (-18948)), (428, 258), (436, 5317), (440, 564), (444, 4326), (528, 5547), (532, (-12917)), (536, (-1582)), (540, 5695), (544, (-4750)), (545, (-4282)), (548, 4566), (549, 3231), (552, 623), (553, 27562), (557, (-2938)), (560, (-6745)), (564, 11498), (568, (-1242)), (572, (-11244)), (660, 3148), (664, (-3228)), (668, (-1770)), (672, 508), (673, (-11414)), (676, (-418)), (684, 4746), (688, (-17668)), (692, 325), (696, (-393)), (700, 3202), (792, (-10446)), (796, 3649), (800, (-3435)), (801, 12917), (808, 15326), (812, (-7029)), (816, 14029), (820, (-7415)), (824, 1146), (828, (-10626)), (924, (-85)), (929, 774), (932, 8516), (936, (-3259)), (940, (-2699)), (944, (-4217)), (948, (-1997)), (952, 6628), (956, 167), (1056, (-1462)), (1060, (-5997)), (1064, 5338), (1068, 3536), (1072, 6259), (1076, 2500), (1080, (-10240)), (1084, 2964), (1188, 10446), (1192, (-11680)), (1196, (-2210)), (1200, (-9103)), (1204, (-2584)), (1208, 5928), (1212, 10626), (1320, (-3148)), (1324, 3208), (1328, 22594), (1332, (-1094)), (1336, (-1763)), (1340, (-3202)), (1452, 321), (1456, (-1665)), (1460, (-6628)), (1464, 1997), (1468, (-632)), (1584, (-4253)), (1588, 3275), (1592, (-1323)), (1596, (-4326)), (1716, 260), (1720, 2699), (1724, (-511)), (1848, (-496)), (1852, 977)]

private def a566 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2167307 (by decide +kernel) (colorLabel 241 2 1707371672025178600680471944342122063309669842925106775479636 0) (by intro p; simp [colorLabel]) (by decide)

private def a567 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2334320 (by decide +kernel) (colorLabel 120 128 1773775771483218183436609405931487143090499700096506028901730424593580032 0) (by intro p; simp [colorLabel]) (by decide)

private def a568 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2334320 (by decide +kernel) (colorLabel 120 128 1773775771483218183340828436054616782149062891957897674375054365839851520 0) (by intro p; simp [colorLabel]) (by decide)

private def a569 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2200150 (by decide +kernel) (colorLabel 3 20 1773748818145887209121766107593324411835764917504927163486890919915950080 0) (by intro p; simp [colorLabel]) (by decide)

private def a570 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2165097 (by decide +kernel) (colorLabel 16 10 454087055818798903892320939872001790178871879673663462913074838459224424512 0) (by intro p; simp [colorLabel]) (by decide)

private def a571 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6395492 (by decide +kernel) (colorLabel 11 32 1773775778065336846253420251529577998294957817840820506495554259088572416 0) (by intro p; simp [colorLabel]) (by decide)

private def a572 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2168333 (by decide +kernel) (colorLabel 150 0 1766874025162144905748274824208454843213635085046074910627860974917386496 1606938044258990275541962092341162602522202993782792835301376)

private def a573 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2201256 (by decide +kernel) (colorLabel 135 0 1766847071773385636338463141481197557441153770958916735674105314523742464 0)

private def a574 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2201172 (by decide +kernel) (colorLabel 252 0 1773775771071842044010534231239974302552512836965814197686372353236533248 0)

private def a575 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2200150 (by decide +kernel) (colorLabel 23 0 6928713288465298667635787441705113004958260811125618944866090582278144 1766847064778384329583297501099730439003973867140190450483979985388306432)

private def a576 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2132337 (by decide +kernel) (colorLabel 252 0 454079695755413945068116153403154962265909370890533450463247347379847102532 0)

private def a577 : PreparedRow 25 9 Facts :=
  packFreeMass (k := 7) (by decide) 2132337 (by decide +kernel) (colorLabel 248 0 452312848690635661172160620627802633236327610768422909621407119441274404932 1766847064778384329583297500742918515827483896875618958121606201292619776)

private def a578 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2136499 (by decide +kernel) (colorLabel 57 192 533553647507867864947821501683666721322778923522776643928148 0) (by intro p; simp [colorLabel]) (by decide)

private def a579 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201260 (by decide +kernel) [(8, 10149), (10, (-47224)), (32, 4186), (34, (-38258)), (40, 5642), (42, (-14921)), (48, (-6397)), (64, (-3988)), (68, 24931), (72, 16329), (80, (-11891)), (84, (-12684)), (96, 20929), (112, 5580), (128, 3087), (130, (-13830)), (132, 44198), (136, 14814), (138, (-7667)), (144, 2170), (148, 34032), (160, 440), (162, (-20582)), (176, 11862), (196, (-6699)), (212, (-3157))]

private def a580 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, (-18367)), (12, (-1549)), (16, (-41890)), (18, 30386), (20, (-800)), (48, (-13157)), (50, 30193), (64, (-47050)), (68, 11945), (72, (-7504)), (76, 28349), (80, (-9222)), (96, 12627), (104, 25509), (112, 10796), (128, (-22664)), (130, (-3011)), (132, (-23714)), (136, (-3953)), (140, 7409), (146, (-9005)), (160, 446), (162, 17687), (168, (-6268)), (178, 4934), (192, 935), (200, (-3029)), (224, 2263), (232, (-6347))]

private def a581 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2202338 (by decide +kernel) [(4, (-47305)), (6, (-5967)), (16, 62852), (20, 14619), (48, 2267), (64, (-6555)), (68, 21889), (72, 31374), (80, 10275), (96, 2176), (104, (-4303)), (112, (-2832)), (128, 8645), (130, (-11698)), (134, (-3698)), (136, 2716), (138, (-7913)), (144, (-27907)), (160, 3522), (168, (-27896)), (176, 4340), (200, 179), (232, (-5532))]

private def a582 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, 23695), (8, (-9871)), (10, (-3991)), (12, (-21200)), (18, (-41034)), (32, (-18327)), (34, 34355), (40, 34455), (48, 706), (50, (-6331)), (72, (-10275)), (76, (-11553)), (96, 16285), (104, (-21081)), (112, 21951), (128, (-8071)), (130, 8392), (132, (-31705)), (140, 9206), (144, (-5526)), (146, (-2563)), (148, 12484), (160, 6620), (176, 3560), (192, (-4209)), (196, 1643), (204, 17905), (208, (-12906)), (212, 19802), (224, 7076), (240, 24348)]

private def a583 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, (-18659)), (8, (-4498)), (10, (-203)), (12, 24266), (18, 23347), (32, (-13161)), (34, (-10030)), (40, 16919), (48, 8817), (50, 33223), (72, 4280), (76, (-56072)), (96, 10943), (104, (-10451)), (112, (-2883)), (128, (-8686)), (130, (-2896)), (132, (-5686)), (140, 3243), (144, 3426), (146, 25310), (148, (-18001)), (160, 2840), (176, (-5873)), (192, (-3146)), (196, (-7482)), (204, (-7588)), (208, (-10187)), (212, 42202), (224, 11507), (240, (-8382))]

private def a584 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2202338 (by decide +kernel) [(4, 33893), (6, (-22011)), (16, 19201), (20, 45853), (48, (-33257)), (64, 41445), (68, 1042), (72, (-25064)), (80, 6740), (96, 1411), (104, 9211), (112, (-724)), (128, 7491), (130, (-31339)), (134, 12002), (136, 694), (138, (-13280)), (144, (-13752)), (160, (-4209)), (168, 10021), (176, 24582), (200, 5084), (232, 3655)]

private def a585 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201260 (by decide +kernel) [(8, (-9502)), (10, 15202), (32, (-28287)), (34, 3609), (40, (-1681)), (42, 31011), (48, 3436), (64, (-16442)), (68, 38930), (72, (-4351)), (80, 18226), (84, (-37876)), (96, 280), (112, (-12)), (128, (-6706)), (130, (-20063)), (132, (-26707)), (136, 3753), (138, (-26545)), (144, 5214), (148, 35299), (160, 4352), (162, 4321), (176, (-13279)), (196, (-16329)), (212, 26156)]

private def a586 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201256 (by decide +kernel) [(8, 2005), (10, (-2175)), (32, (-386)), (34, (-9796)), (40, 31508), (42, (-2763)), (48, 29819), (64, 42031), (68, 20497), (72, 862), (80, 18799), (84, 15145), (96, 16480), (112, 4771), (128, (-975)), (130, (-10526)), (132, (-55)), (134, (-54766)), (136, (-15271)), (138, 15364), (144, (-22325)), (148, (-8649)), (160, (-200)), (162, 5136), (176, (-1997)), (196, (-105)), (212, 27515)]

private def a587 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(2, 2473), (6, 53181), (16, (-5343)), (18, 7506), (24, (-38532)), (48, (-18907)), (56, (-1101)), (64, 12939), (66, 9737), (68, 8159), (70, 7963), (72, 12085), (80, 11022), (88, 18255), (96, (-4355)), (100, (-20712)), (104, 75), (112, (-4401)), (120, (-23004)), (128, 12939), (130, 9737), (132, 8159), (134, 7963), (136, 12085), (144, 11022), (152, 18255), (160, (-4355)), (164, (-20712)), (168, 75), (176, (-4401)), (184, (-23004)), (192, (-12101)), (196, 2934), (200, (-24872)), (224, (-32)), (228, 20406), (232, (-8262))]

private def a588 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132131 (by decide +kernel) [(2, (-41774)), (4, 24079), (6, (-8812)), (10, 7488), (20, 18643), (36, 18643), (52, (-21658)), (64, (-11971)), (66, 15303), (68, 3154), (72, 5970), (74, 2609), (80, 20854), (84, 5130), (88, (-28289)), (96, 20854), (100, 5130), (104, (-28289)), (112, 2152), (116, 483), (120, 1835), (128, (-11971)), (130, 15303), (132, 3154), (136, 5970), (138, 2609), (144, 20854), (148, 5130), (152, (-28289)), (160, 20854), (164, 5130), (168, (-28289)), (176, 2152), (180, 483), (184, 1835), (192, 3000), (200, 14032), (208, (-8448)), (216, 7170), (224, (-8448)), (232, 7170), (240, 1570), (248, 1145)]

private def a589 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, 12010), (12, 30047), (16, 18876), (18, (-1298)), (20, 15035), (48, 27019), (50, 31218), (64, (-39512)), (68, 21195), (72, 360), (76, (-28668)), (80, 24321), (96, 3426), (104, (-23015)), (112, (-5701)), (128, (-12753)), (130, (-13718)), (132, (-12163)), (136, (-11133)), (140, (-9366)), (146, 2591), (160, (-381)), (162, (-30410)), (168, 13624), (178, 15498), (192, (-6830)), (200, (-22182)), (224, (-7503)), (232, 1868)]

private def a590 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, (-12998)), (12, (-8700)), (16, (-4026)), (18, (-16473)), (20, (-3536)), (48, 7370), (50, 17779), (64, (-10340)), (68, (-33490)), (72, 7107), (76, 17649), (80, 1092), (96, (-15120)), (104, (-20496)), (112, (-21279)), (128, 26452), (130, 47442), (132, (-37454)), (136, (-11458)), (140, 4076), (146, 9198), (160, 424), (162, (-3515)), (168, 1389), (178, 31137), (192, (-17683)), (200, 14246), (224, 2390), (232, 17338)]

private def a591 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, 14874), (8, (-8124)), (10, 21900), (12, (-11271)), (18, 8831), (32, (-20233)), (34, (-17397)), (40, (-15296)), (48, 3751), (50, (-44647)), (72, (-25882)), (76, (-20202)), (96, 2019), (104, (-13934)), (112, (-18801)), (128, 55597), (130, (-7073)), (132, 6787), (140, 1037), (144, 7383), (146, 2509), (148, 14711), (160, (-9334)), (176, (-3892)), (192, 7372), (196, 11934), (204, (-8695)), (208, (-9723)), (212, 21868), (224, 5142), (240, 2407)]

private def a592 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6395564 (by decide +kernel) [(8, (-25938)), (10, 58697), (32, (-23095)), (34, 18639), (42, 643), (48, (-44443)), (64, (-17040)), (68, (-4429)), (72, (-3675)), (80, (-7476)), (84, 14300), (96, (-7074)), (112, (-259)), (128, (-17040)), (132, (-4429)), (136, (-3675)), (144, (-7476)), (148, 14300), (160, (-7074)), (176, (-259)), (196, (-41923))]

private def a593 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201100 (by decide +kernel) [(10, (-49091)), (12, 49091), (32, 3257), (34, 33534), (40, (-8714)), (42, (-24496)), (48, (-17361)), (50, (-5505)), (64, (-3257)), (68, (-33534)), (72, 8714), (76, 24496), (80, 17361), (84, 5505), (130, (-13183)), (132, 13183), (138, 1193), (140, (-1193)), (146, 15706), (148, (-15706)), (160, 1280), (162, 278), (176, (-63)), (178, (-4858)), (192, (-1280)), (196, (-278)), (208, 63), (212, 4858)]

private def a594 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6395492 (by decide +kernel) [(16, (-27483)), (18, (-24211)), (20, (-46732)), (32, (-32731)), (34, 28646), (40, (-6791)), (42, 513), (50, (-27488)), (64, 12789), (68, 19093), (72, 11442), (80, (-3520)), (84, 4786), (96, (-822)), (104, (-1866)), (128, 12789), (132, 19093), (136, 11442), (144, (-3520)), (148, 4786), (160, (-822)), (168, (-1866)), (192, 3988), (196, (-2657)), (200, 48589)]

private def a595 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(2, (-36097)), (6, 19652), (16, (-23096)), (18, (-20122)), (24, 27148), (48, (-34443)), (56, 17419), (64, (-3116)), (66, 2125), (68, 8918), (70, (-6905)), (72, 17894), (80, (-34367)), (88, (-742)), (96, 4266), (100, 10274), (104, 18302), (112, (-2442)), (120, (-11615)), (128, (-3116)), (130, 2125), (132, 8918), (134, (-6905)), (136, 17894), (144, (-34367)), (152, (-742)), (160, 4266), (164, 10274), (168, 18302), (176, (-2442)), (184, (-11615)), (192, (-9014)), (196, (-21550)), (200, 8116), (224, 115), (228, (-6141)), (232, (-3286))]

private def a596 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6463056 (by decide +kernel) [(16, (-1791)), (18, (-2786)), (20, (-17421)), (22, (-30637)), (32, 61106), (40, 23402), (48, (-17568)), (64, (-4741)), (66, (-7938)), (72, 18894), (82, (-13265)), (96, (-276)), (104, 2973), (128, 11216), (132, 489), (136, (-1124)), (140, (-23817)), (148, 6576), (160, (-2084)), (168, (-51747)), (192, 172), (200, 10460)]

private def a597 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201172 (by decide +kernel) [(16, 1500), (18, 24924), (20, 5800), (32, 1500), (34, 24924), (40, 5800), (48, (-18132)), (50, 35312), (64, (-32557)), (68, (-8130)), (72, (-8130)), (76, (-43199)), (80, 2778), (84, (-136)), (96, 2778), (104, (-136)), (128, (-3772)), (130, (-1991)), (132, (-26518)), (136, (-26518)), (140, 13795), (144, 12654), (146, 296), (148, 327), (160, 12654), (162, 296), (168, 327), (192, (-5631)), (196, (-29610)), (200, (-29610)), (204, 17762)]

private def a598 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, (-25607)), (12, 26836), (16, 8169), (18, (-18338)), (20, 29811), (48, (-53263)), (50, (-4381)), (64, 4656), (68, 28252), (72, 29128), (76, (-1331)), (80, 16555), (96, 8761), (104, 5208), (112, 2333), (128, 7919), (130, 6384), (132, (-2470)), (136, (-2562)), (140, 29408), (146, (-17809)), (160, 1104), (162, (-17805)), (168, (-9381)), (178, 12818), (192, 9653), (200, 19691), (224, (-1966)), (232, 8325)]

private def a599 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2334320 (by decide +kernel) [(16, 14046), (18, 8082), (20, 8082), (22, (-56681)), (32, (-24510)), (40, 15154), (48, 6156), (64, (-24510)), (72, 15154), (80, 6156), (96, 37535), (104, (-16876)), (128, (-50)), (130, (-2144)), (132, (-2144)), (134, (-9287)), (136, 53557), (160, 5698), (168, 375), (192, 5698), (200, 375)]

private def a600 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(260, (-33488)), (272, 2261), (273, 10909), (276, (-502)), (280, 5178), (281, 20066), (288, 2261), (289, 10909), (292, (-502)), (296, 5178), (297, 20066), (304, 237), (305, 339), (312, 731), (313, (-21143)), (320, 2261), (321, 10909), (324, (-502)), (328, 5178), (329, 20066), (336, 237), (337, 339), (344, 731), (345, (-21143)), (352, 237), (353, 339), (360, 731), (361, (-21143)), (1040, 6212), (1044, 4836), (1048, (-9763)), (1056, 15831), (1057, (-10851)), (1060, 1779), (1061, (-4853)), (1064, 2235), (1065, (-1342)), (1072, (-1693)), (1080, (-4469)), (1088, 15831), (1089, (-10851)), (1092, 1779), (1093, (-4853)), (1096, 2235), (1097, (-1342)), (1104, (-1693)), (1112, (-4469)), (1120, 839), (1121, 987), (1128, (-1283)), (1129, (-8343)), (1300, (-1478)), (1304, (-8759)), (1312, 1779), (1313, (-4853)), (1316, 2965), (1320, (-735)), (1321, 4337), (1328, 1864), (1336, 1063), (1344, 1779), (1345, (-4853)), (1348, 2965), (1352, (-735)), (1353, 4337), (1360, 1864), (1368, 1063), (1377, 19953), (1385, 2720), (1560, 2478), (1568, 2235), (1569, (-1342)), (1572, (-735)), (1573, 4337), (1576, (-12200)), (1584, (-5001)), (1592, 6178), (1600, 2235), (1601, (-1342)), (1604, (-735)), (1605, 4337), (1608, (-12200)), (1616, (-5001)), (1624, 6178), (1632, 524), (1633, (-7527)), (1640, 17803), (2080, 6212), (2084, 4836), (2088, (-9763)), (2096, (-1693)), (2104, (-4469)), (2112, 15831), (2113, (-10851)), (2116, 1779), (2117, (-4853)), (2120, 2235), (2121, (-1342)), (2128, 839), (2129, 987), (2136, (-1283)), (2137, (-8343)), (2144, (-1693)), (2152, (-4469)), (2340, (-1478)), (2344, (-8759)), (2352, 1864), (2360, 1063), (2368, 1779), (2369, (-4853)), (2372, 2965), (2376, (-735)), (2377, 4337), (2385, 19953), (2393, 2720), (2400, 1864), (2408, 1063), (2600, 2478), (2608, (-5001)), (2616, 6178), (2624, 2235), (2625, (-1342)), (2628, (-735)), (2629, 4337), (2632, (-12200)), (2640, 524), (2641, (-7527)), (2648, 17803), (2656, (-5001)), (2664, 6178), (3120, (-906)), (3128, (-2252)), (3136, 839), (3137, 987), (3141, 19953), (3144, 524), (3145, (-7527)), (3152, (-1921)), (3160, (-2339)), (3168, (-1921)), (3176, (-2339)), (3640, (-5099)), (3648, (-1283)), (3649, (-8343)), (3653, 2720), (3656, 17803), (3664, (-2339)), (3672, 1950), (3680, (-2339)), (3688, 1950), (4160, 6212), (4164, 4836), (4168, (-9763)), (4176, (-1693)), (4184, (-4469)), (4192, (-1693)), (4200, (-4469)), (4420, (-1478)), (4424, (-8759)), (4432, 1864), (4440, 1063), (4448, 1864), (4456, 1063), (4680, 2478), (4688, (-5001)), (4696, 6178), (4704, (-5001)), (4712, 6178), (5200, (-906)), (5208, (-2252)), (5216, (-1921)), (5224, (-2339)), (5720, (-5099)), (5728, (-2339)), (5736, 1950), (6240, (-906)), (6248, (-2252)), (6760, (-5099))]

private def a601 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201256 (by decide +kernel) [(8, 38793), (10, 14900), (32, (-2380)), (34, (-25681)), (40, (-20322)), (42, (-5717)), (48, (-30144)), (64, 10226), (68, 43291), (72, (-21514)), (80, (-21393)), (84, (-8349)), (96, 5016), (112, 10594), (128, 16457), (130, 1373), (132, (-1714)), (134, (-8735)), (136, (-17348)), (138, 8710), (144, 1793), (148, 23044), (160, 8024), (162, (-33166)), (176, (-26150)), (196, (-68)), (212, (-6013))]

private def a602 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(260, 2792), (272, 17264), (273, 4721), (276, 742), (280, (-8140)), (281, 17544), (288, 17264), (289, 4721), (292, 742), (296, (-8140)), (297, 17544), (304, (-10563)), (305, (-5007)), (312, 4243), (313, (-5927)), (320, 17264), (321, 4721), (324, 742), (328, (-8140)), (329, 17544), (336, (-10563)), (337, (-5007)), (344, 4243), (345, (-5927)), (352, (-10563)), (353, (-5007)), (360, 4243), (361, (-5927)), (1040, (-8386)), (1044, (-17492)), (1048, 11105), (1056, (-11896)), (1057, 16746), (1060, (-5791)), (1061, 1950), (1064, (-9038)), (1065, (-10851)), (1072, 6522), (1080, (-6439)), (1088, (-11896)), (1089, 16746), (1092, (-5791)), (1093, 1950), (1096, (-9038)), (1097, (-10851)), (1104, 6522), (1112, (-6439)), (1120, 790), (1121, 236), (1128, (-6727)), (1129, (-12271)), (1300, 6201), (1304, (-1985)), (1312, (-5791)), (1313, 1950), (1316, (-2286)), (1320, 3658), (1321, (-2500)), (1328, 929), (1336, (-4503)), (1344, (-5791)), (1345, 1950), (1348, (-2286)), (1352, 3658), (1353, (-2500)), (1360, 929), (1368, (-4503)), (1377, (-2272)), (1385, 6698), (1560, (-4002)), (1568, (-9038)), (1569, (-10851)), (1572, 3658), (1573, (-2500)), (1576, 13836), (1584, 1799), (1592, 5271), (1600, (-9038)), (1601, (-10851)), (1604, 3658), (1605, (-2500)), (1608, 13836), (1616, 1799), (1624, 5271), (1632, (-837)), (1633, (-3960)), (1640, 10281), (2080, (-8386)), (2084, (-17492)), (2088, 11105), (2096, 6522), (2104, (-6439)), (2112, (-11896)), (2113, 16746), (2116, (-5791)), (2117, 1950), (2120, (-9038)), (2121, (-10851)), (2128, 790), (2129, 236), (2136, (-6727)), (2137, (-12271)), (2144, 6522), (2152, (-6439)), (2340, 6201), (2344, (-1985)), (2352, 929), (2360, (-4503)), (2368, (-5791)), (2369, 1950), (2372, (-2286)), (2376, 3658), (2377, (-2500)), (2385, (-2272)), (2393, 6698), (2400, 929), (2408, (-4503)), (2600, (-4002)), (2608, 1799), (2616, 5271), (2624, (-9038)), (2625, (-10851)), (2628, 3658), (2629, (-2500)), (2632, 13836), (2640, (-837)), (2641, (-3960)), (2648, 10281), (2656, 1799), (2664, 5271), (3120, 398), (3128, 2818), (3136, 790), (3137, 236), (3141, (-2272)), (3144, (-837)), (3145, (-3960)), (3152, 478), (3160, 5095), (3168, 478), (3176, 5095), (3640, (-4636)), (3648, (-6727)), (3649, (-12271)), (3653, 6698), (3656, 10281), (3664, 5095), (3672, 5819), (3680, 5095), (3688, 5819), (4160, (-8386)), (4164, (-17492)), (4168, 11105), (4176, 6522), (4184, (-6439)), (4192, 6522), (4200, (-6439)), (4420, 6201), (4424, (-1985)), (4432, 929), (4440, (-4503)), (4448, 929), (4456, (-4503)), (4680, (-4002)), (4688, 1799), (4696, 5271), (4704, 1799), (4712, 5271), (5200, 398), (5208, 2818), (5216, 478), (5224, 5095), (5720, (-4636)), (5728, 5095), (5736, 5819), (6240, 398), (6248, 2818), (6760, (-4636))]

private def a603 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(64, (-28341)), (66, 13447), (68, 14837), (70, 9506), (72, (-28124)), (80, 2416), (88, (-5436)), (96, 5969), (100, (-37033)), (104, 25471), (112, 5555), (120, 28150), (128, 28341), (130, (-13447)), (132, (-14837)), (134, (-9506)), (136, 28124), (144, (-2416)), (152, 5436), (160, (-5969)), (164, 37033), (168, (-25471)), (176, (-5555)), (184, (-28150))]

private def a604 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201260 (by decide +kernel) [(8, (-43274)), (10, (-30671)), (32, 5343), (34, 40730), (40, (-16506)), (42, (-5278)), (48, 12343), (64, (-3324)), (68, 661), (72, (-17553)), (80, (-6966)), (84, 7978), (96, (-1757)), (112, (-15880)), (128, 2681), (130, (-6785)), (132, 21185), (136, (-30139)), (138, (-2148)), (144, (-33932)), (148, 20450), (160, (-2072)), (162, 24582), (176, 10750), (196, (-25505)), (212, 510)]

private def a605 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132275 (by decide +kernel) [(2, 32029), (4, 32029), (6, 19370), (18, (-16382)), (36, (-16382)), (64, (-26144)), (66, 2840), (68, 2840), (72, 22156), (80, (-2838)), (82, 2448), (88, (-20586)), (96, (-2838)), (100, 2448), (104, (-20586)), (112, (-26639)), (120, 22375), (128, (-26144)), (130, 2840), (132, 2840), (136, 22156), (144, (-2838)), (146, 2448), (152, (-20586)), (160, (-2838)), (164, 2448), (168, (-20586)), (176, (-26639)), (184, 22375), (200, (-2432)), (216, (-1971)), (232, (-1971)), (248, 21673)]

private def a606 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2202338 (by decide +kernel) [(4, (-674)), (6, (-43031)), (16, (-1511)), (20, 25086), (48, 324), (64, (-39633)), (68, (-11408)), (72, 22857), (80, 26722), (96, (-2650)), (104, (-14839)), (112, 15438), (128, (-10875)), (130, (-2697)), (134, 7293), (136, 12327), (138, 19681), (144, (-8639)), (160, (-7889)), (168, 53961), (176, (-16685)), (200, 8238), (232, 491)]

private def a607 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201256 (by decide +kernel) [(8, (-18224)), (10, 23344), (32, (-5494)), (34, (-17876)), (40, (-3821)), (42, (-23907)), (48, 19079), (64, (-45293)), (68, 23839), (72, (-31497)), (80, 12160), (84, 15785), (96, (-8276)), (112, (-27650)), (128, 2263), (130, (-19410)), (132, 920), (134, 1537), (136, 10013), (138, (-9935)), (144, 5065), (148, 10804), (160, 13382), (162, (-10055)), (176, 17645), (196, (-389)), (212, 40781)]

private def a608 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(272, 359), (273, (-7985)), (276, 31164), (280, (-7255)), (281, 30894), (288, (-128)), (289, 2853), (292, (-11134)), (296, 2592), (297, (-11038)), (304, 15263), (305, (-1961)), (312, 3616), (313, 12428), (320, (-231)), (321, 5132), (324, (-20030)), (328, 4663), (329, (-19856)), (336, 8484), (337, (-1090)), (344, 2010), (345, 6908), (352, (-23747)), (353, 3051), (360, (-5626)), (361, (-19336)), (1040, 7761), (1044, (-6025)), (1048, (-9128)), (1056, 9728), (1057, (-1362)), (1060, 8324), (1061, 15410), (1064, 1151), (1065, 6092), (1072, (-2956)), (1080, (-4376)), (1088, 5408), (1089, (-757)), (1092, 9979), (1093, 10528), (1096, 1059), (1097, 10209), (1104, (-2684)), (1112, (-9858)), (1120, 13192), (1121, (-1821)), (1128, 2414), (1129, 6870), (1300, (-3209)), (1304, (-11571)), (1312, (-8033)), (1313, 9414), (1316, 2460), (1320, 1000), (1321, (-1387)), (1328, 712), (1336, (-1496)), (1344, (-9818)), (1345, 3271), (1348, 1368), (1352, 1123), (1353, (-2026)), (1360, 1631), (1368, (-582)), (1377, 6217), (1385, 719), (1560, (-4785)), (1568, (-129)), (1569, (-14760)), (1572, (-733)), (1573, 2449), (1576, (-4059)), (1584, 1415), (1592, 7871), (1600, (-491)), (1601, (-15028)), (1604, (-975)), (1605, 2617), (1608, (-2256)), (1616, 1150), (1624, 10152), (1632, 3722), (1633, 9468), (1640, 1236), (2080, (-2773)), (2084, 2152), (2088, 3261), (2096, 224), (2104, 18316), (2112, (-15136)), (2113, 2119), (2116, 1494), (2117, (-18681)), (2120, (-660)), (2121, 8936), (2128, (-4713)), (2129, 651), (2136, (-862)), (2137, (-2455)), (2144, 1791), (2152, (-13230)), (2340, 1146), (2344, 4134), (2352, (-3062)), (2360, (-2261)), (2368, (-1946)), (2369, (-19942)), (2372, (-3828)), (2376, (-25)), (2377, (-1230)), (2385, (-2221)), (2393, (-257)), (2400, 2225), (2408, 3003), (2600, 1710), (2608, 305), (2616, (-9783)), (2624, (-929)), (2625, 4551), (2628, (-390)), (2629, (-423)), (2632, 6315), (2640, (-1330)), (2641, (-3383)), (2648, (-442)), (2656, (-1222)), (2664, 3344), (3120, 419), (3128, 83), (3136, (-8479)), (3137, 1170), (3141, (-3996)), (3144, (-2392)), (3145, (-6085)), (3152, 912), (3160, (-1424)), (3168, (-326)), (3176, (-471)), (3640, (-2998)), (3648, (-1552)), (3649, (-4416)), (3653, (-462)), (3656, (-794)), (3664, (-1104)), (3672, (-2197)), (3680, 1374), (3688, 785), (4160, (-4988)), (4164, 3872), (4168, 5867), (4176, 1165), (4184, 17607), (4192, 2460), (4200, (-8458)), (4420, 2062), (4424, 7437), (4432, (-2937)), (4440, (-1507)), (4448, 1432), (4456, 2842), (4680, 3076), (4688, (-194)), (4696, (-11215)), (4704, (-1455)), (4712, (-369)), (5200, 233), (5208, 46), (5216, (-586)), (5224, 50), (5720, (-1667)), (5728, 1575), (5736, 1412), (6240, (-652)), (6248, (-129)), (6760, 4665)]

private def a609 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201100 (by decide +kernel) [(8, (-5006)), (10, 12955), (12, 12955), (32, (-30416)), (34, (-10583)), (40, (-1164)), (42, 999), (48, 8157), (50, 11602), (64, (-30416)), (68, (-10583)), (72, (-1164)), (76, 999), (80, 8157), (84, 11602), (96, (-29817)), (112, (-39672)), (128, 47144), (130, (-2265)), (132, (-2265)), (136, (-34818)), (138, (-9751)), (140, (-9751)), (146, 22664), (148, 22664), (160, 938), (162, 859), (176, 793), (178, (-3747)), (192, 938), (196, 859), (208, 793), (212, (-3747))]

private def a610 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1118 (by decide +kernel) [(520, (-27272)), (528, (-6038)), (529, 11260), (536, (-21202)), (544, 4782), (545, 6549), (548, 12194), (549, (-11076)), (552, (-9233)), (560, 1202), (561, 8027), (576, 4782), (577, 6549), (580, 12194), (581, (-11076)), (584, (-9233)), (592, 1202), (593, 8027), (612, 25817), (613, (-14275)), (1040, (-27272)), (1048, (-21202)), (1056, 4782), (1057, 6549), (1060, 12194), (1061, (-11076)), (1064, 1202), (1065, 8027), (1072, (-9233)), (1088, 4782), (1089, 6549), (1092, 12194), (1093, (-11076)), (1096, 1202), (1097, 8027), (1104, (-9233)), (1124, 25817), (1125, (-14275)), (1560, 8740), (1568, (-3249)), (1569, (-5115)), (1572, (-21005)), (1573, 19026), (1576, (-2658)), (1584, (-2658)), (1600, (-3249)), (1601, (-5115)), (1604, (-21005)), (1605, 19026), (1608, (-2658)), (1616, (-2658)), (1637, (-1830)), (2080, 2464), (2084, 2391), (2088, (-941)), (2096, (-941)), (2112, 16743), (2113, (-4207)), (2116, 6210), (2117, (-12794)), (2120, 3731), (2121, 4841), (2128, 3731), (2129, 4841), (2148, 6851), (2340, (-4916)), (2344, 4991), (2352, 4991), (2368, 6210), (2369, (-12794)), (2372, 17701), (2376, 2698), (2377, 3750), (2384, 2698), (2385, 3750), (2404, 5567), (2600, 494), (2608, 5712), (2624, 3731), (2625, 4841), (2628, 2698), (2629, 3750), (2632, (-8490)), (2641, (-5264)), (2660, (-2448)), (3120, 494), (3136, 3731), (3137, 4841), (3140, 2698), (3141, 3750), (3145, (-5264)), (3152, (-8490)), (3172, (-2448)), (4160, 2464), (4164, 2391), (4168, (-941)), (4176, (-941)), (4196, 6851), (4420, (-4916)), (4424, 4991), (4432, 4991), (4452, 5567), (4680, 494), (4688, 5712), (4708, (-2448)), (5200, 494), (5220, (-2448)), (6500, 9866)]

private def a611 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168489 (by decide +kernel) [(2, (-45065)), (6, (-15747)), (8, (-7041)), (10, (-24060)), (32, 31104), (34, (-19217)), (40, 2389), (48, (-11651)), (72, 22588), (96, (-17982)), (104, 30304), (112, (-16348)), (128, (-3009)), (132, (-1507)), (134, (-9192)), (136, (-16237)), (144, (-26818)), (148, 9040), (176, (-11465)), (192, 4086), (196, 9887), (200, 13783), (208, (-5822)), (212, 44323), (240, 813)]

private def a612 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168405 (by decide +kernel) [(2, 12087), (16, 38500), (18, (-5800)), (20, 220), (32, 38500), (34, (-5800)), (40, 220), (48, (-21752)), (80, 11043), (84, (-37628)), (96, 11043), (104, (-37628)), (112, (-18989)), (128, (-9011)), (130, (-27704)), (132, 7716), (136, 7716), (140, (-17333)), (148, 2220), (168, 2220), (192, 17533), (196, (-2439)), (200, (-2439)), (204, 34613), (212, (-7657)), (232, (-7657))]

private def a613 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2198834 (by decide +kernel) [(4, (-8873)), (6, 35805), (32, (-40088)), (36, 21880), (40, (-18178)), (48, (-15358)), (56, 387), (64, (-40088)), (68, 21880), (72, (-18178)), (80, (-15358)), (88, 387), (96, (-4863)), (104, 30974), (112, 14982), (120, 20665), (128, (-19149)), (130, (-9912)), (134, (-5342)), (136, 2576), (144, 41), (146, 13838), (152, 27054), (160, 4022), (168, (-3765)), (176, 10323), (184, 1206), (192, 4022), (200, (-3765)), (208, 10323), (216, 1206)]

private def a614 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1118 (by decide +kernel) [(544, 22407), (545, 5442), (548, 3239), (549, (-10150)), (552, (-16244)), (560, 8919), (561, 2019), (576, (-22407)), (577, (-5442)), (580, (-3239)), (581, 10150), (584, 16244), (592, (-8919)), (593, (-2019)), (1056, 22407), (1057, 5442), (1060, 3239), (1061, (-10150)), (1064, 8919), (1065, 2019), (1072, (-16244)), (1088, (-22407)), (1089, (-5442)), (1092, (-3239)), (1093, 10150), (1096, (-8919)), (1097, (-2019)), (1104, 16244), (1568, 2038), (1569, 18106), (1572, 18873), (1573, (-14696)), (1576, 4071), (1584, 4071), (1600, (-2038)), (1601, (-18106)), (1604, (-18873)), (1605, 14696), (1608, (-4071)), (1616, (-4071)), (2080, (-212)), (2084, 19185), (2088, 1368), (2096, 1368), (2116, (-15783)), (2117, (-20449)), (2120, 5080), (2121, (-111)), (2128, 5080), (2129, (-111)), (2148, (-3687)), (2340, 345), (2344, (-11489)), (2352, (-11489)), (2368, 15783), (2369, 20449), (2376, 5040), (2377, (-6645)), (2384, 5040), (2385, (-6645)), (2404, (-23116)), (2600, 3784), (2608, (-2378)), (2624, (-5080)), (2625, 111), (2628, (-5040)), (2629, 6645), (2660, (-743)), (3120, 3784), (3136, (-5080)), (3137, 111), (3140, (-5040)), (3141, 6645), (3172, (-743)), (4160, 212), (4164, (-19185)), (4168, (-1368)), (4176, (-1368)), (4196, 3687), (4420, (-345)), (4424, 11489), (4432, 11489), (4452, 23116), (4680, (-3784)), (4688, 2378), (4708, 743), (5200, (-3784)), (5220, 743)]

private def a615 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(260, (-2578)), (272, (-8897)), (273, 1460), (276, 19554), (280, 10315), (281, 6038), (288, (-8897)), (289, 1460), (292, 19554), (296, 10315), (297, 6038), (304, (-13017)), (305, (-14436)), (312, (-21769)), (313, (-6436)), (320, (-8897)), (321, 1460), (324, 19554), (328, 10315), (329, 6038), (336, (-13017)), (337, (-14436)), (344, (-21769)), (345, (-6436)), (352, (-13017)), (353, (-14436)), (360, (-21769)), (361, (-6436)), (1040, 13172), (1044, 8737), (1048, (-7010)), (1056, (-16316)), (1057, (-6449)), (1060, (-6751)), (1061, 3556), (1064, (-3327)), (1065, (-2893)), (1072, (-4391)), (1080, 11752), (1088, (-16316)), (1089, (-6449)), (1092, (-6751)), (1093, 3556), (1096, (-3327)), (1097, (-2893)), (1104, (-4391)), (1112, 11752), (1120, 7938), (1121, 558), (1128, (-9302)), (1129, 6029), (1300, 5156), (1304, (-5298)), (1312, (-6751)), (1313, 3556), (1316, (-2922)), (1320, 4096), (1321, (-4821)), (1328, 1870), (1336, (-3201)), (1344, (-6751)), (1345, 3556), (1348, (-2922)), (1352, 4096), (1353, (-4821)), (1360, 1870), (1368, (-3201)), (1377, 3590), (1385, (-102)), (1560, (-4776)), (1568, (-3327)), (1569, (-2893)), (1572, 4096), (1573, (-4821)), (1576, 12601), (1584, (-3865)), (1592, 2564), (1600, (-3327)), (1601, (-2893)), (1604, 4096), (1605, (-4821)), (1608, 12601), (1616, (-3865)), (1624, 2564), (1632, 2597), (1633, 7772), (1640, (-1064)), (2080, 13172), (2084, 8737), (2088, (-7010)), (2096, (-4391)), (2104, 11752), (2112, (-16316)), (2113, (-6449)), (2116, (-6751)), (2117, 3556), (2120, (-3327)), (2121, (-2893)), (2128, 7938), (2129, 558), (2136, (-9302)), (2137, 6029), (2144, (-4391)), (2152, 11752), (2340, 5156), (2344, (-5298)), (2352, 1870), (2360, (-3201)), (2368, (-6751)), (2369, 3556), (2372, (-2922)), (2376, 4096), (2377, (-4821)), (2385, 3590), (2393, (-102)), (2400, 1870), (2408, (-3201)), (2600, (-4776)), (2608, (-3865)), (2616, 2564), (2624, (-3327)), (2625, (-2893)), (2628, 4096), (2629, (-4821)), (2632, 12601), (2640, 2597), (2641, 7772), (2648, (-1064)), (2656, (-3865)), (2664, 2564), (3120, 2940), (3128, (-1154)), (3136, 7938), (3137, 558), (3141, 3590), (3144, 2597), (3145, 7772), (3152, 2873), (3160, (-5413)), (3168, 2873), (3176, (-5413)), (3640, 3771), (3648, (-9302)), (3649, 6029), (3653, (-102)), (3656, (-1064)), (3664, (-5413)), (3672, (-912)), (3680, (-5413)), (3688, (-912)), (4160, 13172), (4164, 8737), (4168, (-7010)), (4176, (-4391)), (4184, 11752), (4192, (-4391)), (4200, 11752), (4420, 5156), (4424, (-5298)), (4432, 1870), (4440, (-3201)), (4448, 1870), (4456, (-3201)), (4680, (-4776)), (4688, (-3865)), (4696, 2564), (4704, (-3865)), (4712, 2564), (5200, 2940), (5208, (-1154)), (5216, 2873), (5224, (-5413)), (5720, 3771), (5728, (-5413)), (5736, (-912)), (6240, 2940), (6248, (-1154)), (6760, 3771)]

private def a616 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(2, 10994), (6, 6555), (16, 21759), (18, 20889), (24, 36041), (48, (-20582)), (56, (-12582)), (64, 3077), (66, 20982), (68, (-3405)), (70, (-403)), (72, 7353), (80, (-6414)), (88, (-20073)), (96, 15115), (100, (-12412)), (104, (-10889)), (112, 15518), (120, (-2656)), (128, 3077), (130, 20982), (132, (-3405)), (134, (-403)), (136, 7353), (144, (-6414)), (152, (-20073)), (160, 15115), (164, (-12412)), (168, (-10889)), (176, 15518), (184, (-2656)), (192, (-1695)), (196, 28136), (200, (-23343)), (224, (-167)), (228, (-26451)), (232, (-39866))]

private def a617 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33965 (by decide +kernel) [(2, 4673), (8, (-22775)), (10, (-3663)), (24, (-9651)), (32, 3844), (34, 8152), (36, 25585), (40, 24180), (42, (-201)), (48, (-32425)), (52, 1559), (56, (-31094)), (64, 3844), (66, 8152), (68, 25585), (72, 24180), (74, (-201)), (80, (-32425)), (84, 1559), (88, (-31094)), (98, 12846), (100, (-37119)), (106, (-6514)), (116, 32909), (120, 1448)]

private def a618 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33877 (by decide +kernel) [(16, (-3901)), (18, (-9708)), (20, 25961), (24, 25961), (28, (-14133)), (32, 5085), (34, 12655), (36, (-33844)), (40, (-33844)), (44, 18424), (48, (-3125)), (50, 1760), (52, (-7544)), (56, (-7544)), (60, 7126), (64, (-1184)), (66, (-2948)), (68, 7883), (72, 7883), (76, (-4291)), (80, 13417), (82, (-7557)), (84, 32390), (88, 32390), (92, (-30594)), (96, (-10292)), (98, 5797), (100, (-24846)), (104, (-24846)), (108, 23468)]

private def a619 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33877 (by decide +kernel) [(16, 236), (18, 3144), (20, (-13226)), (24, (-13226)), (28, 4457), (32, (-666)), (34, (-8853)), (36, 37244), (40, 37244), (44, (-12549)), (48, 12054), (50, (-4082)), (52, 22036), (56, 22036), (60, (-17657)), (64, 429), (66, 5709), (68, (-24018)), (72, (-24018)), (76, 8092), (80, (-18692)), (82, 6330), (84, (-34172)), (88, (-34172)), (92, 27381), (96, 6638), (98, (-2248)), (100, 12135), (104, 12135), (108, (-9724))]

private def a620 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33877 (by decide +kernel) [(16, (-1009)), (18, 1363), (20, (-12679)), (24, (-12679)), (28, 6566), (32, (-2003)), (34, 2706), (36, (-25179)), (40, (-25179)), (44, 13040), (48, (-9887)), (50, (-1541)), (52, (-34289)), (56, (-34289)), (60, 26547), (64, 3012), (66, (-4069)), (68, 37858), (72, 37858), (76, (-19607)), (80, 6576), (82, 1025), (84, 22805), (88, 22805), (92, (-17657)), (96, 3311), (98, 516), (100, 11483), (104, 11483), (108, (-8891))]

private def a621 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 101740 (by decide +kernel) [(8, (-1551)), (10, (-42638)), (16, (-1551)), (18, (-42638)), (26, 36835), (32, 1551), (36, 42638), (56, (-1076)), (64, 1551), (68, 42638), (88, (-1076)), (100, (-36835)), (104, 1076), (112, 1076)]

private def a622 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 6) (by decide) 33955 (by decide +kernel) [(2, (-14621)), (4, 14621), (10, 33499), (20, (-33499)), (34, 17753), (36, (-17753)), (40, (-2127)), (42, 8815), (48, 2127), (52, (-8815)), (66, 17753), (68, (-17753)), (72, (-2127)), (74, 8815), (80, 2127), (84, (-8815)), (98, 1), (100, (-1)), (104, 53449), (106, 3520), (112, (-53449)), (116, (-3520))]

private def a623 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2168489 (by decide +kernel) (colorLabel 85 160 1773775771073455259156901291024709813907309233130987673735852831780373764 0) (by intro p; simp [colorLabel]) (by decide)

private def a624 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2201256 (by decide +kernel) (colorLabel 71 128 1773775771073448982152444915183113928695850564068020277380848198086557952 0) (by intro p; simp [colorLabel]) (by decide)

private def a625 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2201172 (by decide +kernel) (colorLabel 204 48 1773775778065242690110519182295829378800262447596435024889216021343567872 0) (by intro p; simp [colorLabel]) (by decide)

private def a626 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6395476 (by decide +kernel) (colorLabel 3 48 1773775778092654793006195769132791302682200431293556324036705369342345216 0) (by intro p; simp [colorLabel]) (by decide)

private def a627 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6394378 (by decide +kernel) (colorLabel 1 12 1773775778091054132159454598365976749329517873206552194234802405286871040 0) (by intro p; simp [colorLabel]) (by decide)

private def a628 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 6395488 (by decide +kernel) (colorLabel 15 192 1773775778065242689727763595759572473276157719840152098609171178615799808 0) (by intro p; simp [colorLabel]) (by decide)

private def a629 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2304779 (by decide +kernel) (colorLabel 113 128 1613215146019222603077617529414849353130491823150191832208724 0) (by intro p; simp [colorLabel]) (by decide)

private def a630 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2300427 (by decide +kernel) (colorLabel 105 128 468409567102413264988170697483750728814313556 0) (by intro p; simp [colorLabel]) (by decide)

private def a631 : PreparedRow 25 9 Facts :=
  packRootBias (k := 7) (by decide) 2133426 (by decide +kernel) (colorLabel 25 192 454087055713484936213176257219202129304231691770348554721426014410333225024 0) (by intro p; simp [colorLabel]) (by decide)

private def a632 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2168333 (by decide +kernel) (colorLabel 42 0 1766874031745870506703251986865514546636451126066858844161405710852423680 0)

private def a633 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2200150 (by decide +kernel) (colorLabel 84 0 6901746348497935938746241590959990057179208027289499809807352704536576 0)

private def a634 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2132337 (by decide +kernel) (colorLabel 19 0 1774207130220230127541329809220520222772519155543323710621395856134242304 0)

private def a635 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2201172 (by decide +kernel) (colorLabel 178 0 1766847065217178849389549004163699946693520240861167397535226305446936576 0)

private def a636 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2168333 (by decide +kernel) (colorLabel 2 33 1773775778091054132159454598455272627209809702724511037762201679623622656 0) 0 5 (by decide) (by decide) (by decide) (by decide)

private def a637 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2132131 (by decide +kernel) (colorLabel 249 0 431365735120391698598186346474694031548720374563390901102253494502484 0)

private def a638 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2201256 (by decide +kernel) (colorLabel 120 0 6928712875576377437104635235668748171395737113298846903465272668062720 0)

private def a639 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2201260 (by decide +kernel) (colorLabel 170 0 1773775778066849627772021124511263131275786830145257965966265587345654016 0)

private def a640 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2132275 (by decide +kernel) (colorLabel 218 0 26961592604828076922351393876046607743348366876931319556163141369936 0)

private def a641 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2202338 (by decide +kernel) (colorLabel 134 0 6928706706541225429930255003118943401650154723551909021340501522055168 0)

private def a642 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2201100 (by decide +kernel) (colorLabel 51 0 1773748818145993919469634527977081083758182458284525679296989404875198720 0)

private def a643 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 6463056 (by decide +kernel) (colorLabel 149 10 1773775771484831398486822811137718511921385681397366936440592470999302144 0) 1 3 (by decide) (by decide) (by decide) (by decide)

private def a644 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2132141 (by decide +kernel) (colorLabel 252 0 452319777289977750412886494733121575391071759456341552795541777966602126596 0)

private def a645 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 6463056 (by decide +kernel) (colorLabel 150 0 6928706295070929573599405754463885020080121883845125376418838491430912 0)

private def a646 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2200150 (by decide +kernel) (colorLabel 140 65 26966554503099841176417667698019713046535111818661563375929495191552 0) 0 6 (by decide) (by decide) (by decide) (by decide)

private def a647 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2132131 (by decide +kernel) (colorLabel 4 3 452320208754431920812103139995330149083702712575855197135890142548891534336 0) 0 1 (by decide) (by decide) (by decide) (by decide)

private def a648 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2133426 (by decide +kernel) (colorLabel 248 0 452312848583266488806951949761105581858114292073244551369427917392589094992 0)

private def a649 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 2167307 (by decide +kernel) (colorLabel 22 0 1773775771099266701494309361487484201233656273002629895330072313162896640 0)

private def a650 : PreparedRow 25 9 Facts :=
  packCut (k := 7) (by decide) 6395404 (by decide +kernel) (colorLabel 220 0 6901746372507849597689592872593749337630308103830815570413115806843136 0)

private def a651 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2202338 (by decide +kernel) (colorLabel 22 129 6928706295064652471864019074141395455361074565348931585139549648453632 0) 0 7 (by decide) (by decide) (by decide) (by decide)

private def a652 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2201260 (by decide +kernel) (colorLabel 50 129 6928712875582654441555165070666989680250911873977952354668953638798592 0) 0 7 (by decide) (by decide) (by decide) (by decide)

private def a653 : PreparedRow 25 9 Facts :=
  packMatching (k := 7) (by decide) 2201256 (by decide +kernel) (colorLabel 138 33 1773775778065343123451310753933610814078620484478240001400789255780827136 0) 0 5 (by decide) (by decide) (by decide) (by decide)

private def a654 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, (-128)), (8, 15007), (10, 14536), (12, 21973), (18, 4790), (32, (-58987)), (34, 13356), (40, 18087), (48, 2667), (50, (-8080)), (72, 3065), (76, 17940), (96, 21779), (104, (-9123)), (112, 9909), (128, (-23721)), (130, 3110), (132, 24131), (140, (-7892)), (144, (-14355)), (146, 18488), (148, (-13561)), (160, 10178), (176, 12311), (192, (-6054)), (196, 13690), (204, 31472), (208, (-10799)), (212, (-16632)), (224, (-2377)), (240, 14002)]

private def a655 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, 32541), (12, 36242), (16, 23295), (18, (-34017)), (20, 22764), (48, (-19276)), (50, 7089), (64, (-30193)), (68, (-9575)), (72, 467), (76, (-29227)), (80, 20777), (96, 15470), (104, 6678), (112, 13945), (128, 8784), (130, (-32966)), (132, 5677), (136, 1466), (140, (-248)), (146, 11175), (160, (-191)), (162, (-18486)), (168, (-2405)), (178, 9530), (192, 9559), (200, 1986), (224, (-6614)), (232, (-17871))]

private def a656 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201260 (by decide +kernel) [(8, (-19027)), (10, (-3415)), (32, 26323), (34, 24932), (40, (-6696)), (42, (-13813)), (48, 26448), (64, (-2423)), (68, (-24984)), (72, (-4632)), (80, (-19679)), (84, 51619), (96, 3999), (112, 450), (128, (-18806)), (130, (-23101)), (132, 2987), (136, (-990)), (138, 10936), (144, (-463)), (148, (-35161)), (160, (-12549)), (162, 10745), (176, 27446), (196, (-10014)), (212, (-16653))]

private def a657 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, 44172), (8, 945), (10, (-15063)), (12, (-1044)), (18, (-35156)), (32, 7004), (34, 13089), (40, 8111), (48, 6310), (50, (-22726)), (72, 17368), (76, 21674), (96, (-15274)), (104, (-27861)), (112, 21218), (128, 31919), (130, (-15133)), (132, (-5676)), (140, 7206), (144, 11248), (146, (-15890)), (148, (-10059)), (160, (-12552)), (176, 8010), (192, (-10943)), (196, 8677), (204, 16045), (208, (-5034)), (212, (-29132)), (224, 6019), (240, (-10674))]

private def a658 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168489 (by decide +kernel) [(2, 2429), (6, 4680), (8, (-53100)), (10, 3334), (32, (-22401)), (34, 47261), (40, 490), (48, (-4368)), (72, 21156), (96, 12761), (104, 22758), (112, (-11007)), (128, 7331), (132, 11643), (134, 13505), (136, (-9391)), (144, 3928), (148, (-29983)), (176, (-32)), (192, (-112)), (196, (-11355)), (200, 12055), (208, 22945), (212, 30248), (240, (-6873))]

private def a659 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201256 (by decide +kernel) [(8, (-19395)), (10, (-19413)), (32, 15685), (34, (-48747)), (40, 856), (42, (-17748)), (48, 7733), (64, (-14762)), (68, 56576), (72, (-4954)), (80, 1008), (84, 27947), (96, 3881), (112, (-6751)), (128, 9219), (130, (-10442)), (132, 149), (134, 16171), (136, (-9015)), (138, 1776), (144, (-21790)), (148, (-12352)), (160, 41), (162, (-6526)), (176, 27090), (196, 2527), (212, (-3596))]

private def a660 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2168333 (by decide +kernel) [(2, (-50053)), (8, (-1661)), (10, (-14069)), (12, 16351), (18, (-18653)), (32, 5415), (34, (-4649)), (40, 14297), (48, 5426), (50, 6322), (72, (-17154)), (76, 35536), (96, 7982), (104, 34484), (112, 24725), (128, 6183), (130, (-13603)), (132, (-25549)), (140, 1775), (144, (-877)), (146, (-7162)), (148, 24690), (160, 2867), (176, 3425), (192, 10749), (196, 8041), (204, 8732), (208, (-5246)), (212, (-24981)), (224, 19805), (240, (-8471))]

private def a661 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, (-14860)), (12, 15064), (16, 16517), (18, (-27730)), (20, (-14800)), (48, (-38847)), (50, 15029), (64, 9715), (68, (-7414)), (72, 10310), (76, 15828), (80, 2241), (96, (-20340)), (104, (-32425)), (112, 10494), (128, 1868), (130, 31902), (132, (-8472)), (136, 16761), (140, 12045), (146, (-14352)), (160, 119), (162, (-8372)), (168, 32323), (178, 22792), (192, (-26362)), (200, 15183), (224, (-5003)), (232, (-12660))]

private def a662 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201260 (by decide +kernel) [(8, 16401), (10, (-25517)), (32, 46176), (34, 14064), (40, 7404), (42, 30834), (48, (-35138)), (64, 10894), (68, (-2056)), (72, 26700), (80, (-4464)), (84, (-13660)), (96, (-21649)), (112, 13594), (128, (-8934)), (130, 17790), (132, (-11487)), (136, (-14689)), (138, 10133), (144, 21112), (148, (-8078)), (160, (-22800)), (162, (-10740)), (176, 10696), (196, 12075), (212, (-23681))]

private def a663 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6395404 (by decide +kernel) [(8, 49339), (10, (-419)), (12, (-27837)), (32, (-14550)), (34, (-49434)), (42, 5537), (48, (-8)), (50, 50356), (64, 321), (68, (-8294)), (72, 2177), (76, (-10598)), (80, (-1)), (84, (-18770)), (96, (-2228)), (112, (-6364)), (128, 321), (132, (-8294)), (136, 2177), (140, (-10598)), (144, (-1)), (148, (-18770)), (160, (-2228)), (176, (-6364)), (192, 3116), (196, (-6)), (208, (-62)), (212, (-19790))]

private def a664 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132131 (by decide +kernel) [(2, (-35586)), (4, 26106), (6, (-34838)), (10, 19302), (20, 10212), (36, 10212), (52, (-12112)), (64, (-21983)), (66, (-17764)), (68, (-6154)), (72, 5638), (74, 285), (80, (-3352)), (84, 3774), (88, (-8947)), (96, (-3352)), (100, 3774), (104, (-8947)), (112, 28453), (116, (-7639)), (120, 26871), (128, (-21983)), (130, (-17764)), (132, (-6154)), (136, 5638), (138, 285), (144, (-3352)), (148, 3774), (152, (-8947)), (160, (-3352)), (164, 3774), (168, (-8947)), (176, 28453), (180, (-7639)), (184, 26871), (192, 1068), (200, (-15913)), (208, 1760), (216, 6803), (224, 1760), (232, 6803), (240, (-19585)), (248, (-5897))]

private def a665 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2200150 (by decide +kernel) [(4, 28169), (12, (-19321)), (16, (-23877)), (18, (-15050)), (20, (-12831)), (48, 19177), (50, 20652), (64, (-7462)), (68, (-11300)), (72, (-33707)), (76, (-40262)), (80, 2973), (96, (-17197)), (104, (-19734)), (112, 12167), (128, 33726), (130, 29014), (132, 1601), (136, (-16940)), (140, (-459)), (146, (-11168)), (160, (-277)), (162, 16370), (168, 985), (178, 5360), (192, (-4648)), (200, (-20556)), (224, 6246), (232, (-10974))]

private def a666 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2202338 (by decide +kernel) [(4, (-12042)), (6, (-28180)), (16, 5132), (20, 11096), (48, 6445), (64, 46402), (68, 18544), (72, 10406), (80, (-12181)), (96, (-11758)), (104, (-2599)), (112, (-4604)), (128, 12952), (130, 34282), (134, 4247), (136, 10379), (138, 15603), (144, 16137), (160, (-5959)), (168, (-37493)), (176, (-50342)), (200, (-697)), (232, (-1176))]

private def a667 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(2, 32751), (6, (-14443)), (16, 5132), (18, 6346), (24, (-18968)), (48, 30341), (56, (-28644)), (64, (-7102)), (66, (-7850)), (68, 24648), (70, 33448), (72, (-25218)), (80, (-6640)), (88, 12400), (96, (-6268)), (100, (-1157)), (104, (-1558)), (112, (-15562)), (120, (-2120)), (128, (-7102)), (130, (-7850)), (132, 24648), (134, 33448), (136, (-25218)), (144, (-6640)), (152, 12400), (160, (-6268)), (164, (-1157)), (168, (-1558)), (176, (-15562)), (184, (-2120)), (192, 1485), (196, (-9287)), (200, 1231), (224, (-11)), (228, (-23155)), (232, 1186)]

private def a668 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201172 (by decide +kernel) [(16, (-56497)), (18, 11398), (20, 4424), (32, 56497), (34, (-11398)), (40, (-4424)), (68, 8719), (72, (-8719)), (80, (-7611)), (84, (-2618)), (96, 7611), (104, 2618), (132, (-5110)), (136, 5110), (144, 4094), (146, (-29534)), (148, 16686), (160, (-4094)), (162, 29534), (168, (-16686)), (196, 18006), (200, (-18006))]

private def a669 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201100 (by decide +kernel) [(8, 17647), (10, (-14519)), (12, (-14519)), (32, 41027), (34, 3332), (40, (-2834)), (42, 3855), (48, 9298), (50, (-17814)), (64, 41027), (68, 3332), (72, (-2834)), (76, 3855), (80, 9298), (84, (-17814)), (96, (-18970)), (112, (-26332)), (128, (-1842)), (130, 33867), (132, 33867), (136, 12921), (138, (-17127)), (140, (-17127)), (146, (-2152)), (148, (-2152)), (160, (-11960)), (162, 4458), (176, (-225)), (178, (-17110)), (192, (-11960)), (196, 4458), (208, (-225)), (212, (-17110))]

private def a670 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1118 (by decide +kernel) [(520, 5953), (528, 25160), (529, (-23384)), (536, 3348), (544, 26350), (545, (-193)), (548, (-19093)), (549, 6092), (552, 7861), (560, (-3337)), (561, 1717), (576, 26350), (577, (-193)), (580, (-19093)), (581, 6092), (584, 7861), (592, (-3337)), (593, 1717), (612, 5761), (613, (-5244)), (1040, 5953), (1048, 3348), (1056, 26350), (1057, (-193)), (1060, (-19093)), (1061, 6092), (1064, (-3337)), (1065, 1717), (1072, 7861), (1088, 26350), (1089, (-193)), (1092, (-19093)), (1093, 6092), (1096, (-3337)), (1097, 1717), (1104, 7861), (1124, 5761), (1125, (-5244)), (1560, 76), (1568, 3506), (1569, 996), (1572, (-2692)), (1573, 1025), (1576, 5437), (1584, 5437), (1600, 3506), (1601, 996), (1604, (-2692)), (1605, 1025), (1608, 5437), (1616, 5437), (1637, (-11963)), (2080, (-1438)), (2084, (-18841)), (2088, (-4927)), (2096, (-4927)), (2112, 54), (2113, 6119), (2116, 3321), (2117, 11964), (2120, (-10085)), (2121, (-5830)), (2128, (-10085)), (2129, (-5830)), (2148, (-6528)), (2340, (-1516)), (2344, 9056), (2352, 9056), (2368, 3321), (2369, 11964), (2372, (-25958)), (2376, (-7098)), (2377, 6201), (2384, (-7098)), (2385, 6201), (2404, 7385), (2600, 2350), (2608, (-8122)), (2624, (-10085)), (2625, (-5830)), (2628, (-7098)), (2629, 6201), (2632, 9613), (2641, (-720)), (2660, (-2099)), (3120, 2350), (3136, (-10085)), (3137, (-5830)), (3140, (-7098)), (3141, 6201), (3145, (-720)), (3152, 9613), (3172, (-2099)), (4160, (-1438)), (4164, (-18841)), (4168, (-4927)), (4176, (-4927)), (4196, (-6528)), (4420, (-1516)), (4424, 9056), (4432, 9056), (4452, 7385), (4680, 2350), (4688, (-8122)), (4708, (-2099)), (5200, 2350), (5220, (-2099)), (6500, 434)]

private def a671 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 6395564 (by decide +kernel) [(8, (-14371)), (10, 14293), (32, 15535), (34, 66385), (42, (-25096)), (48, (-13091)), (64, (-37379)), (68, (-14710)), (72, 3079), (80, 18375), (84, (-7128)), (96, (-6786)), (112, 2651), (128, (-37379)), (132, (-14710)), (136, 3079), (144, 18375), (148, (-7128)), (160, (-6786)), (176, 2651), (196, 3237)]

private def a672 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2198834 (by decide +kernel) [(4, 15822), (6, 26002), (32, (-8465)), (36, (-26133)), (40, (-29182)), (48, 31242), (56, (-22979)), (64, (-8465)), (68, (-26133)), (72, (-29182)), (80, 31242), (88, (-22979)), (96, 1493), (104, (-538)), (112, (-3322)), (120, 13707), (128, 5216), (130, (-16695)), (134, 2664), (136, (-16615)), (144, (-6)), (146, 25876), (152, (-9683)), (160, (-1264)), (168, 24174), (176, (-613)), (184, 7952), (192, (-1264)), (200, 24174), (208, (-613)), (216, 7952)]

private def a673 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132141 (by decide +kernel) [(2, (-3343)), (8, 39973), (10, 20074), (24, (-4287)), (40, (-4287)), (56, (-1495)), (64, 26461), (66, 13160), (68, (-11450)), (72, 5495), (80, (-9745)), (84, 16009), (88, (-14708)), (96, (-9745)), (100, 16009), (104, (-14708)), (112, (-9178)), (116, (-35585)), (120, 9690), (128, 26461), (130, 13160), (132, (-11450)), (136, 5495), (144, (-9745)), (148, 16009), (152, (-14708)), (160, (-9745)), (164, 16009), (168, (-14708)), (176, (-9178)), (180, (-35585)), (184, 9690), (196, (-2582)), (212, (-7131)), (228, (-7131)), (244, 24740)]

private def a674 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2133426 (by decide +kernel) [(4, 3960), (6, 56341), (32, (-16455)), (36, 4814), (40, (-13556)), (48, (-13556)), (56, (-34323)), (64, 11766), (66, 2994), (68, (-35504)), (70, (-4651)), (72, (-3340)), (80, (-3340)), (88, 9492), (96, (-4661)), (104, (-3419)), (112, (-3419)), (120, 7148), (128, 11766), (130, 2994), (132, (-35504)), (134, (-4651)), (136, (-3340)), (144, (-3340)), (152, 9492), (160, (-4661)), (168, (-3419)), (176, (-3419)), (184, 7148), (192, 415), (194, 33484), (200, (-5061)), (208, (-5061)), (216, (-22837))]

private def a675 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201100 (by decide +kernel) [(8, (-30602)), (10, (-23186)), (12, (-23186)), (32, 13268), (34, 11808), (40, (-22567)), (42, (-241)), (48, (-6765)), (50, 24314), (64, 13268), (68, 11808), (72, (-22567)), (76, (-241)), (80, (-6765)), (84, 24314), (96, (-31996)), (112, (-1399)), (128, (-44675)), (130, (-18183)), (132, (-18183)), (136, (-15359)), (138, (-2902)), (140, (-2902)), (146, 22276), (148, 22276), (160, (-7887)), (162, 1742), (176, (-88)), (178, (-1798)), (192, (-7887)), (196, 1742), (208, (-88)), (212, (-1798))]

private def a676 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132337 (by decide +kernel) [(2, (-19492)), (6, 22241), (16, (-16484)), (18, 9135), (24, (-3283)), (48, (-50842)), (56, 4281), (64, (-19272)), (66, 15767), (68, 33225), (70, 16386), (72, 3552), (80, 9016), (88, (-4048)), (96, (-7235)), (100, 13620), (104, (-13365)), (112, (-3304)), (120, (-19358)), (128, (-19272)), (130, 15767), (132, 33225), (134, 16386), (136, 3552), (144, 9016), (152, (-4048)), (160, (-7235)), (164, 13620), (168, (-13365)), (176, (-3304)), (184, (-19358)), (192, (-2190)), (196, 5734), (200, 7832), (224, (-21)), (228, 1262), (232, 15679)]

private def a677 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2201256 (by decide +kernel) [(8, 37438), (10, (-1892)), (32, (-6537)), (34, (-27467)), (40, (-6727)), (42, 9519), (48, (-27329)), (64, 163), (68, 6472), (72, (-3971)), (80, (-4518)), (84, (-6099)), (96, 10436), (112, 19568), (128, 1880), (130, 26382), (132, (-534)), (134, 9221), (136, 13560), (138, 17713), (144, (-26066)), (148, 20421), (160, 62), (162, (-10763)), (176, (-25457)), (196, 10759), (212, (-55220))]

private def a678 : PreparedRow 25 9 Facts :=
  prepareGramTwo (k := 5) (by decide) 1101 (by decide +kernel) [(272, 2920), (273, (-8426)), (276, (-2867)), (280, (-804)), (281, 12372), (288, 2392), (289, (-6902)), (292, (-2348)), (296, (-659)), (297, 10135), (304, 74), (305, (-14248)), (312, (-4515)), (313, (-1801)), (320, (-5311)), (321, 15328), (324, 5215), (328, 1463), (329, (-22507)), (336, (-33)), (337, 6416), (344, 2033), (345, 811), (352, (-40)), (353, 7832), (360, 2482), (361, 990), (1040, (-3749)), (1044, 19322), (1048, 5922), (1056, (-8255)), (1057, (-16998)), (1060, 7809), (1061, 5769), (1064, 4443), (1065, (-10160)), (1072, (-365)), (1080, 9988), (1088, 3717), (1089, 7654), (1092, 8312), (1093, (-7653)), (1096, 3624), (1097, 8049), (1104, 2751), (1112, (-2379)), (1120, 1347), (1121, (-3827)), (1128, (-3636)), (1129, 7322), (1300, (-2180)), (1304, (-14920)), (1312, 6334), (1313, 6399), (1316, (-387)), (1320, 5425), (1321, 3356), (1328, (-1468)), (1336, 1264), (1344, (-14680)), (1345, 2174), (1348, 174), (1352, 2940), (1353, 11041), (1360, (-138)), (1368, 5875), (1377, (-1509)), (1385, (-5181)), (1560, (-2583)), (1568, 3742), (1569, (-10593)), (1572, 4754), (1573, 1791), (1576, 22555), (1584, (-2469)), (1592, (-2173)), (1600, (-7310)), (1601, 1296), (1604, (-7524)), (1605, (-13359)), (1608, (-10157)), (1616, 3559), (1624, (-4073)), (1632, 490), (1633, (-3290)), (1640, (-9517)), (2080, (-3071)), (2084, 15828), (2088, 4852), (2096, (-687)), (2104, 9724), (2112, 4537), (2113, 9344), (2116, 6871), (2117, (-7943)), (2120, 2867), (2121, 8864), (2128, 1103), (2129, (-3135)), (2136, (-2978)), (2137, 5998), (2144, 2642), (2152, (-3490)), (2340, (-1786)), (2344, (-12222)), (2352, (-1368)), (2360, 461), (2368, (-14646)), (2369, 1254), (2372, 213), (2376, 2098), (2377, 10003), (2385, (-1236)), (2393, (-4244)), (2400, 52), (2408, 5388), (2600, (-2116)), (2608, (-2774)), (2616, (-1543)), (2624, (-7366)), (2625, 2544), (2628, (-7694)), (2629, (-12833)), (2632, (-12399)), (2640, 401), (2641, (-2696)), (2648, (-7796)), (2656, 3667), (2664, (-3573)), (3120, 509), (3128, 3177), (3136, (-2450)), (3137, 6961), (3141, 2746), (3144, (-891)), (3145, 5986), (3152, (-1308)), (3160, 430), (3168, (-1071)), (3176, 618), (3640, 1286), (3648, 6614), (3649, (-13320)), (3653, 9425), (3656, 17314), (3664, (-1707)), (3672, 1270), (3680, (-1664)), (3688, 1041), (4160, 6819), (4164, (-35150)), (4168, (-10774)), (4176, (-2277)), (4184, (-6497)), (4192, (-2064)), (4200, (-7345)), (4420, 3966), (4424, 27143), (4432, 1415), (4440, (-6652)), (4448, 1506), (4456, (-6336)), (4680, 4700), (4688, (-1199)), (4696, 5747), (4704, (-785)), (4712, 5616), (5200, (-229)), (5208, (-1431)), (5216, 2379), (5224, 1234), (5720, (-579)), (5728, 1088), (5736, (-2311)), (6240, (-280)), (6248, (-1746)), (6760, (-707))]

private def a679 : PreparedRow 25 9 Facts :=
  prepareGramOne (k := 7) (by decide) 2132131 (by decide +kernel) [(2, 18749), (4, (-23925)), (6, (-3659)), (10, (-1882)), (20, (-11454)), (36, (-11454)), (52, 43454), (64, (-21099)), (66, (-29480)), (68, 1542), (72, 6452), (74, (-6430)), (80, 20999), (84, 7085), (88, (-3954)), (96, 20999), (100, 7085), (104, (-3954)), (112, (-4596)), (116, 8289), (120, 11806), (128, (-21099)), (130, (-29480)), (132, 1542), (136, 6452), (138, (-6430)), (144, 20999), (148, 7085), (152, (-3954)), (160, 20999), (164, 7085), (168, (-3954)), (176, (-4596)), (180, 8289), (184, 11806), (192, (-21366)), (200, 12123), (208, 19411), (216, (-1776)), (224, 19411), (232, (-1776)), (240, 9359), (248, (-13145))]

private def group0 : PreparedGroup 25 9 Facts := ⟨4, 75, [(162249858000108000000000000, a0), (1294747927515, a132), (55770826499334, a155), (128489813686449, a242), (135294699706650, a500), (259231697661960, a562), (202066270670844, a565)], by decide +kernel⟩

private def group1 : PreparedGroup 25 9 Facts := ⟨5, 1118, [(469887284196108000000000000, a1), (5073322113228960000000000000, a2), (186417928357200, a110), (764503076022600, a113), (334456284135600, a136), (76640738100600, a174), (468278427562200, a268), (314770066824600, a310), (139372362705600, a377), (232230979987200, a430), (157144365905702400, a443), (809723899876953600, a450), (1126638515147400, a488), (80406534740400, a550), (69858034971600, a554), (14265446854200, a555), (558580981974000, a610), (150354527204400, a614), (101014962438000, a670)], by decide +kernel⟩

private def group2 : PreparedGroup 25 9 Facts := ⟨6, 33955, [(916908126276096000000000000, a3), (23099038725668688000000000000, a4), (2689299146441988000000000000, a114), (1055625056374752000000000000, a115), (10623396513678264000000000000, a137), (1105188416983116000000000000, a185), (1836630417322694400, a204), (63998289624469200, a205), (3072694693142289600, a206), (145280999001872400, a207), (1942715853376912800, a208), (329848073035954800, a211), (4716822905313926400, a277), (756263059916931600, a394), (6547007706918619200, a400), (360065684388865200, a445), (222436767086102400, a448), (736075414692255600, a622)], by decide +kernel⟩

private def group3 : PreparedGroup 25 9 Facts := ⟨6, 33965, [(11083270488663888000000000000, a5), (22490126738737344000000000000, a6), (6256544532932592000000000000, a100), (5493046919605200000000000000, a117), (128622798881136000000000000, a158), (1979635175675640000000000000, a180), (1594717172821368000000000000, a184), (257388885714768000, a209), (170285736377318400, a210), (706505498511950400, a247), (13886600643523389600, a249), (2229466545833868000, a319), (2969406671295112800, a320), (5766388524855432000, a322), (1503272448350820000, a354), (2432337251614437600, a355), (5219518441084800, a444), (1043890998972811200, a446), (782986281711460800, a449), (1240029966836342400, a452), (63012367929794400, a469), (833667747814209600, a558), (1500110993205117600, a617)], by decide +kernel⟩

private def group4 : PreparedGroup 25 9 Facts := ⟨6, 36066, [(1209919845234816000000000000, a7), (32049471411673632000000000000, a8), (5663696350882752000000000000, a138), (6140298757392432000000000000, a139), (2376842788357632000000000000, a140), (891065365582176000000000000, a141), (3543047764341408000000000000, a142), (3388451185904256000000000000, a144), (2973095432666208000000000000, a181), (2412190095389640000000000000, a182), (2423241110494728000000000000, a183), (1108962510629112000000000000, a203), (106481074407672000, a245), (1990722707099212800, a246), (4425237011653965600, a248), (798033286978012800, a271), (3107236435736035200, a272), (2396913637099881600, a273), (3932834911964030400, a274), (569771818801651200, a275), (788165121607740000, a278), (1705842025833235200, a279), (728325296075136000, a396), (2952665405551329600, a397), (1117758969951386400, a398), (1137082967361508800, a399), (393255812028304800, a402), (1335458858822611200, a451), (1435504511874456000000000000, a490), (696610899010826400, a559), (1013867175649262400, a560), (3352494284358321600, a563)], by decide +kernel⟩

private def group5 : PreparedGroup 25 9 Facts := ⟨6, 34227, [(923340016637784000000000000, a9), (12687229764468000000000000000, a10), (2575889898843870000000000000, a243), (78915134990448000000000000, a317), (3639244206116088000000000000, a318), (1192809057899612400, a356)], by decide +kernel⟩

private def group6 : PreparedGroup 25 9 Facts := ⟨6, 34028, [(5216967867455568000000000000, a11), (10278452446775712000000000000, a12), (5155330388568984000000000000, a97), (4800630309178258800, a352), (356204445522069600, a401), (945289973851153200, a561), (1279216498481514000, a564)], by decide +kernel⟩

private def group7 : PreparedGroup 25 9 Facts := ⟨6, 36076, [(93686832665223552000000000000, a13), (3713704496979696000000000000, a99), (3708226853903088000000000000, a101), (1862928603146808000000000000, a116), (2527276499726997600, a276), (738111586800494400, a280), (3666590336015160000, a321), (1693721813834330400, a342), (3730355078120488800, a353), (541886915083896000000000000, a442), (963713561871624000, a447), (1375324479738825600, a497), (2484956373912110400, a498), (1181776364177140800, a499)], by decide +kernel⟩

private def group8 : PreparedGroup 25 9 Facts := ⟨6, 101736, [(3584771593082856000000000000, a14), (48482913764904912000000000000, a15)], by decide +kernel⟩

private def group9 : PreparedGroup 25 9 Facts := ⟨6, 36216, [(5593489711094592000000000000, a16), (9548251877822544000000000000, a143), (1067832525894192000000000000, a145), (5401060117925976000000000000, a159), (1419214161994560000000000000, a160), (7546995953298576000000000000, a161), (1587112399983672000000000000, a244), (5892458934782736000000000000, a316), (2440023470430052800, a491), (1608511278357050400, a492), (954596047245268800, a493), (1631117996098492800, a494), (1820024703243936000, a495), (133201362512452800, a496)], by decide +kernel⟩

private def group10 : PreparedGroup 25 9 Facts := ⟨6, 101740, [(8618018261164308000000000000, a17), (1428349736096010000000000000, a313), (1053927033668586000000000000, a314), (2957342037023772000000000000, a315), (4254353222972112000000000000, a393), (1050046373770648200, a621)], by decide +kernel⟩

private def group11 : PreparedGroup 25 9 Facts := ⟨7, 2131093, [(7541816989960224000000000000, a18), (98973663062040000000000000, a361)], by decide +kernel⟩

private def group12 : PreparedGroup 25 9 Facts := ⟨7, 2132131, [(5142322203155496000000000000, a19), (8044349638282272000000000000, a20), (122260659182100000000000000, a151), (125256668766264000000000000, a166), (907373961565358400, a178), (149694323149656000000000000, a218), (499124974816692000000000000, a221), (399886287120792000, a233), (847820927059668000000000000, a288), (1271772985713163200, a301), (281655878008068000000000000, a333), (1945552710649291200, a338), (2298521294558136000000000000, a369), (45185687808192000000000000, a403), (108195876199620000000000000, a416), (110344607503833600, a486), (2518071690772836000000000000, a516), (356983985351635200, a545), (1074615471911908800, a588), (904561322455944000000000000, a637), (363186719517024000000000000, a647), (711615223842595200, a664), (346430916030902400, a679)], by decide +kernel⟩

private def group13 : PreparedGroup 25 9 Facts := ⟨7, 2132141, [(1119639939443208000000000000, a21), (199851324948972000000000000, a220), (787295688791868000000000000, a293), (680966029027468800, a312), (35111026885968000000000000, a325), (332113480702732800, a440), (374078828618316000000000000, a519), (648335983045003200, a552), (268266596162112000000000000, a644), (796340494677096000, a673)], by decide +kernel⟩

private def group14 : PreparedGroup 25 9 Facts := ⟨7, 2132275, [(22253171216829264000000000000, a22), (43245351192600000000000000, a283), (1627944263927899200, a308), (898420353002179200, a489), (185839709473224000000000000, a503), (581435952403896000000000000, a523), (825105289552848000, a605), (1779668347256136000000000000, a640)], by decide +kernel⟩

private def group15 : PreparedGroup 25 9 Facts := ⟨7, 6394378, [(930363114403512000000000000, a23), (4466117022185232000000000000, a24), (578518512661555200, a379), (56820406141008000000000000, a407), (49123555031808000000000000, a627)], by decide +kernel⟩

private def group16 : PreparedGroup 25 9 Facts := ⟨7, 2300427, [(3096025806775752000000000000, a25), (60272741393934192000000000000, a26), (319871396950704000000000000, a188), (184504777351992000000000000, a256), (46655695103040000000000000, a630)], by decide +kernel⟩

private def group17 : PreparedGroup 25 9 Facts := ⟨7, 2136499, [(407675634413868000000000000, a27), (9519673540639536000000000000, a28), (3004634167404300000000000000, a86), (190212311883996000000000000, a578)], by decide +kernel⟩

private def group18 : PreparedGroup 25 9 Facts := ⟨7, 6395488, [(2932572677765832000000000000, a29), (343369904074280352000000000000, a30), (124947577828440000000000000, a186), (87089413965552000000000000, a187), (433699002378216000000000000, a224), (320908190175216000000000000, a363), (149395575806208000000000000, a628)], by decide +kernel⟩

private def group19 : PreparedGroup 25 9 Facts := ⟨7, 2165097, [(1710767231330688000000000000, a31), (86482636815373632000000000000, a32), (23854153971240000000000000, a120), (57303512843040000000000000, a213), (200325000726720000000000000, a359), (687583743230592000000000000, a374), (12283602977750400, a436), (91672843167576000000000000, a570)], by decide +kernel⟩

private def group20 : PreparedGroup 25 9 Facts := ⟨7, 2334320, [(879529824066024000000000000, a33), (76237059556574064000000000000, a34), (26275771948680000000000000, a284), (26118792692856000000000000, a567), (58104837183816000000000000, a568), (164615288366764800, a599)], by decide +kernel⟩

private def group21 : PreparedGroup 25 9 Facts := ⟨7, 6395560, [(916040886873120000000000000, a35), (401851605860058816000000000000, a36), (117279643758434928000000000000, a87), (69345696997556496000000000000, a88), (19722195892072368000000000000, a89)], by decide +kernel⟩

private def group22 : PreparedGroup 25 9 Facts := ⟨7, 2132403, [(2280624442500744000000000000, a37), (196137081267134400, a240), (96152884848936000, a261)], by decide +kernel⟩

private def group23 : PreparedGroup 25 9 Facts := ⟨7, 2132337, [(2308613600435472000000000000, a38), (83282353053308352000000000000, a39), (2035523238613776000000000000, a121), (1789077316508409600, a129), (96985442086632000000000000, a149), (1717677535564800, a194), (510267187945612800, a231), (398585020841251200, a263), (1266863360430456000000000000, a285), (572061056168390400, a295), (516801253145212800, a298), (352218250351368000000000000, a330), (67240092148992000000000000, a331), (21692350325923200, a339), (2761744620704976000, a346), (400522549759416000000000000, a410), (376786260972403200, a417), (1837215947451859200, a422), (598157462653430400, a472), (606539668157049600, a480), (2488231943799177600, a533), (1067570521574918400, a535), (1484372055962707200, a548), (14896493868672000000000000, a576), (239669385200208000000000000, a577), (587215964310105600, a587), (240816886254288000, a595), (155357809717651200, a603), (2855198386603267200, a616), (2923964373458088000000000000, a634), (31727981390630400, a667), (257963283064857600, a676)], by decide +kernel⟩

private def group24 : PreparedGroup 25 9 Facts := ⟨7, 2201100, [(1807529731377984000000000000, a40), (51606000645539616000000000000, a41), (4609881423523800000000000000, a167), (78010018620710400, a197), (477123303437971200, a201), (2381130239455872000, a232), (200101092330816000000000000, a281), (485070650170272000, a350), (98167623762067200, a351), (4800021634470528000000000000, a373), (1284754596671923200, a389), (279880228973577600, a428), (3889879077338524800, a433), (227323213687440000000000000, a461), (2503676254468953600, a468), (521185993962940800, a474), (612193393892102400, a481), (1723801280291712000, a485), (204960147900624000000000000, a501), (462895927068024000000000000, a511), (3397900049752291200, a539), (1103829520271673600, a549), (48923478378403200, a593), (753019163015097600, a609), (3151796642310960000000000000, a642), (192604174711084800, a669), (2155870725484464000, a675)], by decide +kernel⟩

private def group25 : PreparedGroup 25 9 Facts := ⟨7, 2168333, [(3682241716674816000000000000, a42), (2236453614780998400, a107), (1949394353601888000, a131), (1646269937870284800, a173), (172158784794144000000000000, a217), (2530278508826188800, a230), (21387689890848000000000000, a257), (2716720572559795200, a258), (325711603818086400, a259), (331940031699283200, a264), (56955481314624000000000000, a282), (992086992725472000000000000, a287), (2121356739371500800, a297), (1910765275944652800, a304), (74871883670688000, a306), (36333360571536000000000000, a334), (2848647795232608000000000000, a364), (27136724068800000000000000, a365), (531142354314144000000000000, a366), (861889533992985600, a386), (12800072771856000000000000, a413), (814254693571756800, a419), (1184750782583788800, a434), (523024052999443200, a463), (1195654932824774400, a467), (1998618510773664000000000000, a505), (1402629950591424000, a537), (100339236242352000000000000, a572), (1022832335597875200, a582), (2771782944935961600, a583), (436608928540339200, a591), (422881428001104000000000000, a632), (671311443936960000000000000, a636), (893866403359929600, a654), (953165202084691200, a657), (41141466622944000, a660)], by decide +kernel⟩

private def group26 : PreparedGroup 25 9 Facts := ⟨7, 2201172, [(144054525774986784000000000000, a43), (670803390919080000000000000, a122), (7465490457771456000000000000, a150), (2412581146417612800, a193), (981862025671123200, a198), (135644071306680000000000000, a216), (665396083582444800, a229), (1364250850640697600, a265), (2193800887753977600, a307), (170091282812400000000000000, a328), (1427027404541587200, a335), (63808786932969600, a345), (263974612942800000000000000, a358), (3540050436456000000000000, a412), (156177469568995200, a471), (5806076738730696000000000000, a509), (661398576789513600, a547), (136149225254856000000000000, a574), (291828474641952000, a597), (75244173064848000000000000, a625), (1714487883072408000000000000, a635), (299659488886281600, a668)], by decide +kernel⟩

private def group27 : PreparedGroup 25 9 Facts := ⟨7, 2201256, [(6120319395000672000000000000, a44), (288885234871948608000000000000, a45), (4426526610487728000000000000, a125), (6347387848464000000000000, a152), (2201104360579104000, a153), (5338689257916576000000000000, a165), (265401469785196800, a172), (410860962022003200, a192), (81150973900272000000000000, a219), (148477130312601600, a236), (89884618233984000000000000, a251), (789826481271014400, a296), (7697582462167056000000000000, a372), (389339132575968000, a375), (1612189889226604800, a378), (782752958359891200, a388), (2461488404322067200, a466), (1170551626773120000, a473), (1357947574969478400, a476), (1441696268594160000000000000, a510), (3389885497657728000000000000, a526), (1298540738001484800, a551), (200794650018768000000000000, a573), (1930978802603692800, a586), (672274283724979200, a601), (3391840231091366400, a607), (164750337434016000000000000, a624), (591480799436448000000000000, a638), (556565692396896000000000000, a653), (2300495965254144000, a659), (989360391773030400, a677)], by decide +kernel⟩

private def group28 : PreparedGroup 25 9 Facts := ⟨7, 2133426, [(1928390980981176000000000000, a46), (159087130679933712000000000000, a47), (83643780144888000000000000, a146), (74787890652648000, a175), (872873112638340000000000000, a227), (3575459011687452000000000000, a292), (1166936095677830400, a305), (662792099593694400, a311), (144784308376828800, a349), (123176018019139200, a390), (41477205001032000000000000, a404), (1391785743932582400, a435), (2679824211177996000000000000, a515), (175339744288128000000000000, a529), (123881579160984000000000000, a631), (2494008535350528000000000000, a648), (363841499989699200, a674)], by decide +kernel⟩

private def group29 : PreparedGroup 25 9 Facts := ⟨7, 2167307, [(19841560565540256000000000000, a48), (1321098070793040000000000000, a222), (37791031907232000000000000, a405), (3822217928684856000000000000, a512), (55996974902448000000000000, a566), (2132753228563752000000000000, a649)], by decide +kernel⟩

private def group30 : PreparedGroup 25 9 Facts := ⟨7, 2136739, [(1906226483573592000000000000, a49), (79997410013509152000000000000, a50), (2181570532075800000000000000, a126), (227579761776470400, a135), (453557402051529600, a176), (100339295613278400, a177), (693790999271006400, a556)], by decide +kernel⟩

private def group31 : PreparedGroup 25 9 Facts := ⟨7, 2202338, [(5410240159342464000000000000, a51), (36620885007713088000000000000, a52), (427670267555289600, a112), (192519406502438400, a133), (3796823187598320000000000000, a223), (1213977575481350400, a238), (2282645999385792000, a262), (307810538530272000, a337), (789774967518278400, a340), (43216183224921600, a380), (684187983935596800, a437), (568277182811462400, a465), (1539259484535504000000000000, a507), (1650955701074832000000000000, a513), (3849692560486444800, a538), (2221540707588134400, a542), (720382008101068800, a581), (484758882908985600, a584), (263360794198636800, a606), (985229798100912000000000000, a641), (1002984273623952000000000000, a651), (1525696592205600000, a666)], by decide +kernel⟩

private def group32 : PreparedGroup 25 9 Facts := ⟨7, 2168405, [(2564051705784432000000000000, a53), (115605871305060096000000000000, a54), (23560456946169600, a111), (1240014431664000000000000, a118), (159873949764403200, a348), (857814968790432000000000000, a518), (492001270209043200, a541), (129662897227574400, a612)], by decide +kernel⟩

private def group33 : PreparedGroup 25 9 Facts := ⟨7, 2300499, [(182774963304288000000000000, a55), (1383463940135702400, a109), (109399938587856000000000000, a119), (49649253004800000000000000, a162), (142728216560784000000000000, a214), (68553692843760000000000000, a252), (218775539306592000000000000, a329), (106249401430272000000000000, a408), (42453761999472000000000000, a457)], by decide +kernel⟩

private def group34 : PreparedGroup 25 9 Facts := ⟨7, 2304779, [(730947741535152000000000000, a56), (2205211324061088000000000000, a57), (69511793624784000000000000, a629)], by decide +kernel⟩

private def group35 : PreparedGroup 25 9 Facts := ⟨7, 2168489, [(1507385394242496000000000000, a58), (81608243520446208000000000000, a59), (727785731051308800, a154), (1508153232959712000, a202), (505162895922000000000000000, a228), (322899027869232000000000000, a289), (92992564120608000000000000, a326), (1198983261905913600, a344), (3943261544720428800, a347), (322515891701568000, a432), (195464728263456000000000000, a453), (724251560862988800, a470), (751621667411692800, a478), (1128958301082528000000000000, a525), (922204788241939200, a546), (1216898764855603200, a611), (116376388771104000000000000, a623), (890988225484896000, a658)], by decide +kernel⟩

private def group36 : PreparedGroup 25 9 Facts := ⟨7, 6467392, [(19394431724166048000000000000, a60), (114241137463090656000000000000, a91)], by decide +kernel⟩

private def group37 : PreparedGroup 25 9 Facts := ⟨7, 6394466, [(831820907676816000000000000, a61), (3947351691212064000000000000, a92), (56891387536296480000000000000, a93), (7222555932682896000000000000, a94)], by decide +kernel⟩

private def group38 : PreparedGroup 25 9 Facts := ⟨7, 6463088, [(139744104186029472000000000000, a62), (61091702171568000000000000, a102), (1801002314880000000000000, a148), (227829640110364800, a179), (101503447896326400, a309), (100403445267648000000000000, a504)], by decide +kernel⟩

private def group39 : PreparedGroup 25 9 Facts := ⟨7, 6465472, [(27803810458657728000000000000, a63), (112866868044000000000000000, a163), (10335887384112000000000000, a411)], by decide +kernel⟩

private def group40 : PreparedGroup 25 9 Facts := ⟨7, 6395564, [(216893569768723584000000000000, a64), (16780960758240000000000000, a323), (158493071283264000000000000, a324), (78237730966608000000000000, a360), (193327432178630400, a384), (1694884396892832000, a427), (131652052324272000000000000, a502), (311830091727206400, a557), (7430673982262400, a592), (469151361141465600, a671)], by decide +kernel⟩

private def group41 : PreparedGroup 25 9 Facts := ⟨7, 6403908, [(3092892914573280000000000000, a65)], by decide +kernel⟩

private def group42 : PreparedGroup 25 9 Facts := ⟨7, 6467396, [(1896790083269040000000000000, a66), (312852355496496000000000000, a362)], by decide +kernel⟩

private def group43 : PreparedGroup 25 9 Facts := ⟨7, 6403924, [(6097096200286368000000000000, a67), (37930591840272300000000000000, a95)], by decide +kernel⟩

private def group44 : PreparedGroup 25 9 Facts := ⟨7, 6395436, [(3957417833880096000000000000, a68), (468375605601752736000000000000, a69), (4305826599267456000000000000, a96), (392852148187392000000000000, a327), (3240005684154393600, a336), (2003451017012611200, a341), (113154985465200000, a392)], by decide +kernel⟩

private def group45 : PreparedGroup 25 9 Facts := ⟨7, 6463056, [(13102245598800672000000000000, a70), (453021824790070272000000000000, a71), (258836022208684800, a108), (207322138098720000000000000, a147), (1621847760350515200, a156), (301665014357990400, a267), (599086134262771200, a300), (299852282706048000000000000, a454), (99335012813280000000000000, a455), (1137576655498579200, a484), (7581608865129888000000000000, a514), (2553008397671232000000000000, a522), (11142484508793600, a596), (2483690495737104000000000000, a643), (2890847226499776000000000000, a645)], by decide +kernel⟩

private def group46 : PreparedGroup 25 9 Facts := ⟨7, 2334288, [(4159363736690208000000000000, a72), (53388601097577984000000000000, a73), (2694986698797446400, a241), (4698425633616000000000000, a253), (1721293813638979200, a382)], by decide +kernel⟩

private def group47 : PreparedGroup 25 9 Facts := ⟨7, 2200150, [(15446023769434176000000000000, a74), (207502671544278336000000000000, a75), (345888239657241600, a127), (480087589367664000000000000, a164), (931128149212934400, a169), (305262376265520000000000000, a191), (828614472581491200, a195), (101686050970272000000000000, a250), (313768246777056000000000000, a254), (3605377858420032000000000000, a286), (2889440497664640000000000000, a291), (337385500225200000000000000, a332), (238747194706464000000000000, a357), (935052413336208000000000000, a368), (951812946285062400, a383), (1358635600634515200, a387), (151554702706992000000000000, a414), (2797649506774598400, a418), (5063329995298675200, a420), (186445705150425600, a429), (26657840702880000000000000, a460), (883924612886707200, a464), (694017323347795200, a475), (537529828064688000000000000, a506), (522602196039936000000000000, a517), (1463420711221689600, a531), (466545053265177600, a534), (270369440266809600, a543), (178880904245088000000000000, a569), (126917048305008000000000000, a575), (350439267913056000, a580), (574456188817670400, a589), (4658969974552185600, a590), (1596134830258022400, a598), (2240470000686384000000000000, a633), (1476617460100992000000000000, a646), (141595647505228800, a655), (205952269766400000, a661), (357556263816556800, a665)], by decide +kernel⟩

private def group48 : PreparedGroup 25 9 Facts := ⟨7, 2201260, [(8603784765448416000000000000, a76), (103852837141632000000000000, a103), (3203221486032000000000000, a104), (4400766192917664000000000000, a123), (2781063966473280000000000000, a124), (656239289603097600, a130), (635682198130444800, a134), (550821178830758400, a168), (451723215178425600, a171), (394064818307280000000000000, a189), (67224702025872000000000000, a190), (150177463116249600, a196), (931489612887110400, a294), (290365703020857600, a299), (2965329624261168000000000000, a371), (127246039029936000000000000, a409), (199506697564204800, a421), (2729702685013401600, a423), (175516551749088000000000000, a458), (414591019213248000000000000, a459), (509145658513804800, a483), (5765368610393856000000000000, a508), (1826409833347824000000000000, a527), (1555480281024230400, a532), (1173311499024288000, a536), (2890766197396281600, a579), (891113898156480000, a585), (450239085182361600, a604), (549606278722032000000000000, a639), (1773423858486672000000000000, a652), (2263168138296844800, a656), (1338594889689043200, a662)], by decide +kernel⟩

private def group49 : PreparedGroup 25 9 Facts := ⟨7, 2198834, [(1650361857068304000000000000, a77), (80827808372735904000000000000, a78), (966101163538176000, a170), (268069076248176000, a200), (1181541484209744000000000000, a225), (1367416772868556800, a235), (8280351521352000000000000, a370), (334826431394947200, a381), (7278454506240000000000000, a415), (1375795199686406400, a438), (552013929794304000, a482), (272634635222424000000000000, a528), (519274032860534400, a613), (1536013892419401600, a672)], by decide +kernel⟩

private def group50 : PreparedGroup 25 9 Facts := ⟨7, 6395404, [(1459941152179968000000000000, a79), (18877777703339040000000000000, a80), (990396643501008000, a270), (2108528601415344000, a302), (2695543694091129600, a376), (887821452694828800, a487), (697609942318339200, a544), (1427588214312024000000000000, a650), (806654308849056000, a663)], by decide +kernel⟩

private def group51 : PreparedGroup 25 9 Facts := ⟨7, 6395492, [(5874178355655552000000000000, a81), (313948813007155680000000000000, a82), (357944950955304000000000000, a226), (156826249367400000000000000, a255), (727300711847520000000000000, a290), (183722909832259200, a343), (752556727080072000000000000, a367), (22996852531488000000000000, a406), (93687302911032000000000000, a462), (2630811089227320000000000000, a524), (326362306645008000000000000, a571), (812355796599580800, a594)], by decide +kernel⟩

private def group52 : PreparedGroup 25 9 Facts := ⟨7, 6395476, [(430611743680344000000000000, a83), (6352737526842480000000000000, a84), (637728310156939200, a105), (1468589473755316800, a157), (1176369382798380000000000000, a520), (703246378902768000000000000, a530), (73146857193432000000000000, a626)], by decide +kernel⟩

private def group53 : PreparedGroup 25 9 Facts := ⟨7, 2198962, [(449253334532808000000000000, a85), (429684717193056000, a266), (276385977522388800, a303), (2065575335179788000000000000, a521)], by decide +kernel⟩

private def group54 : PreparedGroup 25 9 Facts := ⟨7, 6402826, [(174748044143646108000000000000, a90)], by decide +kernel⟩

private def group55 : PreparedGroup 25 9 Facts := ⟨6, 33877, [(2182821498548568000000000000, a98), (1112248808819158000, a212), (2108973051281736800, a618), (312637453990088400, a619), (596293946114827600, a620)], by decide +kernel⟩

private def group56 : PreparedGroup 25 9 Facts := ⟨5, 1101, [(41807643414000, a106), (121839868013200, a128), (382079568416800, a199), (274162789014400, a234), (296017655216000, a237), (9903945612000, a239), (50885384728400, a260), (197384475527200, a269), (392543817056000, a385), (804280971691200, a391), (42310996913174400, a395), (430030846543200, a424), (94655067742440000, a425), (177556600415600, a426), (19433718068800, a431), (674967971514800, a439), (9326254726400, a441), (242848257710000, a477), (734438150604400, a479), (120961880233200, a540), (2031193959200, a553), (158522594663200, a600), (455468308412000, a602), (216598092467600, a608), (389516067402400, a615), (34831829733600, a678)], by decide +kernel⟩

private def group57 : PreparedGroup 25 9 Facts := ⟨7, 6462984, [(100136945600784000000000000, a215), (57518902984752000000000000, a456)], by decide +kernel⟩

def groups : List (PreparedGroup 25 9 Facts) := [
group0, group1, group2, group3, group4, group5, group6, group7, group8, group9, group10, group11, group12, group13, group14, group15, group16, group17, group18, group19, group20, group21, group22, group23, group24, group25, group26, group27, group28, group29, group30, group31, group32, group33, group34, group35, group36, group37, group38, group39, group40, group41, group42, group43, group44, group45, group46, group47, group48, group49, group50, group51, group52, group53, group54, group55, group56, group57
]

def rows : List (ℕ × PreparedRow 25 9 Facts) := groups.flatMap (·.rows)

def score (word : ℕ) : ℤ := evalPreparedGroups groups (matrix 10 word)

end DegreeFourStarPureDouble
