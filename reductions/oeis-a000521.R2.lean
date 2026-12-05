import OMAStatements.S_oeis_a000521

/-!
# Perfect powers in OEIS A000521

The ratio comparison follows unconditionally from the coefficient-contour estimates
and the finite initial calculation below. The remaining hypotheses split the
perfect-power question into squares and powers of odd prime exponent.

The analytic and finite coefficient arguments are from the A000521 Lean archive
by bmbernie, https://gist.github.com/bmbernie/087ac8546c9e2236f14387abdbb4eb82.
-/

section Bessel

/-!
# Integral bound for the main Rademacher term

The Laplace integral for the modified Bessel function I₁ contains
`√(1 - v)` on `[0, 1]`, extended by zero. A quadratic approximation with
a global cubic remainder allows the main term to be bounded by Gamma
moments. This file does not identify the formal coefficients of j with
the Rademacher series.
-/

open Real MeasureTheory Set

namespace A000521

theorem sqrt_sub_quadratic_error {v : ℝ} (hv : 0 ≤ v) :
    |√(1 - v) - (1 - v / 2 - v ^ 2 / 8)| ≤ 3 * v ^ 3 / 8 := by
  by_cases h : v ≤ 1
  · let z := √(1 - v)
    have hz : 0 ≤ z := sqrt_nonneg _
    have hz₂ : z ^ 2 = 1 - v := sq_sqrt (sub_nonneg.mpr h)
    have hz₁ : z ≤ 1 := (sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩ : √(1 - v) ≤ 1)
    have hvz : v = 1 - z ^ 2 := by linarith
    have hdiff : 1 - v / 2 - v ^ 2 / 8 - z = (1 - z) ^ 3 * (z + 3) / 8 := by
      rw [hvz]
      ring
    have hzsub : 0 ≤ 1 - z := sub_nonneg.mpr hz₁
    have hprod : 0 ≤ (1 - z) ^ 3 * (z + 3) / 8 := by positivity
    change |z - (1 - v / 2 - v ^ 2 / 8)| ≤ _
    rw [abs_of_nonpos (by linarith), neg_sub, hdiff, hvz]
    calc
      (1 - z) ^ 3 * (z + 3) / 8 ≤ (1 - z) ^ 3 * (3 * (1 + z) ^ 3) / 8 := by
        gcongr
        nlinarith only [hz, sq_nonneg z, pow_nonneg hz 3]
      _ = 3 * (1 - z ^ 2) ^ 3 / 8 := by ring
  · have h₁ : 1 ≤ v := le_of_lt (lt_of_not_ge h)
    have hv₂ : 1 ≤ v ^ 2 := by nlinarith
    have hv₃ : 1 ≤ v ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg v)]
    have hv₃₂ : v ^ 2 ≤ v ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg v)]
    rw [sqrt_eq_zero_of_nonpos (by linarith)]
    exact abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg (v - 1)]⟩

theorem sqrt_sub_quadratic_refined {v : ℝ} (hv : 0 ≤ v) :
    |√(1 - v) - (1 - v / 2 - v ^ 2 / 8)| ≤ v ^ 3 / 4 + v ^ 4 / 4 := by
  by_cases hv₁ : v ≤ 1 / 2
  · let z := √(1 - v)
    have hz : 0 ≤ z := sqrt_nonneg _
    have hz₂ : z ^ 2 = 1 - v := sq_sqrt (by linarith)
    have hzlow : 1 / 2 ≤ z := (le_sqrt (by norm_num) (by linarith)).2 (by linarith)
    have hz₁ : z ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hvz : v = 1 - z ^ 2 := by linarith
    have hdiff : 1 - v / 2 - v ^ 2 / 8 - z = (1 - z) ^ 3 * (z + 3) / 8 := by
      rw [hvz]
      ring
    have hzsub : 0 ≤ 1 - z := sub_nonneg.mpr hz₁
    have hprod : 0 ≤ (1 - z) ^ 3 * (z + 3) / 8 := by positivity
    change |z - (1 - v / 2 - v ^ 2 / 8)| ≤ _
    rw [abs_of_nonpos (by linarith), neg_sub, hdiff, hvz]
    calc
      (1 - z) ^ 3 * (z + 3) / 8 ≤ (1 - z) ^ 3 * (2 * (1 + z) ^ 3) / 8 := by
        gcongr
        nlinarith only [hzlow, sq_nonneg z, pow_nonneg hz 3]
      _ = (1 - z ^ 2) ^ 3 / 4 := by ring
      _ ≤ _ := by linarith [show 0 ≤ (1 - z ^ 2) ^ 4 by positivity]
  · apply (sqrt_sub_quadratic_error hv).trans
    nlinarith [mul_nonneg (show 0 ≤ v - 1 / 2 by linarith) (pow_nonneg hv 3)]

private noncomputable def kernel (u : ℝ) : ℝ := exp (-u) * √u

private noncomputable def moment (x : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  kernel u * (u / (2 * x)) ^ k

private theorem moment_data (x : ℝ) (k : ℕ) :
    IntegrableOn (moment x k) (Ioi 0) ∧
      (∫ u in Ioi 0, moment x k u) = Gamma ((k : ℝ) + 3 / 2) / (2 * x) ^ k := by
  let f (u : ℝ) := exp (-u) * u ^ ((k : ℝ) + 3 / 2 - 1)
  have hpos : 0 < (k : ℝ) + 3 / 2 := by positivity
  have hf : IntegrableOn f (Ioi 0) := GammaIntegral_convergent hpos
  have hrel {u : ℝ} (hu : u ∈ Ioi (0 : ℝ)) : moment x k u = f u / (2 * x) ^ k := by
    change 0 < u at hu
    unfold moment kernel f
    rw [div_pow, sqrt_eq_rpow, ← rpow_natCast u k, ← mul_div_assoc, mul_assoc,
      ← rpow_add hu]
    congr 3
    ring
  refine ⟨?_, ?_⟩
  · refine (hf.div_const ((2 * x) ^ k)).congr ?_
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with u hu
    exact (hrel hu).symm
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ hrel hu), integral_div]
    rw [Gamma_eq_integral hpos]

/-- The integral for the leading Rademacher term divided by its exponential scale. -/
private noncomputable def normalizedBessel (x : ℝ) : ℝ :=
  (∫ u in Ioi 0, kernel u * √(1 - u / (2 * x))) / Gamma (3 / 2)

theorem normalizedBessel_error {x : ℝ} (hx : 0 < x) :
    |normalizedBessel x - (1 - 3 / (8 * x) - 15 / (128 * x ^ 2))| ≤
      105 / (256 * x ^ 3) + 945 / (1024 * x ^ 4) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hmem : ∀ᵐ u ∂μ, u ∈ Ioi (0 : ℝ) := self_mem_ae_restrict measurableSet_Ioi
  let g (u : ℝ) := kernel u * √(1 - u / (2 * x))
  let p (u : ℝ) := moment x 0 u - moment x 1 u / 2 - moment x 2 u / 8
  let e (u : ℝ) := moment x 3 u / 4 + moment x 4 u / 4
  have hm (k : ℕ) : Integrable (moment x k) μ := (moment_data x k).1
  have hgi : Integrable g μ := by
    have hgcont : Continuous g := by unfold g kernel; fun_prop
    refine (hm 0).mono_nonneg hgcont.aestronglyMeasurable ?_ ?_
    · exact ae_of_all _ (fun u ↦ by unfold g kernel; positivity)
    · filter_upwards [hmem] with u hu
      have hu' : 0 ≤ u := (mem_Ioi.mp hu).le
      have hs : √(1 - u / (2 * x)) ≤ 1 :=
        sqrt_le_iff.mpr ⟨by norm_num, by linarith [show 0 ≤ u / (2 * x) by positivity]⟩
      change kernel u * √(1 - u / (2 * x)) ≤ kernel u * (u / (2 * x)) ^ 0
      rw [pow_zero]
      exact mul_le_mul_of_nonneg_left hs (by unfold kernel; positivity)
  have hpi : Integrable p μ := ((hm 0).sub ((hm 1).div_const 2)).sub ((hm 2).div_const 8)
  have hei : Integrable e μ := ((hm 3).div_const 4).add ((hm 4).div_const 4)
  have hbound : ∀ᵐ u ∂μ, ‖g u - p u‖ ≤ e u := by
    filter_upwards [hmem] with u hu
    have hu' : 0 ≤ u := (mem_Ioi.mp hu).le
    have hv : 0 ≤ u / (2 * x) := by positivity
    have hk : 0 ≤ kernel u := by unfold kernel; positivity
    simp only [g, p, e, moment, pow_zero, mul_one, Real.norm_eq_abs]
    rw [show kernel u * √(1 - u / (2 * x)) -
        (kernel u - kernel u * (u / (2 * x)) ^ 1 / 2 -
          kernel u * (u / (2 * x)) ^ 2 / 8) =
        kernel u * (√(1 - u / (2 * x)) -
          (1 - (u / (2 * x)) / 2 - (u / (2 * x)) ^ 2 / 8)) by ring,
      abs_mul, abs_of_nonneg hk]
    calc
      _ ≤ kernel u * ((u / (2 * x)) ^ 3 / 4 + (u / (2 * x)) ^ 4 / 4) :=
        mul_le_mul_of_nonneg_left (sqrt_sub_quadratic_refined hv) hk
      _ = _ := by ring
  have herror := norm_integral_le_of_norm_le hei hbound
  rw [integral_sub hgi hpi, Real.norm_eq_abs] at herror
  have hmoment (k : ℕ) : (∫ u, moment x k u ∂μ) =
      Gamma ((k : ℝ) + 3 / 2) / (2 * x) ^ k := (moment_data x k).2
  have hg5 : Gamma (5 / 2) = 3 / 2 * Gamma (3 / 2) := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num)]
  have hg7 : Gamma (7 / 2) = 15 / 4 * Gamma (3 / 2) := by
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), hg5]
    ring
  have hg9 : Gamma (9 / 2) = 105 / 8 * Gamma (3 / 2) := by
    rw [show (9 / 2 : ℝ) = 7 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), hg7]
    ring
  have hg11 : Gamma (11 / 2) = 945 / 16 * Gamma (3 / 2) := by
    rw [show (11 / 2 : ℝ) = 9 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), hg9]
    ring
  have hcalc₁ : (∫ u, p u ∂μ) = Gamma (3 / 2) * (1 - 3 / (8 * x) - 15 / (128 * x ^ 2)) := by
    have hp01 : Integrable (fun u ↦ moment x 0 u - moment x 1 u / 2) μ :=
      (hm 0).sub ((hm 1).div_const 2)
    unfold p
    rw [integral_sub hp01 ((hm 2).div_const 8),
      integral_sub (hm 0) ((hm 1).div_const 2), integral_div, integral_div, hmoment, hmoment, hmoment]
    norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, pow_zero, div_one]
    rw [hg5, hg7]
    field_simp
    ring
  have hcalc₂ : (∫ u, e u ∂μ) = Gamma (3 / 2) *
      (105 / (256 * x ^ 3) + 945 / (1024 * x ^ 4)) := by
    unfold e
    rw [integral_add ((hm 3).div_const 4) ((hm 4).div_const 4),
      integral_div, integral_div, hmoment, hmoment]
    norm_num only [Nat.cast_ofNat]
    rw [hg9, hg11]
    field_simp
    ring
  have hGamma : 0 < Gamma (3 / 2 : ℝ) := Gamma_pos_of_pos (by norm_num)
  unfold normalizedBessel
  change |(∫ u, g u ∂μ) / Gamma (3 / 2) - _| ≤ _
  rw [show (∫ u, g u ∂μ) / Gamma (3 / 2) - (1 - 3 / (8 * x) - 15 / (128 * x ^ 2)) =
      ((∫ u, g u ∂μ) - Gamma (3 / 2) * (1 - 3 / (8 * x) - 15 / (128 * x ^ 2))) /
        Gamma (3 / 2) by field_simp,
    abs_div, abs_of_pos hGamma, div_le_iff₀ hGamma]
  rw [hcalc₁, hcalc₂] at herror
  simpa only [mul_comm] using herror

theorem normalizedBessel_third_order {x : ℝ} (hx : 16 ≤ x) :
    |normalizedBessel x - (1 - 3 / (8 * x) - 15 / (128 * x ^ 2))| ≤
      105 / (128 * √2 * x ^ 3) := by
  have hxpos : 0 < x := by linarith
  have hs : √(2 : ℝ) ≤ 3 / 2 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine (normalizedBessel_error hxpos).trans ?_
  have hb : 945 / (1024 * x) ≤ (945 / (1024 * 16) : ℝ) := by
    gcongr
  have hc : (105 / (128 * (3 / 2)) : ℝ) ≤ 105 / (128 * √2) := by
    gcongr
  calc
    _ = (105 / 256 + 945 / (1024 * x)) / x ^ 3 := by field_simp
    _ ≤ (105 / (128 * √2)) / x ^ 3 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

theorem normalizedBessel_at_coefficients {n : ℝ} (hn : 2 ≤ n) :
    let s := √n
    let d := 1 - (3 / (32 * π)) / s - (15 / (2048 * π ^ 2)) / n
    |normalizedBessel (4 * π * s) - d| ≤ (105 / (128 * √2 * (4 * π) ^ 3)) / (n * s) := by
  let s := √n
  let t := 4 * π * s
  have hs₂ : s ^ 2 = n := sq_sqrt (by linarith)
  have hslow : (4 / 3 : ℝ) ≤ s := (le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have ht : 16 ≤ t := by
    calc
      _ = 4 * 3 * (4 / 3) := by norm_num
      _ ≤ 4 * π * s := by gcongr; exact Real.pi_gt_three.le
  have hmain := normalizedBessel_third_order ht
  have heq : 1 - 3 / (8 * t) - 15 / (128 * t ^ 2) =
      1 - (3 / (32 * π)) / s - (15 / (2048 * π ^ 2)) / n := by
    rw [← hs₂]
    dsimp only [t]
    ring
  have hrhs : 105 / (128 * √2 * t ^ 3) =
      (105 / (128 * √2 * (4 * π) ^ 3)) / (n * s) := by
    rw [← hs₂]
    dsimp only [t]
    ring
  rw [heq, hrhs] at hmain
  exact hmain

/-- The Rademacher leading-term estimate implies the remainder required in reduction R1. -/
theorem coefficient_bound_of_leading {n c : ℝ} (hn : 2 ≤ n)
    (hleading :
      let s := √n
      let scale := exp (4 * π * s - (3 / 4) * log n - log 2 / 2)
      |c / scale - normalizedBessel (4 * π * s)| ≤ 62 * √2 * exp (-(2 * π * s))) :
    let s := √n
    let scale := exp (4 * π * s - (3 / 4) * log n - log 2 / 2)
    let d := 1 - (3 / (32 * π)) / s - (15 / (2048 * π ^ 2)) / n
    |c / scale - d| ≤
      (105 / (128 * √2 * (4 * π) ^ 3)) / (n * s) + 62 * √2 * exp (-(2 * π * s)) := by
  let s := √n
  let t := 4 * π * s
  let scale := exp (t - (3 / 4) * log n - log 2 / 2)
  have hmain := normalizedBessel_at_coefficients hn
  dsimp only at hmain
  dsimp only at hleading ⊢
  calc
    _ ≤ |c / scale - normalizedBessel t| +
        |normalizedBessel t - (1 - (3 / (32 * π)) / s - (15 / (2048 * π ^ 2)) / n)| :=
      abs_sub_le _ _ _
    _ ≤ _ := by linarith

private theorem circle_error_bound {s C : ℝ} (hs : 31 / 10 ≤ s) (hC : 0 ≤ C) (hCmax : C ≤ 4000) :
    √2 * s * √s * ((1 + 6 / s) * exp (-(π * s)) + C * exp (-(2 * π * s))) ≤
      (3 / 50) / s ^ 3 := by
  let s₀ : ℝ := 31 / 10
  let p : ℝ := 157 / 50
  have hs₀ : 0 < s₀ := by norm_num [s₀]
  have hs' : 0 < s := hs₀.trans_le hs
  have hπ : p ≤ π := by
    rw [show p = (3.14 : ℝ) by norm_num [p]]
    exact pi_gt_d2.le
  have hbase : 16000 ≤ exp (p * s₀) := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (x := p * s₀) (by norm_num [p, s₀]) 23)
    norm_num [p, s₀, Finset.sum_range_succ, Nat.factorial]
  have hdiff : 0 ≤ s - s₀ := sub_nonneg.mpr hs
  have hp : 5 / s₀ ≤ p := by norm_num [p, s₀]
  have hlinear : s / s₀ ≤ exp ((s - s₀) / s₀) := by
    have := add_one_le_exp ((s - s₀) / s₀)
    linarith [show (s - s₀) / s₀ + 1 = s / s₀ by field_simp; ring]
  have hgrowth : (s / s₀) ^ 5 ≤ exp (p * (s - s₀)) := calc
    _ ≤ exp ((s - s₀) / s₀) ^ 5 := by gcongr
    _ = exp (5 * ((s - s₀) / s₀)) := by simpa using (exp_nat_mul ((s - s₀) / s₀) 5).symm
    _ ≤ _ := exp_le_exp.mpr (calc
      _ = (5 / s₀) * (s - s₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp hdiff)
  have hexp : 16000 * (s / s₀) ^ 5 ≤ exp (π * s) := calc
    _ ≤ exp (p * s₀) * exp (p * (s - s₀)) := by gcongr
    _ = exp (p * s) := by rw [← exp_add]; congr 1; ring
    _ ≤ _ := exp_le_exp.mpr (by gcongr)
  have hfirst : s ^ 5 * exp (-(π * s)) ≤ s₀ ^ 5 / 16000 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    have hh := mul_le_mul_of_nonneg_left hexp (pow_nonneg hs₀.le 5)
    have hi : s₀ ^ 5 * (16000 * (s / s₀) ^ 5) = s ^ 5 * 16000 := by
      field_simp
    rwa [hi] at hh
  have hexp' : 16000 ≤ exp (π * s) := calc
    _ ≤ exp (p * s₀) := hbase
    _ ≤ _ := exp_le_exp.mpr (by gcongr)
  have hsecond : s ^ 5 * exp (-(2 * π * s)) ≤ s₀ ^ 5 / 16000 ^ 2 := calc
    _ = (s ^ 5 * exp (-(π * s))) * exp (-(π * s)) := by
      rw [mul_assoc (s ^ 5), ← exp_add]
      congr 2
      ring
    _ ≤ (s₀ ^ 5 / 16000) * (1 / 16000) := by
      apply mul_le_mul hfirst ?_ (exp_pos _).le (by positivity)
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexp'
    _ = _ := by ring
  have hmul : √2 * s * √s * s ^ 3 ≤ s ^ 5 := by
    have hsqrt : √2 * √s ≤ s := by
      rw [← sqrt_mul (by norm_num)]
      exact sqrt_le_iff.mpr ⟨hs'.le, by nlinarith [mul_nonneg (show 0 ≤ s - 2 by linarith) hs'.le]⟩
    calc
      _ = (√2 * √s) * s ^ 4 := by ring
      _ ≤ s * s ^ 4 := mul_le_mul_of_nonneg_right hsqrt (pow_nonneg hs'.le 4)
      _ = _ := by ring
  have hfac : (1 + 6 / s) ≤ 3 := by
    have : 6 / s ≤ (6 / 3 : ℝ) := by gcongr; linarith
    linarith
  apply (le_div_iff₀ (pow_pos hs' 3)).2
  calc
    _ = (√2 * s * √s * s ^ 3) * ((1 + 6 / s) * exp (-(π * s)) +
        C * exp (-(2 * π * s))) := by ring
    _ ≤ s ^ 5 * (3 * exp (-(π * s)) + C * exp (-(2 * π * s))) := by gcongr
    _ = 3 * (s ^ 5 * exp (-(π * s))) + C * (s ^ 5 * exp (-(2 * π * s))) := by ring
    _ ≤ 3 * (s₀ ^ 5 / 16000) + C * (s₀ ^ 5 / 16000 ^ 2) := by gcongr
    _ ≤ 3 * (s₀ ^ 5 / 16000) + 4000 * (s₀ ^ 5 / 16000 ^ 2) := by gcongr
    _ ≤ _ := by norm_num [s₀]

/-- The coefficient-circle error gives the same uniform band as reduction R1
from index ten, when the bounded holomorphic part of j contributes at most 4000. -/
theorem coefficient_band_of_circle_with_constant {n c C : ℝ} (hn : 10 ≤ n)
    (hC : 0 ≤ C) (hCmax : C ≤ 4000)
    (hleading :
      let s := √n
      let scale := exp (4 * π * s - (3 / 4) * log n - log 2 / 2)
      |c / scale - normalizedBessel (4 * π * s)| ≤
        √2 * s * √s * ((1 + 6 / s) * exp (-(π * s)) + C * exp (-(2 * π * s)))) :
    let s := √n
    let scale := exp (4 * π * s - (3 / 4) * log n - log 2 / 2)
    let d := 1 - (3 / (32 * π)) / s - (15 / (2048 * π ^ 2)) / n
    |c / scale - d| ≤ 1 / (16 * n * s) := by
  let s := √n
  have hs : 31 / 10 ≤ s := le_sqrt_of_sq_le (by linarith)
  have hsp : 0 < s := by linarith
  have hs₂ : s ^ 2 = n := sq_sqrt (by linarith)
  have htail := hleading.trans (circle_error_bound hs hC hCmax)
  have hmain := normalizedBessel_at_coefficients (show 2 ≤ n by linarith)
  dsimp only at hmain
  have hπ : (12 : ℝ) ≤ 4 * π := by linarith [pi_gt_three]
  have hh : (128 : ℝ) * 1 * 12 ^ 3 ≤ 128 * √2 * (4 * π) ^ 3 := by
    gcongr
    exact one_lt_sqrt_two.le
  have hc : 105 / (128 * √2 * (4 * π) ^ 3) ≤ (1 / 1000 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have him : s ^ 3 = n * s := by rw [← hs₂]; ring
  rw [him] at htail
  have hmain' := hmain.trans (div_le_div_of_nonneg_right hc (show 0 ≤ n * s by positivity))
  dsimp only at htail hmain' ⊢
  refine (abs_sub_le _ (normalizedBessel (4 * π * √n)) _).trans ?_
  refine (add_le_add htail hmain').trans ?_
  change (3 / 50) / (n * s) + (1 / 1000) / (n * s) ≤ 1 / (16 * n * s)
  rw [← add_div, show 16 * n * s = 16 * (n * s) by ring]
  rw [← div_div (1 : ℝ) 16 (n * s)]
  exact div_le_div_of_nonneg_right (show (3 / 50 + 1 / 1000 : ℝ) ≤ 1 / 16 by norm_num)
    (show 0 ≤ n * s by positivity)

theorem coefficient_band_of_circle {n c : ℝ} (hn : 10 ≤ n)
    (hleading :
      let s := √n
      let scale := exp (4 * π * s - (3 / 4) * log n - log 2 / 2)
      |c / scale - normalizedBessel (4 * π * s)| ≤
        √2 * s * √s * ((1 + 6 / s) * exp (-(π * s)) + 2600 * exp (-(2 * π * s)))) :
    let s := √n
    let scale := exp (4 * π * s - (3 / 4) * log n - log 2 / 2)
    let d := 1 - (3 / (32 * π)) / s - (15 / (2048 * π ^ 2)) / n
    |c / scale - d| ≤ 1 / (16 * n * s) :=
  coefficient_band_of_circle_with_constant hn (by norm_num) (by norm_num) hleading

end A000521

end Bessel

section ArcDeformation

/-! The central horizontal chord can be replaced by the upper circular arc. -/

open Complex Real Set MeasureTheory
open scoped Interval

namespace A000521

private theorem path_integral_eq_sub {U : Set ℂ} {F G : ℂ → ℂ}
    (hF : ContinuousOn F U) (hG : ∀ z ∈ U, HasDerivAt G (F z) z)
    {a b : ℝ} {p p' : ℝ → ℂ} (hp : ∀ t : ℝ, HasDerivAt p (p' t) t)
    (hp' : Continuous p') (hmem : MapsTo p [[a, b]] U) :
    (∫ t in a..b, F (p t) * p' t) = G (p b) - G (p a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G ∘ p)
  · intro t ht
    simpa [smul_eq_mul] using
      HasFDerivAt.comp_hasDerivAt t (hG (p t) (hmem ht)).complexToReal_fderiv (hp t)
  · have hpc : Continuous p := continuous_iff_continuousAt.mpr (fun t ↦ (hp t).continuousAt)
    exact ((hF.comp hpc.continuousOn hmem).mul hp'.continuousOn).intervalIntegrable

/-- A holomorphic function has the same integral along the chord and the clockwise arc. -/
theorem chord_eq_clockwise_arc {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im}) {r : ℝ} (hr : 0 < r) :
    let h := r / √2
    (∫ t in -h..h, F ((t : ℂ) + (h : ℂ) * I)) =
      -(∫ θ in π / 4..3 * π / 4, F (circleMap 0 r θ) * deriv (circleMap 0 r) θ) := by
  let h : ℝ := r / √2
  let B : Set ℂ := Metric.ball ((r : ℂ) * I) r
  have hsub : B ⊆ {z : ℂ | 0 < z.im} := by
    intro z hz
    change dist z ((r : ℂ) * I) < r at hz
    rw [Complex.dist_eq_re_im] at hz
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
      mul_one, add_zero] at hz
    have hz₂ := (sqrt_lt' hr).mp hz
    change 0 < z.im
    by_contra! him
    nlinarith [sq_nonneg z.re, sq_nonneg z.im, mul_nonneg hr.le (neg_nonneg.mpr him)]
  obtain ⟨G, hG⟩ := (hF.mono hsub).isExactOn_ball
  have hFc : ContinuousOn F B := (hF.mono hsub).continuousOn
  have hs₂ : √(2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have hsp : 0 < √(2 : ℝ) := sqrt_pos.2 (by norm_num)
  have hhp : 0 < h := by dsimp [h]; positivity
  have hh₂ : h ^ 2 = r ^ 2 / 2 := by rw [show h = r / √2 by rfl, div_pow, hs₂]
  have hhalf : r / 2 < h := by
    have hroot : √(2 : ℝ) < 2 := (sqrt_lt' (by norm_num)).2 (by norm_num)
    exact div_lt_div_of_pos_left hr hsp hroot
  let chord (t : ℝ) : ℂ := (t : ℂ) + (h : ℂ) * I
  have hchord : MapsTo chord [[-h, h]] B := by
    intro t ht
    rw [uIcc_of_le (by linarith : -h ≤ h)] at ht
    have htabs : |t| ≤ h := abs_le.mpr ht
    have htsq : t ^ 2 ≤ h ^ 2 := by
      rw [← sq_abs t]
      gcongr
    change dist (chord t) ((r : ℂ) * I) < r
    rw [Complex.dist_eq_re_im]
    simp only [chord, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, sub_zero, mul_one, zero_add, add_zero]
    apply (sqrt_lt' hr).2
    have hprod : 0 < r * (h - r / 2) := mul_pos hr (sub_pos.mpr hhalf)
    nlinarith [hh₂]
  have hsin (θ : ℝ) (ht : θ ∈ [[π / 4, 3 * π / 4]]) : 1 / 2 < Real.sin θ := by
    rw [uIcc_of_le (by linarith [pi_pos] : π / 4 ≤ 3 * π / 4)] at ht
    have hlow : Real.sin (π / 4) ≤ Real.sin θ := by
      by_cases hc : θ ≤ π / 2
      · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hc ht.1
      · rw [← Real.sin_pi_sub θ]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith)
          (by linarith [ht.2])
    rw [sin_pi_div_four] at hlow
    linarith [one_lt_sqrt_two]
  have hArc : MapsTo (circleMap 0 r) [[π / 4, 3 * π / 4]] B := by
    intro θ hθ
    change dist (circleMap 0 r θ) ((r : ℂ) * I) < r
    rw [Complex.dist_eq_re_im, circleMap_zero, Complex.exp_ofReal_mul_I]
    simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      sub_zero, zero_mul, mul_one, zero_add, add_zero]
    apply (sqrt_lt' hr).2
    have hsmall : 0 < r ^ 2 * (Real.sin θ - 1 / 2) :=
      mul_pos (by positivity) (sub_pos.mpr (hsin θ hθ))
    nlinarith [congrArg (fun a : ℝ ↦ r ^ 2 * a) (sin_sq_add_cos_sq θ)]
  have hcγ (t : ℝ) : HasDerivAt chord 1 t := by
    simpa [chord] using (ofRealCLM.hasDerivAt (x := t)).add_const ((h : ℂ) * I)
  have haγ (θ : ℝ) : HasDerivAt (circleMap 0 r) (circleMap 0 r θ * I) θ :=
    hasDerivAt_circleMap 0 r θ
  have ha' : Continuous (fun θ ↦ circleMap 0 r θ * I) :=
    (continuous_circleMap 0 r).mul continuous_const
  have hcEq := path_integral_eq_sub hFc hG hcγ (p' := fun _ ↦ 1) continuous_const hchord
  have haEq := path_integral_eq_sub hFc hG haγ ha' hArc
  have hhex : r * (√2 / 2) = h := by
    dsimp [h]
    field_simp
    nlinarith [congrArg (fun t : ℝ ↦ r * t) hs₂]
  have hend₁ : circleMap 0 r (π / 4) = chord h := by
    rw [circleMap_zero, Complex.exp_ofReal_mul_I, cos_pi_div_four, sin_pi_div_four]
    apply Complex.ext <;> simp [chord, hhex]
  have hend₂ : circleMap 0 r (3 * π / 4) = chord (-h) := by
    rw [show 3 * π / 4 = π - π / 4 by ring, circleMap_zero, Complex.exp_ofReal_mul_I,
      Real.cos_pi_sub, Real.sin_pi_sub, cos_pi_div_four, sin_pi_div_four]
    apply Complex.ext <;> simp [chord, mul_neg, hhex]
  dsimp only
  simp only [mul_one] at hcEq
  simp only [deriv_circleMap]
  rw [haEq, hend₁, hend₂, neg_sub]
  exact hcEq

/-- Estimate the two arcs omitted when replacing the horizontal chord by the full circle. -/
theorem chord_to_circle_error {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im}) {r : ℝ} (hr : 0 < r)
    (hPolar : ∀ θ : ℝ, F (circleMap 0 r θ) = (Real.exp (4 * π / r * Real.sin θ) : ℂ)) :
    let h := r / √2
    ‖(∫ t in -h..h, F ((t : ℂ) + (h : ℂ) * I)) + circleIntegral F 0 r‖ ≤
      6 * r * Real.exp (3 * π / r) := by
  let f (θ : ℝ) := F (circleMap 0 r θ) * deriv (circleMap 0 r) θ
  let C := r * Real.exp (3 * π / r)
  have hcont : Continuous f := by
    unfold f
    simp only [hPolar, deriv_circleMap]
    exact (Complex.continuous_ofReal.comp (by fun_prop)).mul
      ((continuous_circleMap 0 r).mul continuous_const)
  have hnorm (θ : ℝ) (hθ : Real.sin θ ≤ 3 / 4) : ‖f θ‖ ≤ C := by
    dsimp only [f]
    rw [hPolar, deriv_circleMap, norm_mul, norm_mul, norm_circleMap_zero,
      abs_of_pos hr, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    unfold C
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hr.le
    have hp : 0 ≤ 4 * π / r := by positivity
    calc
      _ ≤ (4 * π / r) * (3 / 4) := mul_le_mul_of_nonneg_left hθ hp
      _ = _ := by ring
  have hsmall : √(2 : ℝ) / 2 ≤ 3 / 4 := by
    have : √(2 : ℝ) < 3 / 2 := (sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  have h₀ : (0 : ℝ) ≤ π / 4 := by positivity
  have h₁ : π / 4 ≤ 3 * π / 4 := by linarith [pi_pos]
  have h₂ : 3 * π / 4 ≤ 2 * π := by linarith [pi_pos]
  have hLeft : ‖∫ θ in 0..π / 4, f θ‖ ≤ C * (π / 4) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π / 4)
      (f := f) (C := C) (by
        intro θ hθ
        rw [uIoc_of_le h₀] at hθ
        apply hnorm
        have hsin := sin_le_sin_of_le_of_le_pi_div_two (x := θ) (y := π / 4)
          (by linarith [hθ.1, pi_pos]) (by linarith [pi_pos]) hθ.2
        simpa [Real.sin_pi_div_four] using hsin.trans (show Real.sin (π / 4) ≤ 3 / 4 by
          simpa only [Real.sin_pi_div_four] using hsmall))
    simpa [abs_of_nonneg h₀] using h
  have hRight : ‖∫ θ in 3 * π / 4..2 * π, f θ‖ ≤ C * (2 * π - 3 * π / 4) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 3 * π / 4) (b := 2 * π)
      (f := f) (C := C) (by
        intro θ hθ
        rw [uIoc_of_le h₂] at hθ
        apply hnorm
        by_cases ht : θ ≤ π
        · have hsin := sin_le_sin_of_le_of_le_pi_div_two (x := π - θ) (y := π / 4)
            (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith [hθ.1])
          rw [Real.sin_pi_sub, Real.sin_pi_div_four] at hsin
          exact hsin.trans hsmall
        · have hsin := sin_nonneg_of_nonneg_of_le_pi (x := θ - π)
            (by linarith) (by linarith [hθ.2])
          rw [Real.sin_sub_pi] at hsin
          linarith)
    simpa only [abs_of_nonneg (sub_nonneg.mpr h₂)] using h
  have hsplit : circleIntegral F 0 r =
      (∫ θ in 0..π / 4, f θ) + (∫ θ in π / 4..3 * π / 4, f θ) +
        (∫ θ in 3 * π / 4..2 * π, f θ) := by
    have hfull : circleIntegral F 0 r = ∫ θ in 0..2 * π, f θ := by
      simp only [circleIntegral, smul_eq_mul, f, mul_comm]
    rw [hfull, intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  dsimp only
  rw [chord_eq_clockwise_arc hF hr, hsplit]
  change ‖-(∫ θ in π / 4..3 * π / 4, f θ) + _‖ ≤ _
  rw [show -(∫ θ in π / 4..3 * π / 4, f θ) +
      ((∫ θ in 0..π / 4, f θ) + (∫ θ in π / 4..3 * π / 4, f θ) +
      (∫ θ in 3 * π / 4..2 * π, f θ)) =
      (∫ θ in 0..π / 4, f θ) + (∫ θ in 3 * π / 4..2 * π, f θ) by abel]
  calc
    _ ≤ ‖∫ θ in 0..π / 4, f θ‖ + ‖∫ θ in 3 * π / 4..2 * π, f θ‖ := norm_add_le _ _
    _ ≤ C * (π / 4) + C * (2 * π - 3 * π / 4) := add_le_add hLeft hRight
    _ = C * (3 * π / 2) := by ring
    _ ≤ C * 6 := mul_le_mul_of_nonneg_left (by linarith [pi_lt_four]) (by unfold C; positivity)
    _ = _ := by unfold C; ring

end A000521

end ArcDeformation

section Contour

open Complex MatrixGroups ModularGroup ModularForm
open UpperHalfPlane hiding I

namespace A000521

/-- The analytic modular invariant as the quotient of two weight-12 forms. -/
private noncomputable def analyticJ (z : ℍ) : ℂ := E₄ z ^ 3 / ModularForm.discriminant z

theorem analyticJ_smul (g : SL(2, ℤ)) (z : ℍ) : analyticJ (g • z) = analyticJ z := by
  have hg : (g : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨g, rfl⟩
  have hE := SlashInvariantForm.slash_action_eqn'' E₄ hg z
  have hD := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hg z
  simp only [CuspForm.coe_discriminant] at hD
  have hdenom : UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z ≠ 0 := denom_ne_zero _ _
  have hΔ := ModularForm.discriminant_ne_zero z
  unfold analyticJ
  rw [sl_moeb, hE, hD]
  simp only [zpow_ofNat]
  field_simp

/-- Every modular translate has bounded height on the part of the coefficient
contour outside the interval `|x| < y`. -/
theorem im_smul_le_on_outer_arc (z : ℍ) (g : SL(2, ℤ))
    (horiz : |z.re| ≤ 1 / 2) (outside : z.im ≤ |z.re|) :
    (g • z).im ≤ 1 / (2 * z.im) := by
  have hy : 0 < z.im := z.im_pos
  have hyhalf : z.im ≤ 1 / 2 := outside.trans horiz
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  have norm_eq : Complex.normSq ((g 1 0) * z + (g 1 1)) =
      ((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ)) ^ 2 + ((g 1 0 : ℝ) * z.im) ^ 2 := by
    simp [Complex.normSq_apply, sq]
  have hd : 2 * z.im ^ 2 ≤ Complex.normSq ((g 1 0) * z + (g 1 1)) := by
    rw [norm_eq]
    rcases eq_or_ne (g 1 0) 0 with hc | hc
    · have hd : g 1 1 ≠ 0 := fun hd ↦ zero_ne_one <| by
        simpa only [Matrix.det_fin_two, hc, hd, mul_zero, mul_zero, sub_zero] using g.det_coe
      have hd' : (1 : ℝ) ≤ |(g 1 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hd
      have hs : (1 : ℝ) ≤ (g 1 1 : ℝ) ^ 2 := (one_le_sq_iff_one_le_abs _).mpr hd'
      simp [hc]
      nlinarith [mul_nonneg hy.le (show 0 ≤ 1 / 2 - z.im by linarith)]
    · by_cases hc1 : |g 1 0| = 1
      · have hc' : |(g 1 0 : ℝ)| = 1 := by exact_mod_cast hc1
        have hci : |(g 1 0 : ℝ) * z.im| = z.im := by rw [abs_mul, hc', abs_of_pos hy, one_mul]
        have hcx : |(g 1 0 : ℝ) * z.re| = |z.re| := by rw [abs_mul, hc', one_mul]
        have hreal : z.im ≤ |(g 1 0 : ℝ) * z.re + (g 1 1 : ℝ)| := by
          by_cases hd : g 1 1 = 0
          · simpa [hd, hcx] using outside
          · have hd' : (1 : ℝ) ≤ |(g 1 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hd
            have htri := abs_add_le ((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ)) (-(g 1 0 : ℝ) * z.re)
            rw [show ((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ)) + -(g 1 0 : ℝ) * z.re =
              (g 1 1 : ℝ) by ring, neg_mul, abs_neg, hcx] at htri
            linarith
        have hr := pow_le_pow_left₀ hy.le hreal 2
        rw [sq_abs] at hr
        have hcs := congrArg (fun t : ℝ => t ^ 2) hci
        simp only [sq_abs] at hcs
        nlinarith
      · have hc' : (2 : ℤ) ≤ |g 1 0| := by
          have := Int.one_le_abs hc
          omega
        have hc'' : (2 : ℝ) ≤ |(g 1 0 : ℝ)| := by exact_mod_cast hc'
        have hci : 2 * z.im ≤ |(g 1 0 : ℝ) * z.im| := by
          rw [abs_mul, abs_of_pos hy]
          exact mul_le_mul_of_nonneg_right hc'' hy.le
        have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * z.im) hci 2
        rw [sq_abs] at hs
        nlinarith [sq_nonneg ((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ))]
  have hdpos : 0 < Complex.normSq ((g 1 0) * z + (g 1 1)) := by
    exact lt_of_lt_of_le (by positivity : 0 < 2 * z.im ^ 2) hd
  rw [div_le_div_iff₀ hdpos (by positivity)]
  nlinarith

/-- Modular inversion maps the central part to height at least `1 / (2*y)`. -/
theorem im_inversion_ge_on_inner_arc (z : ℍ) (inside : |z.re| ≤ z.im) :
    1 / (2 * z.im) ≤ (ModularGroup.S • z).im := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_S]
  have hsq := pow_le_pow_left₀ (abs_nonneg z.re) inside 2
  rw [sq_abs] at hsq
  rw [div_le_div_iff₀ (by positivity) z.normSq_pos]
  simp only [Complex.normSq_apply, coe_re, coe_im]
  nlinarith

/-- A polar bound on the fundamental domain bounds `j` on the outer arc. -/
theorem norm_analyticJ_outer {C : ℝ}
    (hpolar : ∀ w ∈ ModularGroup.fd,
      ‖analyticJ w - Complex.exp (-2 * (Real.pi : ℂ) * I * w)‖ ≤ C)
    (z : ℍ) (horiz : |z.re| ≤ 1 / 2) (outside : z.im ≤ |z.re|) :
    ‖analyticJ z‖ ≤ C + Real.exp (Real.pi / z.im) := by
  obtain ⟨g, hg⟩ := exists_smul_mem_fd z
  let w : ℍ := g • z
  let pole := Complex.exp (-2 * (Real.pi : ℂ) * I * w)
  have hp := hpolar w hg
  have hnorm : ‖pole‖ ≤ Real.exp (Real.pi / z.im) := by
    dsimp only [pole]
    rw [Complex.norm_exp]
    have he : (-2 * (Real.pi : ℂ) * I * w).re = 2 * Real.pi * w.im := by
      simp [mul_re, mul_im]
    rw [he, Real.exp_le_exp]
    calc
      2 * Real.pi * w.im ≤ 2 * Real.pi * (1 / (2 * z.im)) :=
        mul_le_mul_of_nonneg_left (im_smul_le_on_outer_arc z g horiz outside) (by positivity)
      _ = Real.pi / z.im := by
        have hz : z.im ≠ 0 := ne_of_gt z.im_pos
        field_simp
  rw [← analyticJ_smul g z]
  calc
    ‖analyticJ w‖ = ‖(analyticJ w - pole) + pole‖ := by rw [sub_add_cancel]
    _ ≤ ‖analyticJ w - pole‖ + ‖pole‖ := norm_add_le _ _
    _ ≤ C + Real.exp (Real.pi / z.im) := add_le_add hp hnorm

/-- The exponent of the polar approximation on either vertical side of the square. -/
theorem vertical_side_bound {y t : ℝ} (hy : 0 < y) (ht : t ≤ y) :
    t / (y ^ 2 + t ^ 2) + t / y ^ 2 ≤ 3 / (2 * y) := by
  have h₁ : t / (y ^ 2 + t ^ 2) ≤ 1 / (2 * y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (t - y)]
  have h₂ : t / y ^ 2 ≤ 1 / y := by
    rw [div_le_div_iff₀ (by positivity) hy]
    nlinarith [mul_le_mul_of_nonneg_right ht hy.le]
  calc
    _ ≤ 1 / (2 * y) + 1 / y := add_le_add h₁ h₂
    _ = 3 / (2 * y) := by ring

/-- The polar approximation becomes a real exponential on the radius `r`
circle when the coefficient index is `r⁻²`. -/
theorem polarIntegrand_circle {r θ : ℝ} (hr : r ≠ 0) :
    let z := circleMap 0 r θ
    Complex.exp (2 * (Real.pi : ℂ) * I / z - 2 * (Real.pi : ℂ) * I * (r : ℂ)⁻¹ ^ 2 * z) =
      (Real.exp (4 * Real.pi / r * Real.sin θ) : ℂ) := by
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  dsimp only
  rw [circleMap_zero, Complex.ofReal_exp]
  congr 1
  rw [div_eq_mul_inv, mul_inv_rev, ← Complex.exp_neg, ← neg_mul]
  rw [← Complex.ofReal_neg]
  rw [Complex.exp_ofReal_mul_I (-θ), Complex.exp_ofReal_mul_I θ,
    Real.cos_neg, Real.sin_neg]
  simp only [ofReal_neg, ofReal_mul, ofReal_div, ofReal_ofNat]
  field_simp
  ring_nf
  simp [I_sq]

end A000521

end Contour

section Coefficients

open Filter Topology
open scoped Manifold

namespace A000521

private noncomputable def denominatorPrefix (N : ℕ) : Polynomial ℂ :=
  ∏ k ∈ Finset.range N, (1 - Polynomial.X ^ (k + 1)) ^ 24

private noncomputable def analyticDenominator (q : ℂ) : ℂ :=
  ∏' k : ℕ, (1 - q ^ (k + 1)) ^ 24

private theorem denominatorPrefix_eval (N : ℕ) (q : ℂ) :
    (denominatorPrefix N).eval q = ∏ k ∈ Finset.range N, (1 - q ^ (k + 1)) ^ 24 := by
  simp [denominatorPrefix, Polynomial.eval_prod]

private theorem denominatorPrefix_tendsto :
    TendstoLocallyUniformlyOn (fun N q ↦ (denominatorPrefix N).eval q)
      analyticDenominator atTop (Metric.ball 0 1) := by
  have h := ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  have hprod := h.tendstoLocallyUniformlyOn_finsetRange
  have hc := ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have hpow (k : ℕ) : TendstoLocallyUniformlyOn
      (fun (N : ℕ) (q : ℂ) ↦ (∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) ^ k)
      (fun q ↦ (∏' i : ℕ, (1 - q ^ (i + 1) : ℂ)) ^ k) atTop (Metric.ball 0 1) := by
    induction k with
    | zero =>
      have hcst : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa using (hcst.tendstoUniformlyOn_const (Metric.ball (0 : ℂ) 1)).tendstoLocallyUniformlyOn
    | succ k ih =>
      simpa only [pow_succ, Pi.mul_def] using ih.mul₀ hprod (hc.pow k) hc
  refine ((hpow 24).congr_right ?_).congr ?_
  · intro q hq
    exact ((ModularForm.multipliable_one_sub_pow (by simpa using hq)).tprod_pow 24).symm
  · intro N q hq
    simp [denominatorPrefix_eval, Finset.prod_pow]

private theorem iteratedDeriv_eval (p : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun q ↦ p.eval q) = fun q ↦ (Polynomial.derivative^[n] p).eval q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext q
    exact Polynomial.deriv _

private theorem iteratedDeriv_denominatorPrefix_tendsto (n : ℕ) :
    TendstoLocallyUniformlyOn (fun N ↦ iteratedDeriv n (fun q ↦ (denominatorPrefix N).eval q))
      (iteratedDeriv n analyticDenominator) atTop (Metric.ball 0 1) := by
  induction n with
  | zero => simpa using denominatorPrefix_tendsto
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    refine ih.deriv ?_ Metric.isOpen_ball
    filter_upwards with N
    rw [iteratedDeriv_eval]
    intro q _
    have h := Polynomial.hasDerivAt (Polynomial.derivative^[n] (denominatorPrefix N)) q
    exact h.differentiableAt.differentiableWithinAt

private theorem denominatorPrefix_coeff_one_more {N n : ℕ} (h : n ≤ N) :
    (denominatorPrefix (N + 1)).coeff n = (denominatorPrefix N).coeff n := by
  let p : PowerSeries ℂ := denominatorPrefix N
  let x : PowerSeries ℂ := PowerSeries.X ^ (N + 1)
  have hdiv : x ∣ (1 - x) ^ 24 - 1 := by
    simpa using sub_dvd_pow_sub_pow (1 - x) 1 24
  obtain ⟨g, hg⟩ := hdiv
  have he : (1 - x) ^ 24 = 1 + x * g := by linear_combination hg
  rw [← Polynomial.coeff_coe, ← Polynomial.coeff_coe]
  change PowerSeries.coeff n (((denominatorPrefix (N + 1) : Polynomial ℂ) : PowerSeries ℂ)) =
    PowerSeries.coeff n p
  have hp : ((denominatorPrefix (N + 1) : Polynomial ℂ) : PowerSeries ℂ) = p * (1 - x) ^ 24 := by
    simp [denominatorPrefix, Finset.prod_range_succ, p, x]
  rw [hp, he, mul_add, mul_one, map_add, mul_left_comm p x g]
  simp [x, PowerSeries.coeff_X_pow_mul', show ¬ N + 1 ≤ n by omega]

private theorem denominatorPrefix_coeff_stable {N n : ℕ} (h : n ≤ N) :
    (denominatorPrefix N).coeff n = (denominatorPrefix n).coeff n := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N h ih => exact (denominatorPrefix_coeff_one_more h).trans ih

private theorem denominatorPrefix_coeff_eq (n : ℕ) : (denominatorPrefix n).coeff n =
    ((PowerSeries.coeff n OMA.S_oeis_a000521.D : ℤ) : ℂ) := by
  change _ = (Int.castRingHom ℂ) (PowerSeries.coeff n OMA.S_oeis_a000521.D)
  rw [OMA.S_oeis_a000521.D, PowerSeries.coeff_mk, ← PowerSeries.coeff_map]
  rw [map_prod]
  rw [← Polynomial.coeff_coe, ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp [denominatorPrefix, Polynomial.coeToPowerSeries.ringHom_apply, map_prod]

/-- The formal integer denominator of `q*j` gives the Taylor coefficients of
the convergent analytic denominator. -/
theorem analyticDenominator_iteratedDeriv_zero (n : ℕ) :
    iteratedDeriv n analyticDenominator 0 =
      (n.factorial : ℂ) * ((PowerSeries.coeff n OMA.S_oeis_a000521.D : ℤ) : ℂ) := by
  have ht := (iteratedDeriv_denominatorPrefix_tendsto n).tendsto_at
    (Metric.mem_ball_self (show (0 : ℝ) < 1 by norm_num))
  have hs : (fun N ↦ iteratedDeriv n (fun q ↦ (denominatorPrefix N).eval q) 0) =ᶠ[atTop]
      (fun _ ↦ (n.factorial : ℂ) * ((PowerSeries.coeff n OMA.S_oeis_a000521.D : ℤ) : ℂ)) := by
    filter_upwards [eventually_ge_atTop n] with N hN
    rw [iteratedDeriv_eval]
    dsimp only
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
    simp [denominatorPrefix_coeff_stable hN, denominatorPrefix_coeff_eq, Nat.descFactorial_self]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hs.symm)

open UpperHalfPlane ModularForm MatrixGroups

private noncomputable def taylorAtZero (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

private theorem taylorAtZero_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) : taylorAtZero (f * g) = taylorAtZero f * taylorAtZero g := by
  ext n
  simp only [taylorAtZero, PowerSeries.coeff_mk, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.mul_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.cast_choose ℂ hi']
  have h₀ : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h₁ : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h₂ : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

private theorem taylorAtZero_denominator : taylorAtZero analyticDenominator =
    PowerSeries.map (Int.castRingHom ℂ) OMA.S_oeis_a000521.D := by
  ext n
  rw [taylorAtZero, PowerSeries.coeff_mk, PowerSeries.coeff_map,
    analyticDenominator_iteratedDeriv_zero]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  rfl

private theorem taylorAtZero_E4 : taylorAtZero (cuspFunction 1 E₄) =
    PowerSeries.map (Int.castRingHom ℂ) OMA.S_oeis_a000521.E4 := by
  change qExpansion 1 E₄ = _
  ext n
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨2, rfl⟩, PowerSeries.coeff_map,
    OMA.S_oeis_a000521.E4, PowerSeries.coeff_mk]
  by_cases hn : n = 0 <;> simp [hn]
  norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]

private theorem analyticDenominator_ne_zero {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) :
    analyticDenominator q ≠ 0 := by
  by_cases hq₀ : q = 0
  · simp [hq₀, analyticDenominator]
  · have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa [dist_zero_right] using hq) hq₀
    let z : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
    have hz : Function.Periodic.qParam 1 z = q := Function.Periodic.qParam_right_inv one_ne_zero hq₀
    have he := discriminant_eq_q_prod z
    change discriminant z = Function.Periodic.qParam 1 z *
      analyticDenominator (Function.Periodic.qParam 1 z) at he
    rw [hz] at he
    exact fun h ↦ discriminant_ne_zero z (by simp [he, h])

/-- The holomorphic cusp function of `q*j`, with the pole at `q = 0` removed. -/
private noncomputable def analyticCuspQj (q : ℂ) : ℂ := cuspFunction 1 E₄ q ^ 3 / analyticDenominator q

private theorem differentiableOn_analyticCuspQj :
    DifferentiableOn ℂ analyticCuspQj (Metric.ball 0 1) := by
  have hE : DifferentiableOn ℂ (cuspFunction 1 E₄) (Metric.ball 0 1) := by
    intro q hq
    exact (ModularFormClass.differentiableAt_cuspFunction E₄ one_pos one_mem_strictPeriods_SL
      (by simpa using hq)).differentiableWithinAt
  exact (hE.fun_pow 3).div (differentiableOn_tprod_one_sub_pow_pow 24)
    (fun _ hq ↦ analyticDenominator_ne_zero hq)

private theorem formalQj_mul_D : OMA.S_oeis_a000521.qj * OMA.S_oeis_a000521.D =
    OMA.S_oeis_a000521.E4 ^ 3 := by
  have hD : PowerSeries.constantCoeff OMA.S_oeis_a000521.D = (↑(1 : ℤˣ) : ℤ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [OMA.S_oeis_a000521.D]
  rw [OMA.S_oeis_a000521.qj, mul_assoc, mul_comm (PowerSeries.invOfUnit _ _),
    PowerSeries.mul_invOfUnit _ _ hD, mul_one]

private theorem taylorAtZero_analyticCuspQj : taylorAtZero analyticCuspQj =
    PowerSeries.map (Int.castRingHom ℂ) OMA.S_oeis_a000521.qj := by
  have hmem : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ zero_lt_one
  have ha := differentiableOn_analyticCuspQj.analyticAt hmem
  have hd : AnalyticAt ℂ analyticDenominator 0 :=
    (differentiableOn_tprod_one_sub_pow_pow 24).analyticAt hmem
  have he := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hde : taylorAtZero analyticDenominator ≠ 0 := by
    intro h
    have h₀ := congrArg (PowerSeries.coeff 0) h
    simp [taylorAtZero, analyticDenominator] at h₀
  apply mul_right_cancel₀ hde
  rw [← taylorAtZero_mul ha hd]
  have hEq : analyticCuspQj * analyticDenominator =ᶠ[𝓝 0] fun q ↦ cuspFunction 1 E₄ q ^ 3 := by
    filter_upwards [hmem] with q hq
    exact div_mul_cancel₀ _ (analyticDenominator_ne_zero hq)
  have ht : taylorAtZero (analyticCuspQj * analyticDenominator) =
      taylorAtZero (fun q ↦ cuspFunction 1 E₄ q ^ 3) := by
    ext n
    simp [taylorAtZero, hEq.iteratedDeriv_eq n]
  rw [ht]
  have he₃ : taylorAtZero (fun q ↦ cuspFunction 1 E₄ q ^ 3) =
      taylorAtZero (cuspFunction 1 E₄) ^ 3 := by
    change taylorAtZero ((cuspFunction 1 E₄) ^ 3) = _
    rw [show (cuspFunction 1 E₄) ^ 3 = cuspFunction 1 E₄ * cuspFunction 1 E₄ * cuspFunction 1 E₄ by ring,
      taylorAtZero_mul (he.mul he) he, taylorAtZero_mul he he]
    ring
  rw [he₃, taylorAtZero_E4, taylorAtZero_denominator, ← map_mul, formalQj_mul_D, map_pow]

/-- The analytic Taylor coefficient at degree `n+1` is the integer in the
exact A000521 statement, mapped into the complex numbers. -/
theorem analyticCuspQj_coeff (n : ℕ) :
    ((n + 1).factorial : ℂ)⁻¹ * iteratedDeriv (n + 1) analyticCuspQj 0 =
      (OMA.S_oeis_a000521.a n : ℂ) := by
  simpa [taylorAtZero, OMA.S_oeis_a000521.a] using
    congrArg (PowerSeries.coeff (n + 1)) taylorAtZero_analyticCuspQj

open Complex Function
open UpperHalfPlane hiding I

private noncomputable def qjOnUpperHalfPlane (z : ℍ) : ℂ := analyticCuspQj ((Function.Periodic.qParam 1) z)

private theorem cuspFunction_pullback_eqOn {g : ℂ → ℂ} (hg : ContinuousAt g 0) :
    Set.EqOn (cuspFunction 1 (fun z : ℍ ↦ g ((Function.Periodic.qParam 1) z))) g (Metric.ball 0 1) := by
  let f : ℍ → ℂ := fun z ↦ g ((Function.Periodic.qParam 1) z)
  have hne {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) (hq₀ : q ≠ 0) :
      cuspFunction 1 f q = g q := by
    have hi := Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa [dist_zero_right] using hq) hq₀
    simp [cuspFunction, Periodic.cuspFunction_eq_of_nonzero 1 _ hq₀,
      ofComplex_apply_of_im_pos hi, f, Periodic.qParam_right_inv one_ne_zero hq₀]
  intro q hq
  by_cases hq₀ : q = 0
  · subst q
    change Periodic.cuspFunction 1 (f ∘ ofComplex) 0 = g 0
    rw [Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
    have hEq : cuspFunction 1 f =ᶠ[𝓝[≠] (0 : ℂ)] g := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq₀ hq
      exact hne hq hq₀
    exact ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq.symm).limUnder_eq
  · exact hne hq hq₀

private theorem qjOnUpperHalfPlane_eq (z : ℍ) :
    qjOnUpperHalfPlane z = (Function.Periodic.qParam 1) z * (E₄ z ^ 3 / discriminant z) := by
  unfold qjOnUpperHalfPlane analyticCuspQj
  rw [SlashInvariantFormClass.eq_cuspFunction E₄ z one_mem_strictPeriods_SL one_ne_zero]
  have hD := discriminant_eq_q_prod z
  change discriminant z = (Function.Periodic.qParam 1) z * analyticDenominator ((Function.Periodic.qParam 1) z) at hD
  rw [hD]
  field_simp [Periodic.qParam_ne_zero (h := 1) z]

private theorem qParam_one_periodic : Function.Periodic (Function.Periodic.qParam 1) (1 : ℂ) := by
  intro z
  simp only [Periodic.qParam, ofReal_one, div_one, mul_add, mul_one, exp_add,
    exp_two_pi_mul_I, mul_one]

private theorem qjOnUpperHalfPlane_periodic : Function.Periodic (qjOnUpperHalfPlane ∘ ofComplex) 1 := by
  intro z
  by_cases h : 0 < z.im
  · have hp : 0 < (z + (1 : ℂ)).im := by simpa using h
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos h, ofComplex_apply_of_im_pos hp,
      qjOnUpperHalfPlane]
    exact congrArg analyticCuspQj (qParam_one_periodic z)
  · have hp : (z + (1 : ℂ)).im ≤ 0 := by simpa using le_of_not_gt h
    simp [ofComplex_apply_of_im_nonpos (le_of_not_gt h), ofComplex_apply_of_im_nonpos hp]

private theorem qjOnUpperHalfPlane_differentiable : MDiff qjOnUpperHalfPlane := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hm : Set.MapsTo (Function.Periodic.qParam 1) {z : ℂ | 0 < z.im} (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    simpa [Metric.mem_ball, dist_zero_right] using Periodic.norm_qParam_lt_one one_pos hz
  apply (differentiableOn_analyticCuspQj.comp Periodic.differentiable_qParam.differentiableOn hm).congr
  intro z hz
  simp [qjOnUpperHalfPlane, ofComplex_apply_of_im_pos hz]

private theorem qjOnUpperHalfPlane_bounded : IsBoundedAtImInfty qjOnUpperHalfPlane := by
  have h := (differentiableOn_analyticCuspQj.differentiableAt
    (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).continuousAt
  exact (h.tendsto.comp (qParam_tendsto_atImInfty one_pos)).isBigO_one ℝ

private theorem qExpansion_qjOnUpperHalfPlane : qExpansion 1 qjOnUpperHalfPlane =
    PowerSeries.map (Int.castRingHom ℂ) OMA.S_oeis_a000521.qj := by
  rw [← taylorAtZero_analyticCuspQj]
  have h := (differentiableOn_analyticCuspQj.differentiableAt
    (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).continuousAt
  have he : cuspFunction 1 qjOnUpperHalfPlane =ᶠ[𝓝 0] analyticCuspQj :=
    (cuspFunction_pullback_eqOn h).eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
  ext n
  rw [qExpansion_coeff, taylorAtZero, PowerSeries.coeff_mk, he.iteratedDeriv_eq n]

private theorem qParam_pow_neg_exp (z : ℂ) (n : ℕ) :
    ((Function.Periodic.qParam 1) z ^ n)⁻¹ = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * n * z) := by
  simp only [Periodic.qParam, ofReal_one, div_one, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1
  ring

/-- The exact formal coefficient `a n` equals the ordinary horizontal Fourier
integral of the analytic modular invariant at every positive height. -/
theorem coefficient_eq_horizontal_integral (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (OMA.S_oeis_a000521.a n : ℂ) =
    ∫ u in (-1 / 2 : ℝ)..1 / 2,
      let z : ℍ := ⟨u + t * Complex.I, by simpa using ht⟩
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * n * z) * (E₄ z ^ 3 / discriminant z) := by
  have hi := qExpansion_coeff_eq_intervalIntegral one_pos qjOnUpperHalfPlane_periodic
    qjOnUpperHalfPlane_differentiable qjOnUpperHalfPlane_bounded (n + 1) ht
  rw [qExpansion_qjOnUpperHalfPlane, PowerSeries.coeff_map] at hi
  let f : ℝ → ℂ := fun u ↦
    ((Function.Periodic.qParam 1) (u + t * Complex.I) ^ (n + 1))⁻¹ * qjOnUpperHalfPlane ⟨u + t * Complex.I, by simpa using ht⟩
  have hf : Function.Periodic f 1 := by
    intro u
    have hshift : ((u + 1 : ℝ) : ℂ) + t * Complex.I = (u + t * Complex.I) + (1 : ℂ) := by
      push_cast
      ring
    have hqp := qParam_one_periodic ((u : ℂ) + t * Complex.I)
    dsimp [f, qjOnUpperHalfPlane]
    rw [hshift, hqp]
  calc
    _ = ∫ u in (0 : ℝ)..1, f u := by simpa [f, OMA.S_oeis_a000521.a] using hi
    _ = ∫ u in (-1 / 2 : ℝ)..1 / 2, f u := by
      convert hf.intervalIntegral_add_eq 0 (-1 / 2) using 2 <;> norm_num
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u hu
      let z : ℍ := ⟨u + t * Complex.I, by simpa using ht⟩
      change ((Function.Periodic.qParam 1) z ^ (n + 1))⁻¹ * qjOnUpperHalfPlane z =
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * n * z) * (E₄ z ^ 3 / discriminant z)
      rw [qjOnUpperHalfPlane_eq, ← qParam_pow_neg_exp (z : ℂ) n]
      field_simp [Periodic.qParam_ne_zero (h := 1) z, pow_succ]
      simp only [pow_succ]
      ring

private theorem prod_one_sub_pow_lower (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (N : ℕ) :
    1 - ∑ k ∈ Finset.range N, r ^ (k + 1) ≤ ∏ k ∈ Finset.range N, (1 - r ^ (k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h : 0 ≤ 1 - r ^ (N + 1) := sub_nonneg.mpr (pow_le_one₀ hr hr₁)
    apply le_trans _ (mul_le_mul_of_nonneg_right ih h)
    have hs : 0 ≤ ∑ k ∈ Finset.range N, r ^ (k + 1) := Finset.sum_nonneg fun _ _ ↦ by positivity
    nlinarith [mul_nonneg hs (pow_nonneg hr (N + 1))]

private theorem norm_analyticDenominator_lower {q : ℂ} (hq : ‖q‖ ≤ 1 / 200) :
    (175 / 199 : ℝ) ≤ ‖analyticDenominator q‖ := by
  let r : ℝ := 1 / 200
  have hq₁ : q ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hq.trans_lt (show (1 / 200 : ℝ) < 1 by norm_num)
  have hsum : Summable (fun k : ℕ ↦ r ^ (k + 1)) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one (show 0 ≤ r by norm_num [r])
      (show r < 1 by norm_num [r])).mul_right r
  have hsval : ∑' k : ℕ, r ^ (k + 1) = 1 / 199 := by
    simp only [pow_succ, tsum_mul_right]
    rw [tsum_geometric_of_lt_one (by norm_num [r]) (by norm_num [r])]
    norm_num [r]
  have hlimit := (denominatorPrefix_tendsto.tendsto_at hq₁).norm
  apply ge_of_tendsto hlimit
  filter_upwards with N
  have hsumN := (hsum.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity :
      ∀ i ∉ Finset.range N, 0 ≤ r ^ (i + 1))).trans_eq hsval
  have hprod : (198 / 199 : ℝ) ≤ ∏ k ∈ Finset.range N, (1 - r ^ (k + 1)) := by
    apply le_trans _ (prod_one_sub_pow_lower r (by norm_num [r]) (by norm_num [r]) N)
    linarith
  calc
    (175 / 199 : ℝ) ≤ (198 / 199 : ℝ) ^ 24 := by norm_num
    _ ≤ (∏ k ∈ Finset.range N, (1 - r ^ (k + 1))) ^ 24 :=
      pow_le_pow_left₀ (by norm_num) hprod _
    _ ≤ ‖(denominatorPrefix N).eval q‖ := by
      rw [denominatorPrefix_eval, norm_prod, ← Finset.prod_pow]
      apply Finset.prod_le_prod
      · intro k _
        exact pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num [r]) (by norm_num [r]))) _
      · intro k _
        rw [norm_pow]
        have h₁ : 1 - r ^ (k + 1) ≤ ‖(1 : ℂ) - q ^ (k + 1)‖ := calc
          _ ≤ 1 - ‖q‖ ^ (k + 1) := by gcongr
          _ ≤ _ := by simpa only [norm_one, norm_pow] using norm_sub_norm_le (1 : ℂ) (q ^ (k + 1))
        exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (by norm_num [r]) (by norm_num [r]))) h₁ _

private theorem fourth_power_le_sixteen (k : ℕ) : (k + 1 : ℕ) ^ 4 ≤ 16 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    calc
      (k + 1 + 1) ^ 4 ≤ (2 * (k + 1)) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ = 16 * (k + 1) ^ 4 := by ring
      _ ≤ 16 ^ (k + 1) := by simpa [pow_succ, mul_comm] using Nat.mul_le_mul_left 16 ih

private theorem norm_cuspE4_le {q : ℂ} (hq : ‖q‖ ≤ 1 / 200) : ‖cuspFunction 1 E₄ q‖ ≤ 53 / 23 := by
  have hq₁ : ‖q‖ < 1 := hq.trans_lt (by norm_num)
  have hs := hasSum_qExpansion_of_norm_lt one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
    (ModularFormClass.holo E₄) (ModularFormClass.bdd_at_infty E₄) hq₁
  let c (n : ℕ) : ℂ := (qExpansion 1 E₄).coeff n • q ^ n
  have hc0 : c 0 = 1 := by
    simp [c, EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩]
  have hshift : HasSum (fun k : ℕ ↦ c (k + 1)) (cuspFunction 1 E₄ q - 1) := by
    simpa [c, hc0, Finset.sum_range_one, EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩]
      using (hasSum_nat_add_iff' 1).mpr (show HasSum c (cuspFunction 1 E₄ q) from hs)
  have hmajor (k : ℕ) : ‖c (k + 1)‖ ≤ (240 / 200 : ℝ) * (16 / 200) ^ k := by
    have hcoeff : (qExpansion 1 E₄).coeff (k + 1) =
        (240 : ℂ) * (ArithmeticFunction.sigma 3 (k + 1) : ℂ) := by
      rw [EisensteinSeries.E_qExpansion_coeff _ ⟨2, rfl⟩]
      norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]
    have hsig : (ArithmeticFunction.sigma 3 (k + 1) : ℝ) ≤ (16 : ℝ) ^ k := by
      exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ 3 (k + 1)).trans (fourth_power_le_sixteen k)
    change ‖(qExpansion 1 E₄).coeff (k + 1) • q ^ (k + 1)‖ ≤ _
    rw [smul_eq_mul, hcoeff, norm_mul, norm_mul, norm_pow, norm_natCast, norm_ofNat]
    calc
      _ ≤ 240 * (16 : ℝ) ^ k * (1 / 200 : ℝ) ^ (k + 1) := by gcongr
      _ = _ := by simp only [pow_succ, div_pow, one_pow]; ring
  have hgeom : Summable (fun k : ℕ ↦ (240 / 200 : ℝ) * (16 / 200) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnorm := Summable.of_nonneg_of_le (fun k ↦ norm_nonneg (c (k + 1))) hmajor hgeom
  have htail : ‖cuspFunction 1 E₄ q - 1‖ ≤ 30 / 23 := calc
    _ = ‖∑' k : ℕ, c (k + 1)‖ := by rw [hshift.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖c (k + 1)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, (240 / 200 : ℝ) * (16 / 200) ^ k := hnorm.tsum_le_tsum hmajor hgeom
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
  calc
    _ = ‖(cuspFunction 1 E₄ q - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖cuspFunction 1 E₄ q - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; linarith

private theorem analyticCuspQj_zero : analyticCuspQj 0 = 1 := by
  have h := EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩
  rw [qExpansion_coeff] at h
  have hE : cuspFunction 1 E₄ 0 = 1 := by simpa using h
  simp [analyticCuspQj, hE, analyticDenominator]

/-- On the small cusp disk, the regular part of ``j`` is uniformly bounded. -/
theorem analyticCuspQj_pole_error {q : ℂ} (hq : ‖q‖ < 1 / 200) :
    ‖analyticCuspQj q - 1‖ ≤ 3000 * ‖q‖ := by
  have hmaps : Set.MapsTo analyticCuspQj (Metric.ball 0 (1 / 200))
      (Metric.closedBall (analyticCuspQj 0) 15) := by
    intro w hw
    have hw' : ‖w‖ ≤ 1 / 200 := (show ‖w‖ < 1 / 200 by simpa [Metric.mem_ball, dist_zero_right] using hw).le
    rw [Metric.mem_closedBall, dist_eq_norm, analyticCuspQj_zero]
    have hqj : ‖analyticCuspQj w‖ ≤ 14 := by
      rw [analyticCuspQj, norm_div, norm_pow]
      have hd := norm_analyticDenominator_lower hw'
      have he := norm_cuspE4_le hw'
      apply (div_le_iff₀ (by linarith)).mpr
      have hp := pow_le_pow_left₀ (norm_nonneg _) he 3
      linarith
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hd := differentiableOn_analyticCuspQj.mono
    (Metric.ball_subset_ball (show (1 / 200 : ℝ) ≤ 1 by norm_num))
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps
    (show q ∈ Metric.ball (0 : ℂ) (1 / 200) by simpa [Metric.mem_ball, dist_zero_right] using hq)
  norm_num [analyticCuspQj_zero, dist_eq_norm] at h ⊢
  exact h

/-- On the small cusp disk, the analytic invariant differs from its polar
term by at most 3000. -/
theorem analyticJ_pole_error (z : ℍ) (hz : ‖(Function.Periodic.qParam 1) z‖ < 1 / 200) :
    ‖E₄ z ^ 3 / discriminant z - Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z)‖ ≤ 3000 := by
  have hn := Periodic.qParam_ne_zero (h := 1) z
  have hj := qjOnUpperHalfPlane_eq z
  change analyticCuspQj ((Function.Periodic.qParam 1) z) = (Function.Periodic.qParam 1) z * (E₄ z ^ 3 / discriminant z) at hj
  have hp : ((Function.Periodic.qParam 1) z)⁻¹ = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z) := by
    simpa using qParam_pow_neg_exp (z : ℂ) 1
  rw [← hp, show E₄ z ^ 3 / discriminant z - ((Function.Periodic.qParam 1) z)⁻¹ =
    (analyticCuspQj ((Function.Periodic.qParam 1) z) - 1) / (Function.Periodic.qParam 1) z by rw [hj]; field_simp [hn], norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr (analyticCuspQj_pole_error hz)

end A000521

end Coefficients

section AngularIntegral

/-!
# Evaluation of the angular integral in the coefficient contour

Integration by parts and the substitution `u = x * (1 - cos θ)` convert the
real angular integral into the normalized Laplace integral.
-/

open Real Set MeasureTheory
open scoped Interval

namespace A000521

theorem angular_integral_parts (x : ℝ) :
    (∫ θ in 0..π, exp (x * cos θ) * cos θ) =
      ∫ θ in 0..π, x * exp (x * cos θ) * sin θ ^ 2 := by
  have hderiv (θ : ℝ) : HasDerivAt (fun θ ↦ exp (x * cos θ))
      (exp (x * cos θ) * (x * -sin θ)) θ :=
    ((hasDerivAt_cos θ).const_mul x).exp
  have hcont : Continuous (fun θ ↦ exp (x * cos θ)) := by fun_prop
  have hcont' : Continuous (fun θ ↦ exp (x * cos θ) * (x * -sin θ)) := by fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := π) (u := fun θ ↦ exp (x * cos θ)) (v := sin)
    hcont.continuousOn continuous_sin.continuousOn
    (fun θ _ ↦ hderiv θ) (fun θ _ ↦ hasDerivAt_sin θ)
    (hcont'.intervalIntegrable _ _) (continuous_cos.intervalIntegrable _ _)
  rw [h, sin_pi, sin_zero, mul_zero, mul_zero, sub_self, zero_sub,
    ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr (fun θ _ ↦ by ring)

theorem angular_integral_laplace {x : ℝ} (hx : 0 < x) :
    (∫ θ in 0..π, exp (x * cos θ) * cos θ) =
      exp x * √(2 / x) * (√π / 2) * normalizedBessel x := by
  let u (θ : ℝ) := x * (1 - cos θ)
  let g (v : ℝ) := exp (-v) * √v * √(1 - v / (2 * x))
  have hgin : Continuous g := by unfold g; fun_prop
  have hu' : Continuous (fun θ ↦ x * sin θ) := by fun_prop
  have hud (θ : ℝ) : HasDerivAt u (x * sin θ) θ := by
    simpa [u] using (((hasDerivAt_cos θ).const_sub 1).const_mul x)
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π)
    (f := u) (f' := fun θ ↦ x * sin θ) (g := g)
    (fun θ _ ↦ hud θ) hu'.continuousOn hgin
  have hends₀ : u 0 = 0 := by simp [u]
  have hends₁ : u π = 2 * x := by simp [u]; ring
  rw [hends₀, hends₁] at hsub
  have hginf : (∫ v in 0..2 * x, g v) = ∫ v in Ioi 0, g v := by
    rw [intervalIntegral.integral_of_le (show 0 ≤ 2 * x by positivity)]
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro v hv
    have hv' : 2 * x < v := by
      rcases hv with ⟨hv₀, hv₁⟩
      exact lt_of_not_ge (fun h ↦ hv₁ ⟨hv₀, h⟩)
    have hvdiv : 1 ≤ v / (2 * x) :=
      (le_div_iff₀ (show 0 < 2 * x by positivity)).2 (by simpa using hv'.le)
    unfold g
    rw [sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hvdiv), mul_zero]
  have hpoint (θ : ℝ) (hθ : θ ∈ [[0, π]]) :
      x * exp (x * cos θ) * sin θ ^ 2 =
        (exp x * √(2 / x)) * ((g ∘ u) θ * (x * sin θ)) := by
    rw [uIcc_of_le pi_pos.le] at hθ
    have hsin : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hu : 0 ≤ u θ := mul_nonneg hx.le (sub_nonneg.mpr (cos_le_one θ))
    have hroot : √(2 / x) * √(u θ) * √(1 - u θ / (2 * x)) = sin θ := by
      rw [← sqrt_mul (show 0 ≤ 2 / x by positivity),
        ← sqrt_mul (show 0 ≤ 2 / x * u θ by positivity)]
      have hin : 2 / x * u θ * (1 - u θ / (2 * x)) = sin θ ^ 2 := by
        unfold u
        field_simp
        linear_combination -sin_sq_add_cos_sq θ
      rw [hin, sqrt_sq hsin]
    have hex : exp x * exp (-(u θ)) = exp (x * cos θ) := by
      rw [← exp_add]
      congr 1
      unfold u
      ring
    change _ = exp x * √(2 / x) * ((exp (-(u θ)) * √(u θ) * √(1 - u θ / (2 * x))) * (x * sin θ))
    calc
      _ = (exp x * exp (-(u θ))) * (√(2 / x) * √(u θ) * √(1 - u θ / (2 * x))) *
          (x * sin θ) := by rw [hex, hroot]; ring
      _ = _ := by ring
  have hGamma : Gamma (3 / 2 : ℝ) = √π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  have hGamma' : Gamma (3 / 2 : ℝ) ≠ 0 := (Gamma_pos_of_pos (by norm_num)).ne'
  have hnorm : (∫ v in Ioi 0, g v) = (√π / 2) * normalizedBessel x := by
    rw [← hGamma]
    change (∫ v in Ioi 0, g v) = Gamma (3 / 2) * ((∫ v in Ioi 0, g v) / Gamma (3 / 2))
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hGamma']
  rw [angular_integral_parts]
  rw [intervalIntegral.integral_congr hpoint, intervalIntegral.integral_const_mul, hsub, hginf, hnorm]
  ring

private theorem integral_exp_sin_mul_cos (x : ℝ) :
    (∫ θ in 0..2 * π, exp (x * sin θ) * cos θ) = 0 := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 2 * π)
    (f := sin) (f' := cos) (g := fun t ↦ exp (x * t))
    (fun θ _ ↦ hasDerivAt_sin θ) continuous_cos.continuousOn (by fun_prop)
  simpa [Function.comp_def, sin_zero, sin_two_pi] using h

private theorem integral_exp_sin_mul_sin (x : ℝ) :
    (∫ θ in 0..2 * π, exp (x * sin θ) * sin θ) =
      2 * ∫ θ in 0..π, exp (x * cos θ) * cos θ := by
  let f (θ : ℝ) := exp (x * cos θ) * cos θ
  have hperiod : Function.Periodic f (2 * π) := by intro θ; simp [f, cos_add_two_pi]
  have hc : Continuous f := by unfold f; fun_prop
  have hshift := intervalIntegral.integral_comp_sub_right f (a := 0) (b := 2 * π) (π / 2)
  have hreplace (θ : ℝ) : exp (x * sin θ) * sin θ = f (θ - π / 2) := by
    simp [f, cos_sub, cos_pi_div_two, sin_pi_div_two]
  have hrefl : (∫ θ in -π..0, f θ) = ∫ θ in 0..π, f θ := by
    simpa [f, cos_neg] using (intervalIntegral.integral_comp_neg f (a := 0) (b := π)).symm
  calc
    _ = ∫ θ in -(π / 2)..2 * π - π / 2, f θ := by
      simpa only [hreplace, zero_sub] using hshift
    _ = ∫ θ in -π..π, f θ := by
      have hmove := hperiod.intervalIntegral_add_eq (-(π / 2)) (-π)
      rwa [show -(π / 2) + 2 * π = 2 * π - π / 2 by ring,
        show -π + 2 * π = π by ring] at hmove
    _ = (∫ θ in -π..0, f θ) + ∫ θ in 0..π, f θ :=
      (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)).symm
    _ = _ := by rw [hrefl, two_mul]

/-- Clockwise full-circle integral for a function with the real polar value of the main term. -/
theorem polar_circle_integral {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ}
    (hF : ∀ θ : ℝ, F (circleMap 0 r θ) = (exp (4 * π / r * sin θ) : ℂ)) :
    -circleIntegral F 0 r =
      ((r * √(r / 2) * exp (4 * π / r) * normalizedBessel (4 * π / r) : ℝ) : ℂ) := by
  let x : ℝ := 4 * π / r
  have hx : 0 < x := by unfold x; positivity
  let s (θ : ℝ) := exp (x * sin θ) * sin θ
  let c (θ : ℝ) := exp (x * sin θ) * cos θ
  have hs : Continuous s := by unfold s; fun_prop
  have hc : Continuous c := by unfold c; fun_prop
  have his : IntervalIntegrable (fun θ ↦ (r : ℂ) * (s θ : ℂ)) volume 0 (2 * π) :=
    (Complex.continuous_ofReal.comp hs).const_mul _ |>.intervalIntegrable _ _
  have hic : IntervalIntegrable (fun θ ↦ (-(r : ℂ) * Complex.I) * (c θ : ℂ)) volume 0 (2 * π) :=
    (Complex.continuous_ofReal.comp hc).const_mul _ |>.intervalIntegrable _ _
  have hpoint (θ : ℝ) :
      -(deriv (circleMap 0 r) θ • F (circleMap 0 r θ)) =
        (r : ℂ) * (s θ : ℂ) + (-(r : ℂ) * Complex.I) * (c θ : ℂ) := by
    rw [deriv_circleMap, hF, circleMap_zero, Complex.exp_ofReal_mul_I]
    simp only [smul_eq_mul, s, c, Complex.ofReal_mul]
    change -((r : ℂ) * ((cos θ : ℂ) + (sin θ : ℂ) * Complex.I) * Complex.I *
      (exp (x * sin θ) : ℂ)) = _
    ring_nf
    simp [Complex.I_sq]
  rw [circleIntegral, ← intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_congr (fun θ _ ↦ hpoint θ), intervalIntegral.integral_add his hic,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  change (r : ℂ) * (↑(∫ θ in 0..2 * π, exp (x * sin θ) * sin θ)) +
    (-(r : ℂ) * Complex.I) * (↑(∫ θ in 0..2 * π, exp (x * sin θ) * cos θ)) = _
  rw [integral_exp_sin_mul_cos, integral_exp_sin_mul_sin, angular_integral_laplace hx]
  have hscale : √(2 / x) * √π = √(r / 2) := by
    rw [← sqrt_mul (show 0 ≤ 2 / x by positivity)]
    congr 1
    unfold x
    field_simp
    norm_num
  simp only [Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_mul]
  congr 1
  calc
    _ = r * (√(2 / x) * √π) * exp x * normalizedBessel x := by ring
    _ = _ := by rw [hscale]

/-- The radius `1 / √n` gives the normalization used in the ratio proof. -/
theorem polar_circle_integral_index {n : ℝ} (hn : 0 < n) {F : ℂ → ℂ}
    (hF : ∀ θ : ℝ, F (circleMap 0 (√n)⁻¹ θ) = (exp (4 * π * √n * sin θ) : ℂ)) :
    -circleIntegral F 0 (√n)⁻¹ =
      ((exp (4 * π * √n - (3 / 4) * log n - log 2 / 2) *
        normalizedBessel (4 * π * √n) : ℝ) : ℂ) := by
  let r := (√n)⁻¹
  have hr : 0 < r := inv_pos.mpr (sqrt_pos.mpr hn)
  have hs : 0 < √n := sqrt_pos.mpr hn
  have hab : 4 * π / r = 4 * π * √n := by simp [r, div_inv_eq_mul]
  have hscale : r * √(r / 2) * exp (4 * π * √n) =
      exp (4 * π * √n - (3 / 4) * log n - log 2 / 2) := by
    apply log_injOn_pos (show 0 < r * √(r / 2) * exp (4 * π * √n) by positivity)
      (exp_pos _)
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_sqrt (by positivity), log_div (by positivity) (by norm_num), log_exp, log_exp]
    dsimp [r]
    rw [log_inv, log_sqrt hn.le]
    ring
  have hp := polar_circle_integral hr (fun θ ↦ by rw [hab]; exact hF θ)
  rw [hab, hscale] at hp
  exact hp

end A000521

end AngularIntegral

section CircleReduction

/-!
# A000521 strict ratio reduction to a coefficient contour bound

Finite coefficient certification and the logarithmic gap argument adapt
UlteriorAI's reduction R1 (Left to Solve PR #117438). The contour hypothesis
on the defining coefficients is the remaining analytic input.
-/

namespace A000521

open OMA.S_oeis_a000521 Real

section InitialCoefficients

open PowerSeries

private def get (v : Array ℤ) (n : ℕ) : ℤ := v[n]?.getD 0

private theorem get_ofFn {N n : ℕ} (f : Fin N → ℤ) (h : n < N) :
    get (Array.ofFn f) n = f ⟨n, h⟩ := by
  simp [get, h]

private def shift (N k : ℕ) (v : Array ℤ) : Array ℤ :=
  Array.ofFn fun i : Fin N => get v i - if k ≤ i.val then get v (i.val - k) else 0

private theorem shift_spec {N k : ℕ} {v : Array ℤ} {f : PowerSeries ℤ}
    (h : ∀ n < N, get v n = coeff n f) {n : ℕ} (hn : n < N) :
    get (shift N k v) n = coeff n (f * (1 - X ^ k)) := by
  rw [shift, get_ofFn _ hn, mul_sub, mul_one, map_sub, coeff_mul_X_pow', h n hn]
  split_ifs with hh
  · rw [h (n - k) (by omega)]
  · rfl

private def shifts (N k : ℕ) : ℕ → Array ℤ → Array ℤ
  | 0, v => v
  | j+1, v => shift N k (shifts N k j v)

private theorem shifts_spec {N k : ℕ} {v : Array ℤ} {f : PowerSeries ℤ}
    (h : ∀ n < N, get v n = coeff n f) (j n : ℕ) (hn : n < N) :
    get (shifts N k j v) n = coeff n (f * (1 - X ^ k)^j) := by
  induction j generalizing n with
  | zero => simpa [shifts] using h n hn
  | succ j ih =>
    rw [shifts, pow_succ, ← mul_assoc]
    exact shift_spec ih hn

private def eulerTable (N : ℕ) : ℕ → Array ℤ
  | 0 => Array.ofFn fun i : Fin N => if i.val = 0 then 1 else 0
  | k+1 => shifts N (k+1) 24 (eulerTable N k)

private theorem euler_spec {N n : ℕ} (h : n < N) (k : ℕ) :
    get (eulerTable N k) n =
      coeff n (∏ i ∈ Finset.range k, (1 - X ^ (i+1) : PowerSeries ℤ)^24) := by
  induction k generalizing n with
  | zero => simp [eulerTable, get_ofFn _ h, coeff_one]
  | succ k ih =>
    rw [eulerTable, Finset.prod_range_succ]
    exact shifts_spec (fun j hj => ih hj) 24 n h

private def den (N n : ℕ) : ℤ := get (eulerTable N N) n

private theorem stable {N n : ℕ} (hn : n < N) (k : ℕ) (hk : n ≤ k) :
    get (eulerTable N k) n = get (eulerTable N n) n := by
  induction k with
  | zero =>
    have : n = 0 := by omega
    subst n
    rfl
  | succ k ih =>
    by_cases h : n = k + 1
    · subst n
      rfl
    have hskip (j : ℕ) :
        get (shifts N (k+1) j (eulerTable N k)) n = get (eulerTable N k) n := by
      induction j with
      | zero => rfl
      | succ j hj =>
        rw [shifts, shift, get_ofFn _ hn, if_neg (show ¬ k+1 ≤ n by omega), sub_zero, hj]
    rw [eulerTable, hskip, ih (by omega)]

private theorem den_spec {N n : ℕ} (h : n < N) : den N n = coeff n D := by
  rw [den, stable h N (by omega)]
  simpa [D] using euler_spec h n

private def conv (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), f i * g (n-i)

private theorem conv_spec (f g : PowerSeries ℤ) (n : ℕ) :
    conv (fun i => coeff i f) (fun i => coeff i g) n = coeff n (f*g) := by
  rw [conv, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private def eisenstein (n : ℕ) : ℤ :=
  if n = 0 then 1 else 240 * (∑ d ∈ n.divisors, d^3 : ℕ)

private theorem eisenstein_spec (n : ℕ) : eisenstein n = coeff n E4 := by
  simp [eisenstein, E4, ArithmeticFunction.sigma_apply]

private theorem coefficient_identity (n : ℕ) :
    conv (fun i => coeff i qj) (fun i => coeff i D) n =
      conv (conv eisenstein eisenstein) eisenstein n := by
  have h0 : constantCoeff D = (↑(1 : ℤˣ) : ℤ) := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [D]
  have h : qj * D = E4^3 := by
    rw [qj, mul_assoc, mul_comm (invOfUnit D 1) D, mul_invOfUnit D 1 h0, mul_one]
  have hs : conv eisenstein eisenstein = fun i => coeff i (E4*E4) := by
    funext i
    simpa only [← eisenstein_spec] using conv_spec E4 E4 i
  rw [conv_spec, h, hs, show eisenstein = fun i => coeff i E4 by exact funext eisenstein_spec,
    conv_spec, pow_succ, pow_two]

private theorem certify {N : ℕ} (v : ℕ → ℤ)
    (h : ∀ i : Fin N, conv v (den N) i = conv (conv eisenstein eisenstein) eisenstein i) :
    ∀ n < N, coeff n qj = v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hd (i : ℕ) (hi : i < n+1) : coeff (n-i) D = den N (n-i) :=
      (den_spec (by omega)).symm
    have main := (coefficient_identity n).trans (h ⟨n, hn⟩).symm
    unfold conv at main
    rw [show (∑ i ∈ Finset.range (n+1), coeff i qj * coeff (n-i) D) =
        ∑ i ∈ Finset.range (n+1), coeff i qj * den N (n-i) by
      exact Finset.sum_congr rfl (fun i hi => by rw [hd i (Finset.mem_range.mp hi)])] at main
    have hs : ∑ i ∈ Finset.range n, coeff i qj * den N (n-i) =
        ∑ i ∈ Finset.range n, v i * den N (n-i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [ih i hi' (hi'.trans hn)]
    have hzero : den N 0 = 1 := by
      rw [den_spec (by omega)]
      simp [D]
    simpa only [Finset.sum_range_succ, Nat.sub_self, hzero, mul_one, hs,
      add_right_inj] using main

private def den0 : Array ℤ := #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 1000000 in
private theorem den_step0 : eulerTable 13 0 = den0 := by
  cbv

private def den1 : Array ℤ := #[1, -24, 276, -2024, 10626, -42504, 134596, -346104, 735471, -1307504, 1961256, -2496144, 2704156]

set_option maxHeartbeats 1000000 in
private theorem den_step1 : eulerTable 13 1 = den1 := by
  rw [eulerTable, den_step0]
  cbv

private def den2 : Array ℤ := #[1, -24, 252, -1448, 4278, -552, -46276, 163944, -110055, -890560, 2841696, -1099584, -12482928]

set_option maxHeartbeats 1000000 in
private theorem den_step2 : eulerTable 13 2 = den2 := by
  rw [eulerTable, den_step1]
  cbv

private def den3 : Array ℤ := #[1, -24, 252, -1472, 4854, -6600, -11248, 54648, -27255, -181608, 136344, 879336, -940286]

set_option maxHeartbeats 1000000 in
private theorem den_step3 : eulerTable 13 3 = den3 := by
  rw [eulerTable, den_step2]
  cbv

private def den4 : Array ℤ := #[1, -24, 252, -1472, 4830, -6024, -17296, 89976, -143475, -29832, 475848, -838488, 1051514]

set_option maxHeartbeats 1000000 in
private theorem den_step4 : eulerTable 13 4 = den4 := by
  rw [eulerTable, den_step3]
  cbv

private def den5 : Array ℤ := #[1, -24, 252, -1472, 4830, -6048, -16720, 83928, -108147, -145752, 620700, -430008, -1038358]

set_option maxHeartbeats 1000000 in
private theorem den_step5 : eulerTable 13 5 = den5 := by
  rw [eulerTable, den_step4]
  cbv

private def den6 : Array ℤ := #[1, -24, 252, -1472, 4830, -6048, -16744, 84504, -114195, -110424, 504780, -284856, -636802]

set_option maxHeartbeats 1000000 in
private theorem den_step6 : eulerTable 13 6 = den6 := by
  rw [eulerTable, den_step5]
  cbv

private def den7 : Array ℤ := #[1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113619, -116472, 540108, -400776, -491650]

set_option maxHeartbeats 1000000 in
private theorem den_step7 : eulerTable 13 7 = den7 := by
  rw [eulerTable, den_step6]
  cbv

private def den8 : Array ℤ := #[1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115896, 534060, -365448, -607570]

set_option maxHeartbeats 1000000 in
private theorem den_step8 : eulerTable 13 8 = den8 := by
  rw [eulerTable, den_step7]
  cbv

private def den9 : Array ℤ := #[1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534636, -371496, -572242]

set_option maxHeartbeats 1000000 in
private theorem den_step9 : eulerTable 13 9 = den9 := by
  rw [eulerTable, den_step8]
  cbv

private def den10 : Array ℤ := #[1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370920, -578290]

set_option maxHeartbeats 1000000 in
private theorem den_step10 : eulerTable 13 10 = den10 := by
  rw [eulerTable, den_step9]
  cbv

private def den11 : Array ℤ := #[1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577714]

set_option maxHeartbeats 1000000 in
private theorem den_step11 : eulerTable 13 11 = den11 := by
  rw [eulerTable, den_step10]
  cbv

private def den12 : Array ℤ := #[1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738]

set_option maxHeartbeats 1000000 in
private theorem den_step12 : eulerTable 13 12 = den12 := by
  rw [eulerTable, den_step11]
  cbv

private def den13 : Array ℤ := #[1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738]

set_option maxHeartbeats 1000000 in
private theorem den_step13 : eulerTable 13 13 = den13 := by
  rw [eulerTable, den_step12]
  cbv

/-- The first twelve coefficients of `j` starting at `q⁰`. -/
private def initialCoefficient : ℕ → ℤ
  | 0 => 744
  | 1 => 196884
  | 2 => 21493760
  | 3 => 864299970
  | 4 => 20245856256
  | 5 => 333202640600
  | 6 => 4252023300096
  | 7 => 44656994071935
  | 8 => 401490886656000
  | 9 => 3176440229784420
  | 10 => 22567393309593600
  | 11 => 146211911499519294
  | _ => 0

private def ratioPrefix : ℕ → ℤ
  | 0 => 1
  | n + 1 => initialCoefficient n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem coefficient_eq_initialCoefficient (n : ℕ) (hn : n < 12) :
    a n = initialCoefficient n := by
  have h : ∀ i : Fin 13, conv ratioPrefix (den 13) i =
      conv (conv eisenstein eisenstein) eisenstein i := by
    unfold den
    simp only [den_step13]
    decide +kernel
  exact certify ratioPrefix h (n + 1) (by omega)

theorem initial_ratios_below_ten (n : ℕ) (hn : n < 10) :
    (a (n + 2) : ℚ) / a (n + 1) < (a (n + 1) : ℚ) / a n := by
  rw [coefficient_eq_initialCoefficient n (by omega),
    coefficient_eq_initialCoefficient (n + 1) (by omega),
    coefficient_eq_initialCoefficient (n + 2) (by omega)]
  interval_cases n <;> norm_num [initialCoefficient]
end InitialCoefficients

/-- Logarithm of the leading Petersson–Rademacher factor. -/
private noncomputable def logScale (x : ℝ) : ℝ :=
  4 * π * √x - (3 / 4) * log x - log 2 / 2

/-- The first three terms in the normalized coefficient expansion. -/
private noncomputable def correction (x : ℝ) : ℝ :=
  1 - (3 / (32 * π)) / √x - (15 / (2048 * π ^ 2)) / x

private noncomputable def center (x : ℝ) := logScale x + log (correction x)
private noncomputable def radius (x : ℝ) := 1 / (8 * x * √x)

/-- Normalized error between the defining coefficients and the main contour integral. -/
private def CircleLeadingBoundWithConstant (C : ℝ) : Prop := ∀ n : ℕ, 10 ≤ n →
  let s := √(n : ℝ)
  |(a n : ℝ) / exp (logScale n) - normalizedBessel (4 * π * s)| ≤
    √2 * s * √s * ((1 + 6 / s) * exp (-(π * s)) + C * exp (-(2 * π * s)))

private abbrev CircleLeadingBound : Prop := CircleLeadingBoundWithConstant 2600

private theorem uniform_remainder {C : ℝ} (hC : 0 ≤ C) (hCmax : C ≤ 4000)
    (h : CircleLeadingBoundWithConstant C) (n : ℕ) (hn : 10 ≤ n) :
    |(a n : ℝ) / exp (logScale n) - correction n| ≤ 1 / (16 * (n : ℝ) * √(n : ℝ)) :=
  coefficient_band_of_circle_with_constant (by exact_mod_cast hn) hC hCmax (h n hn)


private theorem correction_lower {x : ℝ} (hx : 2 ≤ x) : 3 / 4 ≤ correction x := by
  have hπ := Real.pi_gt_three
  have hx' : 0 < x := by linarith
  have hs : 1 ≤ √x := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ x by linarith)
    simpa using this
  have ha : 3 / (32 * π) / √x ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hs Real.pi_pos.le]
  have hb : 15 / (2048 * π ^ 2) / x ≤ 1 / 8 := by
    rw [div_le_iff₀ hx', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg π), sq_nonneg (π - 3)]
  unfold correction
  linarith

/-- On [1/2, infinity), log changes by at most twice the change of argument. -/
private theorem log_change {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y)
    {e : ℝ} (he : |x - y| ≤ e) : |log x - log y| ≤ 2 * e := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have he' : 0 ≤ e := (abs_nonneg _).trans he
  obtain ⟨h₁, h₂⟩ := abs_le.mp he
  have upper {u v : ℝ} (hu : 0 < u) (hv : 1 / 2 ≤ v) (hd : u - v ≤ e) :
      log u - log v ≤ 2 * e := by
    have hv' : 0 < v := by linarith
    rw [← Real.log_div hu.ne' hv'.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hu hv')).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hv']
    nlinarith [mul_le_mul_of_nonneg_left hv he']
  exact abs_le.mpr ⟨by linarith [upper hy' hx (by linarith)], upper hx' hy h₂⟩

private theorem log_band {C : ℝ} (hC : 0 ≤ C) (hCmax : C ≤ 4000)
    (hb : CircleLeadingBoundWithConstant C) {n : ℕ} (hn : 10 ≤ n) :
    0 < (a n : ℝ) ∧ |log (a n : ℝ) - center n| ≤ radius n := by
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hs : 1 ≤ √(n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by linarith)
  have hp : 0 < 16 * (n : ℝ) * √(n : ℝ) := by positivity
  have het : 1 / (16 * (n : ℝ) * √(n : ℝ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ (n : ℝ) by positivity)]
  have hb' := uniform_remainder hC hCmax hb n hn
  have hc := correction_lower hx
  have hy : 1 / 2 ≤ (a n : ℝ) / exp (logScale n) := by
    have := (abs_le.mp hb').1
    linarith
  have hy' : 0 < (a n : ℝ) / exp (logScale n) := by linarith
  have ha := (div_pos_iff_of_pos_right (exp_pos _)).mp hy'
  refine ⟨ha, ?_⟩
  have hh := log_change hy (by linarith : 1 / 2 ≤ correction n) hb'
  rw [Real.log_div ha.ne' (exp_pos _).ne', Real.log_exp] at hh
  convert hh using 1
  · unfold center
    congr 1
    ring
  · unfold radius
    ring

private theorem sqrt_gap {x : ℝ} (hx : 0 < x) :
    1 / (4 * (√(x + 2)) ^ 3) ≤ 2 * √(x + 1) - √x - √(x + 2) := by
  let u := √x
  let v := √(x + 1)
  let w := √(x + 2)
  change 1 / (4 * w ^ 3) ≤ 2 * v - u - w
  have hu : 0 < u := Real.sqrt_pos.2 hx
  have hv : 0 < v := Real.sqrt_pos.2 (by linarith)
  have hw : 0 < w := Real.sqrt_pos.2 (by linarith)
  have hu₂ : u ^ 2 = x := Real.sq_sqrt hx.le
  have hv₂ : v ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hw₂ : w ^ 2 = x + 2 := Real.sq_sqrt (by linarith)
  have huw : u ≤ w := Real.sqrt_le_sqrt (by linarith)
  have hvw : v ≤ w := Real.sqrt_le_sqrt (by linarith)
  have hvu : (v - u) * (v + u) = 1 := by nlinarith
  have hwv : (w - v) * (w + v) = 1 := by nlinarith
  have hwu : (w - u) * (w + u) = 2 := by nlinarith
  have hid : 2 * v - u - w = 2 / ((v + u) * (w + v) * (w + u)) := by
    apply (eq_div_iff (by positivity)).2
    calc
      _ = ((v - u) * (v + u) * (w + v) - (w - v) * (w + v) * (v + u)) * (w + u) := by ring
      _ = (w - u) * (w + u) := by rw [hvu, hwv]; ring
      _ = 2 := hwu
  rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 1 * ((w + w) * (w + w) * (w + w)) := by gcongr
    _ = _ := by ring

private theorem log_gap {x : ℝ} (hx : 0 < x) :
    2 * log (x + 1) - log x - log (x + 2) ≤ 1 / (x * (x + 2)) := by
  have h₁ : 0 < x + 1 := by linarith
  have h₂ : 0 < x + 2 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos h₁) (mul_pos hx h₂))
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_mul hx.ne' h₂.ne'] at h
  convert h using 1 <;> push_cast <;> field_simp <;> ring

private theorem reciprocal_midpoint {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hm : u + w ≤ 2 * v) :
    2 / v ≤ 1 / u + 1 / w := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ u + w by positivity),
    sq_nonneg (u - w)]

private theorem correction_midpoint {x : ℝ} (hx : 2 ≤ x) :
    correction x + correction (x + 2) ≤ 2 * correction (x + 1) := by
  have hx' : 0 < x := by linarith
  have hgap := sqrt_gap hx'
  have hm : √x + √(x + 2) ≤ 2 * √(x + 1) := by
    have : 0 ≤ 1 / (4 * (√(x + 2)) ^ 3) := by positivity
    linarith
  have hs := reciprocal_midpoint (Real.sqrt_pos.2 hx')
    (Real.sqrt_pos.2 (show 0 < x + 1 by linarith)) (Real.sqrt_pos.2 (show 0 < x + 2 by linarith)) hm
  have hn := reciprocal_midpoint hx' (show 0 < x + 1 by linarith)
    (show 0 < x + 2 by linarith) (show x + (x + 2) ≤ 2 * (x + 1) by linarith)
  have hA := mul_le_mul_of_nonneg_left hs (show 0 ≤ 3 / (32 * π) by positivity)
  have hB := mul_le_mul_of_nonneg_left hn (show 0 ≤ 15 / (2048 * π ^ 2) by positivity)
  unfold correction
  simp only [div_eq_mul_inv] at hA hB ⊢
  linear_combination hA + hB

private theorem log_correction_midpoint {x : ℝ} (hx : 2 ≤ x) :
    log (correction x) + log (correction (x + 2)) ≤ 2 * log (correction (x + 1)) := by
  have hu := correction_lower hx
  have hv := correction_lower (show 2 ≤ x + 1 by linarith)
  have hw := correction_lower (show 2 ≤ x + 2 by linarith)
  have hm := correction_midpoint hx
  have hprod : correction x * correction (x + 2) ≤ correction (x + 1) ^ 2 := by
    nlinarith [sq_nonneg (correction x - correction (x + 2)),
      mul_self_le_mul_self (show 0 ≤ correction x + correction (x + 2) by linarith) hm]
  have h := Real.log_le_log (show 0 < correction x * correction (x + 2) by
    exact mul_pos (by linarith) (by linarith)) hprod
  simpa only [Real.log_mul (by linarith : correction x ≠ 0)
    (by linarith : correction (x + 2) ≠ 0), Real.log_pow, Nat.cast_ofNat] using h

private theorem radius_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    radius y ≤ radius x := by
  have hy := hx.trans_le hxy
  unfold radius
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

/-- The second difference of the center dominates the total of all three errors. -/
private theorem band_separation {x : ℝ} (hx : 2 ≤ x) :
    radius x + 2 * radius (x + 1) + radius (x + 2) <
      2 * center (x + 1) - center x - center (x + 2) := by
  have hx' : 0 < x := by linarith
  let w := √(x + 2)
  have hw : 0 < w := Real.sqrt_pos.2 (by linarith)
  have hw₂ : w ^ 2 = x + 2 := Real.sq_sqrt (by linarith)
  have hs : 0 < √x := Real.sqrt_pos.2 hx'
  have hs₂ := Real.sq_sqrt hx'.le
  have hquad := mul_nonneg (show 0 ≤ x - 2 by linarith) (show 0 ≤ x + 1 by linarith)
  have hwx : w ≤ x := Real.sqrt_le_iff.mpr ⟨hx'.le, by nlinarith⟩
  have hws : w ≤ 3 / 2 * √x :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hw₃ : w ^ 3 ≤ 3 * (x * √x) := calc
    w ^ 3 = (x + 2) * w := by rw [← hw₂]; ring
    _ ≤ (2 * x) * (3 / 2 * √x) := mul_le_mul (by linarith) hws hw.le (by positivity)
    _ = _ := by ring
  have he : radius x ≤ (3 / 8) / w ^ 3 := by
    unfold radius
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hw₃]
  have hlog : 1 / (x * (x + 2)) ≤ 1 / w ^ 3 := by
    apply one_div_le_one_div_of_le (by positivity)
    calc
      w ^ 3 = w * (x + 2) := by rw [← hw₂]; ring
      _ ≤ x * (x + 2) := by gcongr
  have hsqrt := mul_le_mul_of_nonneg_left (sqrt_gap hx') (show 0 ≤ 4 * π by positivity)
  change 4 * π * (1 / (4 * w ^ 3)) ≤ _ at hsqrt
  have hpi : 3 / w ^ 3 < 4 * π * (1 / (4 * w ^ 3)) := by
    calc
      _ < π / w ^ 3 := (div_lt_div_iff_of_pos_right (by positivity)).2 Real.pi_gt_three
      _ = _ := by ring
  have hmid := log_correction_midpoint hx
  have hlogs := (log_gap hx').trans hlog
  have he₁ := radius_antitone hx' (show x ≤ x + 1 by linarith)
  have he₂ := radius_antitone hx' (show x ≤ x + 2 by linarith)
  have hwpos : 0 < 1 / w ^ 3 := by positivity
  unfold center logScale
  linear_combination (hpi.trans_le hsqrt) + hmid + (3 / 4) * hlogs + 4 * he +
    2 * he₁ + he₂ + (3 / 4) * hwpos

private theorem tail_ratios {C : ℝ} (hC : 0 ≤ C) (hCmax : C ≤ 4000)
    (hb : CircleLeadingBoundWithConstant C) (n : ℕ) (hn : 10 ≤ n) :
    (a (n + 2) : ℚ) / a (n + 1) < (a (n + 1) : ℚ) / a n := by
  obtain ⟨hp₀, b₀⟩ := log_band hC hCmax hb hn
  obtain ⟨hp₁, b₁⟩ := log_band hC hCmax hb (n := n + 1) (by omega)
  obtain ⟨hp₂, b₂⟩ := log_band hC hCmax hb (n := n + 2) (by omega)
  push_cast at b₁ b₂
  have hgap := band_separation (x := n) (by exact_mod_cast (show 2 ≤ n by omega))
  have hl : log ((a (n + 2) : ℝ) / a (n + 1)) < log ((a (n + 1) : ℝ) / a n) := by
    rw [Real.log_div hp₂.ne' hp₁.ne', Real.log_div hp₁.ne' hp₀.ne']
    linarith only [(abs_le.mp b₀).2, (abs_le.mp b₁).1, (abs_le.mp b₂).2, hgap]
  have hr := (Real.log_lt_log_iff (div_pos hp₂ hp₁) (div_pos hp₁ hp₀)).mp hl
  exact_mod_cast hr

/-- The strict ratio inequality at all indices follows from the contour bound. -/
theorem ratios_of_circle_with_constant {C : ℝ} (hC : 0 ≤ C) (hCmax : C ≤ 4000)
    (h : CircleLeadingBoundWithConstant C) (n : ℕ) :
    (a (n + 2) : ℚ) / a (n + 1) < (a (n + 1) : ℚ) / a n := by
  by_cases hn : 10 ≤ n
  · exact tail_ratios hC hCmax h n hn
  · exact initial_ratios_below_ten n (by omega)

theorem ratios_of_circle (h : CircleLeadingBound) (n : ℕ) :
    (a (n + 2) : ℚ) / a (n + 1) < (a (n + 1) : ℚ) / a n :=
  ratios_of_circle_with_constant (by norm_num) (by norm_num) h n

end A000521

end CircleReduction

section CentralContour

/-! Quantitative estimate for the polar model on the central chord. -/

open Complex Set MeasureTheory
open UpperHalfPlane hiding I
open ModularGroup ModularForm
open scoped Interval

namespace A000521

private noncomputable def principalModel (n : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * I / z - 2 * (Real.pi : ℂ) * I * (n : ℂ) * z)

theorem principalModel_differentiableOn (n : ℝ) :
    DifferentiableOn ℂ (principalModel n) {z : ℂ | 0 < z.im} := by
  intro z hz
  have hzne : z ≠ 0 := by rintro rfl; simp at hz
  apply DifferentiableAt.differentiableWithinAt
  unfold principalModel
  fun_prop (disch := exact hzne)

/-- The central chord integral of the model differs from its full-circle value
by the contribution of the omitted arcs. -/
theorem principalModel_chord_error {n : ℝ} (hn : 0 < n) :
    let r := (Real.sqrt n)⁻¹
    let h := r / Real.sqrt 2
    let scale := Real.exp (4 * Real.pi * Real.sqrt n - (3 / 4) * Real.log n - Real.log 2 / 2)
    ‖(∫ t in -h..h, principalModel n ((t : ℂ) + (h : ℂ) * I)) -
      ((scale * normalizedBessel (4 * Real.pi * Real.sqrt n) : ℝ) : ℂ)‖ ≤
      6 * r * Real.exp (3 * Real.pi / r) := by
  let r := (Real.sqrt n)⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hn)
  have hnr : (r : ℂ)⁻¹ ^ 2 = (n : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow]
    exact congrArg Complex.ofReal (by simp [r, Real.sq_sqrt hn.le])
  have hrx : 4 * Real.pi / r = 4 * Real.pi * Real.sqrt n := by simp [r, div_inv_eq_mul]
  have hPolar (θ : ℝ) :
      principalModel n (circleMap 0 r θ) = (Real.exp (4 * Real.pi / r * Real.sin θ) : ℂ) := by
    have heq := polarIntegrand_circle (r := r) (θ := θ) hr.ne'
    dsimp only at heq
    rw [hnr] at heq
    exact heq
  have herr := chord_to_circle_error (principalModel_differentiableOn n) hr hPolar
  have hm := polar_circle_integral_index hn (F := principalModel n) (fun θ ↦ by
    rw [← hrx]
    exact hPolar θ)
  have hcircle := congrArg (fun z : ℂ ↦ -z) hm
  simp only [neg_neg] at hcircle
  dsimp only at herr ⊢
  rw [hcircle, ← sub_eq_add_neg] at herr
  exact herr

/-- The outer intervals together have length at most one. The constant part of
the error applies on all three intervals, whose lengths sum to one. -/
theorem horizontal_integral_split_error {f g : ℝ → ℂ} {h A B : ℝ}
    (hh : 0 ≤ h) (hhalf : h ≤ 1 / 2) (hA : 0 ≤ A)
    (hf : ContinuousOn f (Icc (-(1 / 2)) (1 / 2))) (hg : ContinuousOn g (Icc (-h) h))
    (hout : ∀ t ∈ Icc (-(1 / 2)) (1 / 2), h ≤ |t| → ‖f t‖ ≤ A + B)
    (hin : ∀ t ∈ Icc (-h) h, ‖f t - g t‖ ≤ B) :
    ‖(∫ t in -(1 / 2)..1 / 2, f t) - (∫ t in -h..h, g t)‖ ≤ A + B := by
  have hneg : -(1 / 2 : ℝ) ≤ -h := by linarith
  have hmid : -h ≤ h := by linarith
  have hL : IntervalIntegrable f volume (-(1 / 2)) (-h) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hneg]
    exact hf.mono (Icc_subset_Icc le_rfl (by linarith))
  have hM : IntervalIntegrable f volume (-h) h := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hmid]
    exact hf.mono (Icc_subset_Icc hneg hhalf)
  have hR : IntervalIntegrable f volume h (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hhalf]
    exact hf.mono (Icc_subset_Icc (by linarith) le_rfl)
  have hgI : IntervalIntegrable g volume (-h) h := hg.intervalIntegrable_of_Icc hmid
  have hLn : ‖∫ t in -(1 / 2)..-h, f t‖ ≤ (A + B) * (1 / 2 - h) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (f := f)
      (a := -(1 / 2)) (b := -h) (C := A + B) (by
        intro t ht
        rw [uIoc_of_le hneg] at ht
        refine hout t ⟨ht.1.le, by linarith [ht.2]⟩ ?_
        rw [abs_of_nonpos (by linarith [ht.2])]
        linarith [ht.2])
    simpa only [sub_neg_eq_add, neg_add_eq_sub, abs_of_nonneg (sub_nonneg.mpr hhalf)] using hb
  have hMn : ‖∫ t in -h..h, f t - g t‖ ≤ B * (2 * h) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t ↦ f t - g t)
      (a := -h) (b := h) (C := B) (by
        intro t ht
        rw [uIoc_of_le hmid] at ht
        exact hin t ⟨ht.1.le, ht.2⟩)
    simpa only [sub_neg_eq_add, ← two_mul, abs_of_nonneg (show 0 ≤ 2 * h by positivity)] using hb
  have hRn : ‖∫ t in h..1 / 2, f t‖ ≤ (A + B) * (1 / 2 - h) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (f := f)
      (a := h) (b := 1 / 2) (C := A + B) (by
        intro t ht
        rw [uIoc_of_le hhalf] at ht
        refine hout t ⟨by linarith [ht.1], ht.2⟩ ?_
        rw [abs_of_nonneg (hh.trans ht.1.le)]
        exact ht.1.le)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hhalf)] using hb
  have hsplit : (∫ t in -(1 / 2)..1 / 2, f t) - (∫ t in -h..h, g t) =
      (∫ t in -(1 / 2)..-h, f t) + (∫ t in -h..h, f t - g t) + (∫ t in h..1 / 2, f t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hL.trans hM) hR,
      ← intervalIntegral.integral_add_adjacent_intervals hL hM, intervalIntegral.integral_sub hM hgI]
    abel
  rw [hsplit]
  calc
    _ ≤ (‖∫ t in -(1 / 2)..-h, f t‖ + ‖∫ t in -h..h, f t - g t‖) +
        ‖∫ t in h..1 / 2, f t‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (A + B) * (1 / 2 - h) + B * (2 * h) + (A + B) * (1 / 2 - h) :=
      add_le_add (add_le_add hLn hMn) hRn
    _ ≤ _ := by nlinarith [mul_nonneg hA hh]

/-- The raw contour error follows from the two pointwise estimates on the coefficient line. -/
theorem contour_error_of_horizontal_estimates {n C : ℝ} (hn : 10 ≤ n) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (-(1 / 2)) (1 / 2)))
    (hout : let r := (Real.sqrt n)⁻¹; let h := r / Real.sqrt 2
      ∀ t ∈ Icc (-(1 / 2)) (1 / 2), h ≤ |t| →
        ‖f t‖ ≤ Real.exp (3 * Real.pi / r) + C * Real.exp (2 * Real.pi / r))
    (hin : let r := (Real.sqrt n)⁻¹; let h := r / Real.sqrt 2
      ∀ t ∈ Icc (-h) h,
        ‖f t - principalModel n ((t : ℂ) + (h : ℂ) * I)‖ ≤ C * Real.exp (2 * Real.pi / r)) :
    let r := (Real.sqrt n)⁻¹
    let scale := Real.exp (4 * Real.pi * Real.sqrt n - (3 / 4) * Real.log n - Real.log 2 / 2)
    ‖(∫ t in -(1 / 2)..1 / 2, f t) -
      ((scale * normalizedBessel (4 * Real.pi * Real.sqrt n) : ℝ) : ℂ)‖ ≤
      (1 + 6 * r) * Real.exp (3 * Real.pi / r) + C * Real.exp (2 * Real.pi / r) := by
  let r := (Real.sqrt n)⁻¹
  let h := r / Real.sqrt 2
  have hnp : 0 < n := by linarith
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hnp)
  have hhp : 0 < h := div_pos hr (Real.sqrt_pos.mpr (by norm_num))
  have hhalf : h ≤ 1 / 2 := by
    have hs : (2 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith)
    have hrhalf : r ≤ 1 / 2 := by
      dsimp only [r]
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hs
    rw [show h = r / Real.sqrt 2 by rfl, div_le_iff₀ (by positivity)]
    linarith [Real.one_lt_sqrt_two]
  let z (t : ℝ) : ℂ := (t : ℂ) + (h : ℂ) * I
  have hz : Continuous z := by unfold z; fun_prop
  have hmaps : MapsTo z (Icc (-h) h) {w : ℂ | 0 < w.im} := by
    intro t _
    simpa [z, add_im, mul_im] using hhp
  have hg := (principalModel_differentiableOn n).continuousOn.comp' hz.continuousOn hmaps
  have hs := horizontal_integral_split_error hhp.le hhalf (Real.exp_pos _).le hf hg hout hin
  have hc := principalModel_chord_error hnp
  dsimp only at hc ⊢
  calc
    _ ≤ ‖(∫ t in -(1 / 2)..1 / 2, f t) - (∫ t in -h..h, principalModel n (z t))‖ +
      ‖(∫ t in -h..h, principalModel n (z t)) -
        (↑(Real.exp (4 * Real.pi * Real.sqrt n - (3 / 4) * Real.log n - Real.log 2 / 2) *
          normalizedBessel (4 * Real.pi * Real.sqrt n)) : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (Real.exp (3 * Real.pi / r) + C * Real.exp (2 * Real.pi / r)) +
        6 * r * Real.exp (3 * Real.pi / r) := add_le_add hs hc
    _ = _ := by ring

private theorem qParam_norm_lt_small {z : ℍ} (hz : Real.sqrt 3 / 2 ≤ z.im) :
    ‖Function.Periodic.qParam 1 (z : ℂ)‖ < 1 / 200 := by
  have hπ : (157 / 50 : ℝ) ≤ Real.pi := by
    have := Real.pi_gt_d2
    norm_num at this ⊢
    exact this.le
  have hs : (17 / 10 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have him : (17 / 20 : ℝ) ≤ z.im := by linarith
  have harg : (53 / 10 : ℝ) ≤ 2 * Real.pi * z.im := calc
    _ ≤ (2 : ℝ) * (157 / 50) * (17 / 20) := by norm_num
    _ ≤ _ := by gcongr
  have he : (200 : ℝ) < Real.exp (53 / 10) := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (x := 53 / 10) (by norm_num) 15)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [Function.Periodic.norm_qParam, div_one, coe_im, neg_mul, neg_mul, Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (he.trans_le (Real.exp_le_exp.mpr harg))

/-- The coefficient integrand at height `1 / √(2*n)`. -/
private noncomputable def coefficientLine (n t : ℝ) : ℂ :=
  let h := (Real.sqrt n)⁻¹ / Real.sqrt 2
  let w := (t : ℂ) + (h : ℂ) * I
  Complex.exp (-2 * (Real.pi : ℂ) * I * (n : ℂ) * w) * analyticJ (ofComplex w)

private theorem norm_coefficient_weight (n : ℝ) (z : ℍ) :
    ‖Complex.exp (-2 * (Real.pi : ℂ) * I * (n : ℂ) * z)‖ =
      Real.exp (2 * Real.pi * n * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [mul_re, mul_im]

/-- Contour estimate assuming the uniform cusp pole error. -/
theorem coefficientLine_contour_error {n C : ℝ} (hn : 10 ≤ n) (hC : 0 ≤ C)
    (hpolar : ∀ z : ℍ, ‖Function.Periodic.qParam 1 (z : ℂ)‖ < 1 / 200 →
      ‖analyticJ z - Complex.exp (-2 * (Real.pi : ℂ) * I * z)‖ ≤ C) :
    let s := Real.sqrt n
    let r := s⁻¹
    let scale := Real.exp (4 * Real.pi * s - (3 / 4) * Real.log n - Real.log 2 / 2)
    ‖(∫ t in -(1 / 2)..1 / 2, coefficientLine n t) -
      ((scale * normalizedBessel (4 * Real.pi * s) : ℝ) : ℂ)‖ ≤
      (1 + 6 * r) * Real.exp (3 * Real.pi / r) + C * Real.exp (2 * Real.pi / r) := by
  let s := Real.sqrt n
  let r := s⁻¹
  let h := r / Real.sqrt 2
  have hnp : 0 < n := by linarith
  have hs : 0 < s := Real.sqrt_pos.mpr hnp
  have hr : 0 < r := inv_pos.mpr hs
  have hhp : 0 < h := by dsimp only [h]; positivity
  have hs₂ : s ^ 2 = n := Real.sq_sqrt hnp.le
  have hrootp := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
  have hroot₂ : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hroot : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  let z (t : ℝ) : ℍ := ⟨(t : ℂ) + (h : ℂ) * I, by simpa using hhp⟩
  have him (t : ℝ) : (z t).im = h := by simp [z]
  have hre (t : ℝ) : (z t).re = t := by simp [z]
  have hline (t : ℝ) : coefficientLine n t =
      Complex.exp (-2 * (Real.pi : ℂ) * I * (n : ℂ) * z t) * analyticJ (z t) := by
    have ht : 0 < ((t : ℂ) + (h : ℂ) * I).im := by simpa using hhp
    change _ * analyticJ (ofComplex ((t : ℂ) + (h : ℂ) * I)) = _
    rw [ofComplex_apply_of_im_pos ht]
  have hzc : Continuous z := by
    apply continuous_induced_rng.mpr
    change Continuous (fun t : ℝ ↦ (t : ℂ) + (h : ℂ) * I)
    fun_prop
  have hJ : Continuous analyticJ := by
    unfold analyticJ
    exact ((ModularFormClass.continuous E₄).pow 3).div
      (ModularFormClass.continuous CuspForm.discriminant) discriminant_ne_zero
  have hf : Continuous (coefficientLine n) := by
    rw [show coefficientLine n = _ from funext hline]
    apply Continuous.mul
    · exact Complex.continuous_exp.comp (continuous_const.mul (continuous_coe.comp hzc))
    · exact hJ.comp hzc
  have hwarg : 2 * Real.pi * n * h = Real.sqrt 2 * Real.pi / r := by
    rw [← hs₂]
    dsimp only [h, r]
    field_simp
    nlinarith [congrArg (fun u : ℝ ↦ Real.pi * s * u) hroot₂]
  have hpi_h : Real.pi / h = Real.sqrt 2 * Real.pi / r := by
    dsimp only [h]
    field_simp
  have hw2 : 2 * Real.pi * n * h ≤ 2 * Real.pi / r := by
    rw [hwarg, div_le_div_iff_of_pos_right hr]
    gcongr
    linarith
  have hw3 : 2 * Real.pi * n * h + Real.pi / h ≤ 3 * Real.pi / r := by
    rw [hwarg, hpi_h, ← add_div, div_le_div_iff_of_pos_right hr]
    nlinarith [mul_nonneg (show 0 ≤ 3 / 2 - Real.sqrt 2 by linarith) Real.pi_pos.le]
  have hfdPol : ∀ w ∈ ModularGroup.fd,
      ‖analyticJ w - Complex.exp (-2 * (Real.pi : ℂ) * I * w)‖ ≤ C := by
    intro w hw
    apply hpolar w (qParam_norm_lt_small ?_)
    have hs := three_le_four_mul_im_sq_of_mem_fd hw
    have hlow : Real.sqrt 3 ≤ 2 * w.im :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    linarith
  apply contour_error_of_horizontal_estimates hn hf.continuousOn
  · dsimp only
    intro t ht htout
    have hzout := norm_analyticJ_outer hfdPol (z t)
      (by rw [hre]; exact abs_le.mpr ht) (by rwa [him, hre])
    rw [hline, norm_mul, norm_coefficient_weight, him]
    rw [him] at hzout
    calc
      _ ≤ Real.exp (2 * Real.pi * n * h) * (C + Real.exp (Real.pi / h)) := by gcongr
      _ = Real.exp (2 * Real.pi * n * h + Real.pi / h) + C * Real.exp (2 * Real.pi * n * h) := by
        rw [Real.exp_add]
        ring
      _ ≤ _ := add_le_add (Real.exp_le_exp.mpr hw3)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw2) hC)
  · dsimp only
    intro t ht
    let w := ModularGroup.S • z t
    have hwin := im_inversion_ge_on_inner_arc (z t) (by rw [him, hre]; exact abs_le.mpr ht)
    have hwi : Real.sqrt 3 / 2 ≤ w.im := by
      rw [him] at hwin
      refine le_trans ?_ hwin
      rw [le_div_iff₀ (by positivity : 0 < 2 * h)]
      have hhsmall : h ≤ 1 / 2 := by
        have hss : (2 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by linarith)
        have hrhalf : r ≤ 1 / 2 := by
          dsimp only [r]
          rw [← one_div]
          exact one_div_le_one_div_of_le (by norm_num) hss
        rw [show h = r / Real.sqrt 2 by rfl, div_le_iff₀ hrootp]
        linarith [Real.one_lt_sqrt_two]
      have hs3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr hhsmall) (Real.sqrt_nonneg 3),
        mul_nonneg (sub_nonneg.mpr hs3) hhp.le]
    have heq : principalModel n ((t : ℂ) + (h : ℂ) * I) =
        Complex.exp (-2 * (Real.pi : ℂ) * I * (n : ℂ) * z t) *
        Complex.exp (-2 * (Real.pi : ℂ) * I * w) := by
      have hweq : (w : ℂ) = (-(z t : ℂ))⁻¹ :=
        congrArg (fun v : ℍ ↦ (v : ℂ)) (modular_S_smul (z t))
      rw [← Complex.exp_add]
      unfold principalModel
      congr 1
      rw [hweq]
      change _ / (z t : ℂ) - _ = _
      rw [inv_neg, div_eq_mul_inv]
      ring
    rw [hline, heq, ← mul_sub, norm_mul, norm_coefficient_weight, him, ← analyticJ_smul ModularGroup.S]
    calc
      _ ≤ Real.exp (2 * Real.pi * n * h) * C := by gcongr; exact hpolar w (qParam_norm_lt_small hwi)
      _ ≤ _ := by rw [mul_comm]; gcongr

/-- The analytic coefficient identity and cusp bound imply the normalized error
required by `ratios_of_circle_with_constant`. -/
theorem coefficientLine_normalized_error {n c C : ℝ} (hn : 10 ≤ n) (hC : 0 ≤ C)
    (hpolar : ∀ z : ℍ, ‖Function.Periodic.qParam 1 (z : ℂ)‖ < 1 / 200 →
      ‖analyticJ z - Complex.exp (-2 * (Real.pi : ℂ) * I * z)‖ ≤ C)
    (hcoeff : (c : ℂ) = ∫ t in -(1 / 2)..1 / 2, coefficientLine n t) :
    let s := Real.sqrt n
    let scale := Real.exp (4 * Real.pi * s - (3 / 4) * Real.log n - Real.log 2 / 2)
    |c / scale - normalizedBessel (4 * Real.pi * s)| ≤
      Real.sqrt 2 * s * Real.sqrt s *
        ((1 + 6 / s) * Real.exp (-(Real.pi * s)) + C * Real.exp (-(2 * Real.pi * s))) := by
  let s := Real.sqrt n
  let r := s⁻¹
  let scale := Real.exp (4 * Real.pi * s - (3 / 4) * Real.log n - Real.log 2 / 2)
  let M := normalizedBessel (4 * Real.pi * s)
  let K := Real.sqrt 2 * s * Real.sqrt s
  have hnp : 0 < n := by linarith
  have hs : 0 < s := Real.sqrt_pos.mpr hnp
  have hsp : 0 < scale := Real.exp_pos _
  have hraw := coefficientLine_contour_error hn hC hpolar
  dsimp only at hraw
  rw [← hcoeff, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hraw
  change |c - scale * M| ≤ (1 + 6 * r) * Real.exp (3 * Real.pi / r) + C * Real.exp (2 * Real.pi / r) at hraw
  have hfactor : K = Real.exp ((3 / 4) * Real.log n + Real.log 2 / 2) := by
    apply Real.log_injOn_pos (by change 0 < K; unfold K; positivity) (Real.exp_pos _)
    unfold K
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.log_sqrt hs.le, Real.log_exp]
    dsimp only [s]
    rw [Real.log_sqrt hnp.le]
    ring
  have hscaleInv : scale⁻¹ = K * Real.exp (-(4 * Real.pi * s)) := by
    rw [hfactor, ← Real.exp_add]
    dsimp only [scale]
    rw [← Real.exp_neg]
    congr 1
    ring
  have h3 : Real.exp (3 * Real.pi / r) * Real.exp (-(4 * Real.pi * s)) = Real.exp (-(Real.pi * s)) := by
    rw [← Real.exp_add]
    congr 1
    simp only [r, div_inv_eq_mul]
    ring
  have h2 : Real.exp (2 * Real.pi / r) * Real.exp (-(4 * Real.pi * s)) = Real.exp (-(2 * Real.pi * s)) := by
    rw [← Real.exp_add]
    congr 1
    simp only [r, div_inv_eq_mul]
    ring
  change |c / scale - M| ≤ _
  calc
    _ = |c - scale * M| / scale := by
      rw [show c / scale - M = (c - scale * M) / scale by field_simp,
        abs_div, abs_of_pos hsp]
    _ ≤ ((1 + 6 * r) * Real.exp (3 * Real.pi / r) + C * Real.exp (2 * Real.pi / r)) / scale :=
      div_le_div_of_nonneg_right hraw hsp.le
    _ = K * ((1 + 6 / s) * Real.exp (-(Real.pi * s)) + C * Real.exp (-(2 * Real.pi * s))) := by
      have hre : r = 1 / s := (one_div s).symm
      rw [div_eq_mul_inv, hscaleInv, ← h3, ← h2, hre]
      ring

end A000521

end CentralContour

section Ratios

open Complex
open UpperHalfPlane hiding I

namespace A000521

open OMA.S_oeis_a000521

private theorem coefficient_eq_coefficientLine {n : ℕ} (hn : 0 < n) :
    (a n : ℂ) = ∫ t in -(1 / 2)..1 / 2, coefficientLine n t := by
  let h := (Real.sqrt (n : ℝ))⁻¹ / Real.sqrt 2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : 0 < h := by dsimp [h]; positivity
  rw [coefficient_eq_horizontal_integral n hh, neg_div]
  apply intervalIntegral.integral_congr
  intro t _
  let w : ℂ := (t : ℂ) + (h : ℂ) * I
  have ht : 0 < w.im := by simpa [w] using hh
  let z : ℍ := ⟨w, ht⟩
  change Complex.exp (-2 * (Real.pi : ℂ) * I * n * w) * analyticJ z =
    Complex.exp (-2 * (Real.pi : ℂ) * I * n * w) * analyticJ (ofComplex w)
  rw [ofComplex_apply_of_im_pos ht]

/-- The successive ratios of the Fourier coefficients of `j` strictly
decrease, with the exact coefficient definition used in the A000521 target. -/
theorem strict_ratios (n : ℕ) :
    (OMA.S_oeis_a000521.a (n + 2) : ℚ) / OMA.S_oeis_a000521.a (n + 1) <
      (OMA.S_oeis_a000521.a (n + 1) : ℚ) / OMA.S_oeis_a000521.a n := by
  apply ratios_of_circle_with_constant (C := 3000) (by norm_num) (by norm_num) _ n
  intro k hk
  have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
  exact coefficientLine_normalized_error hk' (by norm_num : (0 : ℝ) ≤ 3000)
    (fun z hz ↦ analyticJ_pole_error z hz)
    (by rw [Complex.ofReal_intCast]; exact coefficient_eq_coefficientLine (by omega))

end A000521

end Ratios

section PerfectPowers

/-!
# Perfect-power reductions for A000521

Prime exponents, factorization valuations and modular residue tests give
several equivalent or sufficient formulations of the perfect-power condition.
-/

namespace A000521

open OMA.S_oeis_a000521

/-- A power with composite exponent is also a power with a prime exponent. -/
theorem exists_prime_exponent_iff {M : Type*} [Monoid M] {z : M} :
    (∃ m : M, ∃ k : ℕ, 2 ≤ k ∧ z = m ^ k) ↔
      ∃ m : M, ∃ p : ℕ, p.Prime ∧ z = m ^ p := by
  constructor
  · rintro ⟨m, k, hk, hz⟩
    obtain ⟨p, hp, d, hd⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    refine ⟨m ^ d, p, hp, ?_⟩
    rw [hz, hd, mul_comm p d, pow_mul]
  · rintro ⟨m, p, hp, hz⟩
    exact ⟨m, p, hp.two_le, hz⟩

theorem exponent_dvd_nat_factorization {z m k : ℕ} (hz : z = m ^ k) (p : ℕ) :
    k ∣ z.factorization p := by
  rw [hz, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

theorem exponent_dvd_int_factorization {z m : ℤ} {k : ℕ} (hz : z = m ^ k) (p : ℕ) :
    k ∣ z.natAbs.factorization p :=
  exponent_dvd_nat_factorization (m := m.natAbs) (by simp [hz, Int.natAbs_pow]) p

/-- `Nat.floorRoot` constructs a root if all valuations are divisible by the exponent. -/
theorem exists_nat_pow_iff_factorization_dvd {z k : ℕ} (hk : k ≠ 0) :
    (∃ m : ℕ, z = m ^ k) ↔ ∀ p, k ∣ z.factorization p := by
  constructor
  · rintro ⟨m, hm⟩ p
    exact exponent_dvd_nat_factorization hm p
  · intro h
    by_cases hz : z = 0
    · subst z
      exact ⟨0, (zero_pow hk).symm⟩
    · let m := Nat.floorRoot k z
      have hm : m ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨hk, hz⟩
      refine ⟨m, Nat.factorization_inj hz (pow_ne_zero _ hm) ?_⟩
      ext p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      change _ = k * (Nat.floorRoot k z).factorization p
      rw [Nat.factorization_floorRoot, Finsupp.floorDiv_apply]
      exact (Nat.mul_div_cancel' (h p)).symm

/-- The sign and the prime valuations characterize integer powers of fixed exponent. -/
theorem exists_int_pow_iff_factorization_dvd {z : ℤ} {k : ℕ} (hk : k ≠ 0) :
    (∃ m : ℤ, z = m ^ k) ↔ (0 ≤ z ∨ Odd k) ∧ ∀ p, k ∣ z.natAbs.factorization p := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨?_, exponent_dvd_int_factorization hm⟩
    rcases Nat.even_or_odd k with he | ho
    · exact Or.inl (hm.symm ▸ he.pow_nonneg m)
    · exact Or.inr ho
  · rintro ⟨hsign, hdvd⟩
    rcases (exists_nat_pow_iff_factorization_dvd hk).mpr hdvd with ⟨m, hm⟩
    have hm' : (z.natAbs : ℤ) = (m : ℤ) ^ k := by exact_mod_cast hm
    rcases le_total 0 z with hz | hz
    · exact ⟨m, (Int.eq_natAbs_of_nonneg hz).trans hm'⟩
    · rcases hsign with hs | ho
      · exact ⟨m, (Int.eq_natAbs_of_nonneg hs).trans hm'⟩
      · exact ⟨-(m : ℤ), by rw [ho.neg_pow, ← hm', ← Int.eq_neg_natAbs_of_nonpos hz]⟩

/-- For every sign-compatible prime exponent, a single nondivisible valuation
is necessary and sufficient to rule out that exponent. -/
theorem no_perfect_power_iff_prime_valuations {z : ℤ} :
    (¬ ∃ m : ℤ, ∃ k : ℕ, 2 ≤ k ∧ z = m ^ k) ↔
      ∀ p : ℕ, p.Prime → (0 ≤ z ∨ Odd p) → ∃ q : ℕ, q.Prime ∧ ¬ p ∣ z.natAbs.factorization q := by
  constructor
  · intro hz p hp hs
    by_contra! h
    have hdvd (q : ℕ) : p ∣ z.natAbs.factorization q := by
      by_cases hq : q.Prime
      · exact h q hq
      · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
        exact dvd_zero _
    obtain ⟨m, hm⟩ := (exists_int_pow_iff_factorization_dvd hp.ne_zero).mpr ⟨hs, hdvd⟩
    exact hz ⟨m, p, hp.two_le, hm⟩
  · intro h hz
    obtain ⟨m, p, hp, hm⟩ := exists_prime_exponent_iff.mp hz
    obtain ⟨hs, hdiv⟩ := (exists_int_pow_iff_factorization_dvd hp.ne_zero).mp ⟨m, hm⟩
    obtain ⟨q, _, hq⟩ := h p hp hs
    exact hq (hdiv q)

/-- The factors at 2, 3 and 5 exclude all powers for the certified initial coefficients. -/
theorem no_perfect_power_below_twelve (n : ℕ) (hn : n < 12) :
    ¬ ∃ m : ℤ, ∃ k : ℕ, 2 ≤ k ∧ a n = m ^ k := by
  rintro ⟨m, k, hk, he⟩
  have hval : ((a n).natAbs.factorization 2).gcd
      (((a n).natAbs.factorization 3).gcd ((a n).natAbs.factorization 5)) = 1 := by
    rw [coefficient_eq_initialCoefficient n hn]
    interval_cases n <;> simp only [initialCoefficient,
      Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_three,
      Nat.factorization_def _ (by decide : Nat.Prime 5)] <;> decide +kernel
  have hdvd := Nat.dvd_gcd (exponent_dvd_int_factorization he 2)
    (Nat.dvd_gcd (exponent_dvd_int_factorization he 3) (exponent_dvd_int_factorization he 5))
  rw [hval] at hdvd
  have := Nat.dvd_one.mp hdvd
  omega

/-- The exact perfect-power assertion reduces to finding one valuation witness
for each sign-compatible prime exponent at each index from twelve onward. -/
theorem coefficient_nonpowers_iff_tail_valuations :
    (∀ n : ℕ, ¬ ∃ m : ℤ, ∃ k : ℕ, 2 ≤ k ∧ a n = m ^ k) ↔
      ∀ n : ℕ, 12 ≤ n → ∀ p : ℕ, p.Prime → (0 ≤ a n ∨ Odd p) →
        ∃ q : ℕ, q.Prime ∧ ¬ p ∣ (a n).natAbs.factorization q := by
  constructor
  · intro h n _
    exact no_perfect_power_iff_prime_valuations.mp (h n)
  · intro h n
    by_cases hn : 12 ≤ n
    · exact no_perfect_power_iff_prime_valuations.mpr (h n hn)
    · exact no_perfect_power_below_twelve n (by omega)

end A000521

end PerfectPowers

namespace OMA.R_oeis_a000521_R2

open OMA.S_oeis_a000521

/-- A nonnegative tail coefficient has a prime valuation of odd parity. -/
def H1 : Prop := ∀ n : ℕ, 12 ≤ n → 0 ≤ a n →
  ∃ q : ℕ, q.Prime ∧ ¬ 2 ∣ (a n).natAbs.factorization q

/-- Each odd prime exponent has a valuation obstruction in the tail. -/
def H2 : Prop := ∀ n : ℕ, 12 ≤ n → ∀ p : ℕ, p.Prime → 2 < p →
  ∃ q : ℕ, q.Prime ∧ ¬ p ∣ (a n).natAbs.factorization q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000521.main := by
  intro hSquares hOddPowers
  refine ⟨A000521.coefficient_nonpowers_iff_tail_valuations.mpr ?_, A000521.strict_ratios⟩
  intro n hn p hp hs
  by_cases hpTwo : p = 2
  · subst p
    exact hSquares n hn (hs.resolve_right (by decide))
  · exact hOddPowers n hn p hp (lt_of_le_of_ne hp.two_le (Ne.symm hpTwo))

end OMA.R_oeis_a000521_R2
