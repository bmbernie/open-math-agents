import OMAStatements.S_mo_164903

-- Problem: mo-164903
-- Credit: @bmbernie

open OMA.S_mo_164903 Polynomial Set

private def axes : Set ℂ := zeroSet (fun z => z.re * z.im)

private lemma joined_axes : Complex.I ∈ connectedComponentIn axes 1 := by
  let R := Set.range Complex.ofReal
  let J := Set.range (fun t : ℝ => (t : ℂ) * Complex.I)
  have hc : IsPreconnected (R ∪ J) :=
    IsPreconnected.union 0 ⟨0, by simp⟩ ⟨0, by simp⟩
      (isPreconnected_range Complex.continuous_ofReal)
      (isPreconnected_range (by fun_prop))
  have hs : R ∪ J ⊆ axes := by
    rintro z (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> simp [axes, zeroSet]
  exact hc.subset_connectedComponentIn (Or.inl ⟨1, by simp⟩) hs (Or.inr ⟨1, by simp⟩)

-- The coordinate closer to zero gives a uniform distance bound.
private lemma small_error (n : ℕ) :
    maxError axes ((1 - X) ^ n) (X ^ n) ≤ (1 / 2 : ℝ) ^ n := by
  apply csSup_le ((nonempty_Icc.mpr zero_le_one).image _)
  rintro _ ⟨t, ht, rfl⟩
  simp only [point, eval_pow, eval_sub, eval_one, eval_X]
  rcases le_total t (1/2 : ℝ) with h | h
  · refine (Metric.infDist_le_dist_of_mem
      (show (((1-t)^n : ℝ) : ℂ) ∈ axes by simp [axes, zeroSet, -Complex.ofReal_pow, -Complex.ofReal_sub])).trans ?_
    simpa [dist_eq_norm, norm_mul, Real.norm_eq_abs, abs_of_nonneg ht.1] using
      pow_le_pow_left₀ ht.1 h n
  · refine (Metric.infDist_le_dist_of_mem
      (show ((t^n : ℝ) : ℂ) * Complex.I ∈ axes by simp [axes, zeroSet, -Complex.ofReal_pow, -Complex.ofReal_sub])).trans ?_
    have hp := sub_nonneg.mpr ht.2
    simpa only [dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hp n)] using
      pow_le_pow_left₀ hp (show 1-t ≤ 1/2 by linarith) n

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_164903.main) := by
  intro h
  obtain ⟨u, v, huv, hmin⟩ := h (fun z => z.re*z.im) 1 Complex.I
    (by simp [zeroSet]) joined_axes
  have hzero : maxError axes u v ≤ 0 := by
    by_contra! hpos
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1/2 : ℝ) < 1)
    have hi : Interpolates ((1-X)^(n+1)) (X^(n+1)) 1 Complex.I := by
      simp [Interpolates, point]
    have hb := (hmin _ _ hi).trans (small_error (n+1))
    rw [pow_succ] at hb
    change maxError axes u v ≤ _ at hb
    linarith
  have hc : IsClosed axes := isClosed_eq (by fun_prop) continuous_const
  have hne : axes.Nonempty := ⟨0, by simp [axes, zeroSet]⟩
  have hcont : Continuous (fun t => Metric.infDist (point u v t) axes) :=
    (Metric.continuous_infDist_pt axes).comp (by unfold point; fun_prop)
  -- A polynomial curve in the axes must stay on a single axis.
  have hprod : u * v = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Icc_infinite (show (0 : ℝ) < 1 by norm_num)).mono
    intro t ht
    have hm : point u v t ∈ axes := by
      apply (hc.mem_iff_infDist_zero hne).mpr
      exact le_antisymm ((le_csSup (isCompact_Icc.image hcont).bddAbove
        (Set.mem_image_of_mem _ ht)).trans hzero) Metric.infDist_nonneg
    simpa [axes, zeroSet, point] using hm
  rcases mul_eq_zero.mp hprod with hu | hv
  · simpa [point, hu] using congrArg Complex.re huv.1
  · simpa [point, hv] using congrArg Complex.im huv.2
