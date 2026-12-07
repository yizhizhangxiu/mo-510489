import Mo510489.MedialAxisDisks

/-!
# Segment projections and polygonal medial contacts

The closest point on an edge is obtained by clamping its orthogonal
projection parameter. This gives the squared distance formula for the
two endpoint cases and the interior case.
-/

namespace Mo510489

open Set Metric
open scoped InnerProductSpace
open OMA.S_mo_510489

noncomputable section

/-- Orthogonal projection parameter on the line through the edge. -/
def edgeProjectionParam (x a b : Plane) : ℝ :=
  ⟪x - a, b - a⟫_ℝ / ‖b - a‖ ^ 2

/-- The projection clamped to the closed edge. -/
def closestOnEdge (x a b : Plane) : Plane :=
  AffineMap.lineMap a b (max 0 (min 1 (edgeProjectionParam x a b)))

private theorem clampedParameter_mem (u : ℝ) : max 0 (min 1 u) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem closestOnEdge_mem (x a b : Plane) : closestOnEdge x a b ∈ segment ℝ a b :=
  lineMap_mem_segment ℝ a b (clampedParameter_mem _)


/-- Orthogonal projection onto a polygon edge is nonexpansive, including
when the projection is clamped at an endpoint. -/
theorem lipschitzWith_closestOnEdge (a b : Plane) :
    LipschitzWith 1 (fun x => closestOnEdge x a b) := by
  rcases eq_or_ne a b with rfl | hab
  · rw [lipschitzWith_iff_dist_le_mul]
    simp [closestOnEdge, AffineMap.lineMap_same, dist_nonneg]
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_one, one_mul]
    let u := edgeProjectionParam x a b
    let v := edgeProjectionParam y a b
    have hn : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
    have hproj : |(projIcc (0 : ℝ) 1 zero_le_one u : ℝ) - projIcc 0 1 zero_le_one v| ≤
        |u - v| := abs_projIcc_sub_projIcc zero_le_one
    have hparam : |u - v| ≤ ‖x - y‖ / ‖b - a‖ := by
      have he : u - v = ⟪x - y, b - a⟫_ℝ / ‖b - a‖ ^ 2 := by
        dsimp [u, v, edgeProjectionParam]
        rw [← sub_div, ← inner_sub_left]
        congr 2
        abel
      rw [he, abs_div, abs_of_pos (sq_pos_of_pos hn), pow_two, ← div_div]
      exact div_le_div_of_nonneg_right
        ((div_le_iff₀ hn).mpr (abs_real_inner_le_norm _ _)) hn.le
    change dist (AffineMap.lineMap a b (max 0 (min 1 u)))
      (AffineMap.lineMap a b (max 0 (min 1 v))) ≤ _
    rw [dist_eq_norm, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module',
      add_sub_add_right_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    rw [← coe_projIcc 0 1 zero_le_one u, ← coe_projIcc 0 1 zero_le_one v]
    exact (mul_le_mul_of_nonneg_right (hproj.trans hparam) hn.le).trans_eq
      (by rw [div_mul_cancel₀ _ hn.ne', ← dist_eq_norm])

private theorem dist_lineMap_sq (x a b : Plane) (t : ℝ) :
    dist x (AffineMap.lineMap a b t) ^ 2 =
      ‖x - a‖ ^ 2 - 2 * t * ⟪x - a, b - a⟫_ℝ + t ^ 2 * ‖b - a‖ ^ 2 := by
  rw [dist_eq_norm, AffineMap.lineMap_apply_module']
  rw [show x - (t • (b - a) + a) = x - a - t • (b - a) by abel]
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem dist_lineMap_sq_completed {a b : Plane} (hab : a ≠ b) (x : Plane) (t : ℝ) :
    dist x (AffineMap.lineMap a b t) ^ 2 =
      (t - edgeProjectionParam x a b) ^ 2 * ‖b - a‖ ^ 2 +
        (‖x - a‖ ^ 2 - ⟪x - a, b - a⟫_ℝ ^ 2 / ‖b - a‖ ^ 2) := by
  rw [dist_lineMap_sq, edgeProjectionParam]
  have hv : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
  field_simp [hv]
  ring

private theorem clampedParameter_strict_min (u t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hne : t ≠ max 0 (min 1 u)) :
    (max 0 (min 1 u) - u) ^ 2 < (t - u) ^ 2 := by
  rcases le_or_gt u 0 with h0 | h0
  · have hc : max 0 (min 1 u) = 0 := by
      rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]
    rw [hc] at hne ⊢
    exact (sq_lt_sq₀ (by linarith) (by linarith [ht.1])).mpr
      (sub_lt_sub_right (lt_of_le_of_ne ht.1 hne.symm) u)
  · rcases le_or_gt 1 u with h1 | h1
    · have hc : max 0 (min 1 u) = 1 := by
        rw [min_eq_left h1, max_eq_right zero_le_one]
      rw [hc] at hne ⊢
      have hlt := lt_of_le_of_ne ht.2 hne
      exact sq_lt_sq.mpr (by
        rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr (ht.2.trans h1))]
        linarith)
    · rw [min_eq_right h1.le, max_eq_right h0.le] at hne ⊢
      simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

/-- Every different point on the edge is strictly farther away than the
clamped projection. -/
theorem dist_closestOnEdge_lt {x a b y : Plane} (hy : y ∈ segment ℝ a b)
    (hne : y ≠ closestOnEdge x a b) : dist x (closestOnEdge x a b) < dist x y := by
  have hab : a ≠ b := by
    rintro rfl
    rw [segment_same] at hy
    exact hne (by simpa [closestOnEdge, AffineMap.lineMap_same] using hy)
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  have htne : t ≠ max 0 (min 1 (edgeProjectionParam x a b)) := fun h =>
    hne (congrArg (AffineMap.lineMap a b) h)
  have hw : 0 < ‖b - a‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  rw [closestOnEdge, dist_lineMap_sq_completed hab, dist_lineMap_sq_completed hab]
  exact add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_right (clampedParameter_strict_min _ _ ht htne) hw) le_rfl

/-- The three quadratic formulas for the distance to an edge. -/
theorem dist_closestOnEdge_sq (x a b : Plane) :
    dist x (closestOnEdge x a b) ^ 2 =
      if edgeProjectionParam x a b ≤ 0 then dist x a ^ 2
      else if 1 ≤ edgeProjectionParam x a b then dist x b ^ 2
      else ‖x - a‖ ^ 2 - ⟪x - a, b - a⟫_ℝ ^ 2 / ‖b - a‖ ^ 2 := by
  by_cases hab : a = b
  · subst b
    simp [closestOnEdge, edgeProjectionParam, AffineMap.lineMap_same]
  unfold closestOnEdge
  split_ifs with hlo hhi
  · rw [min_eq_right (hlo.trans zero_le_one), max_eq_left hlo, AffineMap.lineMap_apply_zero]
  · rw [min_eq_left hhi, max_eq_right zero_le_one, AffineMap.lineMap_apply_one]
  · rw [min_eq_right (le_of_not_ge hhi), max_eq_right (le_of_not_ge hlo),
      dist_lineMap_sq_completed hab]
    simp

end

end Mo510489
