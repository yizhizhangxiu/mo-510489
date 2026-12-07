import Mo510489.Complement
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Radius bound for support disks

Compactness of the unit sphere gives finitely many exterior points
whose projections exceed the prescribed threshold in every direction.
-/

namespace Mo510489

open Set Metric
open scoped InnerProductSpace BigOperators
open OMA.S_mo_510489

private theorem bounded_exterior_points {U : Set Plane} (hU : ComplementMeetsOpenHalfPlanes U)
    (B : ℝ) :
    ∃ D ≥ 0, ∀ v : Plane, ‖v‖ = 1 → ∃ q ∉ U, ‖q‖ ≤ D ∧ B + 1 < ⟪q, v⟫_ℝ := by
  classical
  let W (q : ↥(Uᶜ)) : Set Plane := {v | B + 1 < ⟪q.val, v⟫_ℝ}
  have hopen (q : ↥(Uᶜ)) : IsOpen (W q) :=
    isOpen_lt continuous_const (continuous_inner.comp (continuous_const.prodMk continuous_id))
  have hcover : sphere (0 : Plane) 1 ⊆ ⋃ q : ↥(Uᶜ), W q := by
    intro v hv
    have hv1 := mem_sphere_zero_iff_norm.mp hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv1
    obtain ⟨q, hq, hqv⟩ := hU v hv0 (B + 1)
    exact mem_iUnion.mpr ⟨⟨q, hq⟩, hqv⟩
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : Plane) 1).elim_finite_subcover W hopen hcover
  let D : ℝ := ∑ q ∈ s, ‖q.val‖
  refine ⟨D, Finset.sum_nonneg (fun q _ => norm_nonneg q.val), fun v hv => ?_⟩
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hs (mem_sphere_zero_iff_norm.mpr hv))
  obtain ⟨hqS, hqv⟩ := mem_iUnion.mp hq
  exact ⟨q.val, q.property, Finset.single_le_sum (fun q _ => norm_nonneg q.val) hqS, hqv⟩

/-- All open disks inside `U` that meet a fixed bounded set have uniformly
bounded radii. The bound also applies when the points of intersection
are only assumed to lie in the closed disk. -/
theorem radius_bound_of_complementMeetsOpenHalfPlanes {U K : Set Plane}
    (hU : ComplementMeetsOpenHalfPlanes U) (hK : Bornology.IsBounded K) :
    ∃ R ≥ 0, ∀ (c : Plane) (r : ℝ), ball c r ⊆ U →
      (∃ p ∈ K, p ∈ closedBall c r) → r ≤ R := by
  obtain ⟨B, hB⟩ := hK.exists_norm_le
  obtain ⟨D, hD, hpoints⟩ := bounded_exterior_points hU B
  refine ⟨D + D ^ 2 / 2, by positivity, fun c r hball ⟨p, hp, hpc⟩ => ?_⟩
  have hnear : ‖p - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hpc
  have hfar (q : Plane) (hq : q ∉ U) : r ≤ ‖q - c‖ := by
    rw [← dist_eq_norm]
    exact le_of_not_gt (fun hd => hq (hball (mem_ball.mpr hd)))
  have hfinish (q : Plane) (hq : q ∉ U) (hqD : ‖q‖ ≤ D)
      (hcD : ‖c‖ ≤ D ^ 2 / 2) : r ≤ D + D ^ 2 / 2 :=
    (hfar q hq).trans ((norm_sub_le q c).trans (add_le_add hqD hcD))
  by_cases hc : c = 0
  · let u : Plane := Complex.orthonormalBasisOneI.repr 1
    have hu : ‖u‖ = 1 := by simp [u]
    obtain ⟨q, hq, hqD, _⟩ := hpoints u hu
    exact hfinish q hq hqD (by rw [hc, norm_zero]; positivity)
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let u : Plane := ‖c‖⁻¹ • c
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos), inv_mul_cancel₀ hcpos.ne']
    obtain ⟨q, hq, hqD, hqu⟩ := hpoints u hu
    have hpu : ⟪p, u⟫_ℝ ≤ B := by
      simpa [hu] using (real_inner_le_norm p u).trans
        (mul_le_mul_of_nonneg_right (hB p hp) (norm_nonneg u))
    have hdir : ‖c‖ • u = c := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
    have hinner : ‖c‖ ≤ ⟪q, c⟫_ℝ - ⟪p, c⟫_ℝ := by
      calc
        ‖c‖ = ‖c‖ * 1 := (mul_one _).symm
        _ ≤ ‖c‖ * (⟪q, u⟫_ℝ - ⟪p, u⟫_ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) hcpos.le
        _ = ⟪q, c⟫_ℝ - ⟪p, c⟫_ℝ := by
          rw [mul_sub, ← real_inner_smul_right, ← real_inner_smul_right, hdir]
    have hsquares : ‖p - c‖ ^ 2 ≤ ‖q - c‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hnear.trans (hfar q hq)) _
    rw [norm_sub_sq_real, norm_sub_sq_real] at hsquares
    have hqSq : ‖q‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hqD _
    exact hfinish q hq hqD (by nlinarith [sq_nonneg ‖p‖])

end Mo510489
