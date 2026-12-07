import Mo510489.BishopCrescentGraphs
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Affine.Isometry

/-! # An ambient disk model for the reference triangle -/

namespace Mo510489

open Set Metric
open scoped NNReal Topology
open OMA.S_mo_510489 (Plane)

/-- Quantitative estimate for the radial gauge change. Both convex sets fit
in the closed unit ball, so the denominator controls the Euclidean norm at
every point even though its reciprocal diverges at the origin. -/
private theorem lipschitz_gauge_rescale {s t : Set Plane}
    (hs : Convex ℝ s) (hs₀ : s ∈ 𝓝 0) (ht : Convex ℝ t) (ht₀ : t ∈ 𝓝 0)
    (ht₁ : t ⊆ closedBall 0 1) :
    ∃ L : ℝ≥0, 0 < L ∧ LipschitzWith L (gaugeRescale s t) := by
  obtain ⟨A,hA⟩ := hs.lipschitz_gauge hs₀
  obtain ⟨B,hB⟩ := ht.lipschitz_gauge ht₀
  let R (x : Plane) := gauge s x / gauge t x
  have hlower (x : Plane) : ‖x‖ ≤ gauge t x := by
    simpa only [div_one] using (le_gauge_of_subset_closedBall (x := x) (absorbent_nhds_zero ht₀)
      zero_le_one ht₁)
  have hupper (x : Plane) : gauge s x ≤ A * ‖x‖ := by
    simpa [Real.dist_eq,abs_of_nonneg (gauge_nonneg _)] using hA.dist_le_mul x 0
  have hR₀ (x) : 0 ≤ R x := div_nonneg (gauge_nonneg _) (gauge_nonneg _)
  have hR (x) : R x ≤ A := by
    by_cases h : gauge t x = 0
    · simp [R,h]
    · exact (div_le_iff₀ (lt_of_le_of_ne (gauge_nonneg _) (Ne.symm h))).mpr
        ((hupper x).trans (mul_le_mul_of_nonneg_left (hlower x) A.coe_nonneg))
  have hcancel (x : Plane) : R x * gauge t x = gauge s x := by
    by_cases h : gauge t x = 0
    · have hx : x = 0 := norm_eq_zero.mp (le_antisymm (h ▸ hlower x) (norm_nonneg _))
      simp [hx]
    · exact div_mul_cancel₀ _ h
  refine ⟨1+A+A+A*B,by positivity,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have hnum : (R x - R y) * gauge t x =
      (gauge s x - gauge s y) + R y * (gauge t y - gauge t x) := by
    linear_combination hcancel x - hcancel y
  have hdiff : |R x - R y| * ‖x‖ ≤ (A + (A:ℝ)*B) * dist x y := calc
    _ ≤ |R x - R y| * gauge t x := mul_le_mul_of_nonneg_left (hlower x) (abs_nonneg _)
    _ = |(R x - R y) * gauge t x| := by rw [abs_mul,abs_of_nonneg (gauge_nonneg _)]
    _ ≤ |gauge s x - gauge s y| + |R y| * |gauge t y - gauge t x| := by
      rw [hnum,← abs_mul]
      exact abs_add_le .. 
    _ ≤ A * dist x y + (A:ℝ) * (B * dist x y) := by
      gcongr
      · simpa [Real.dist_eq] using hA.dist_le_mul x y
      · simpa [abs_of_nonneg (hR₀ y)] using hR y
      · simpa [Real.dist_eq,dist_comm y x] using hB.dist_le_mul y x
    _ = _ := by ring
  have he : gaugeRescale s t x - gaugeRescale s t y =
      (R x - R y) • x + R y • (x - y) := by
    change R x • x - R y • y = _
    rw [sub_smul,smul_sub]
    abel
  calc dist (gaugeRescale s t x) (gaugeRescale s t y)
      = ‖(R x - R y) • x + R y • (x - y)‖ := by rw [dist_eq_norm,he]
    _ ≤ ‖(R x - R y) • x‖ + ‖R y • (x - y)‖ := norm_add_le .. 
    _ ≤ (A + (A:ℝ)*B) * dist x y + A * dist x y := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hR₀ y),← dist_eq_norm]
      exact add_le_add hdiff (mul_le_mul_of_nonneg_right (hR y) dist_nonneg)
    _ ≤ _ := by push_cast; nlinarith only [dist_nonneg (x := x) (y := y)]

/-- A fixed whole-plane bi-Lipschitz chart takes the unit disk onto the open
reference triangle used for normalized Bishop graph pieces. -/
theorem exists_disk_model_tentTriangle :
    ∃ (e : Plane ≃ₜ Plane) (L K : ℝ≥0), 0 < L ∧ 0 < K ∧ LipschitzWith L e ∧
      LipschitzWith K e.symm ∧ e '' ball 0 1 = graphBand (Ioo 0 1) 0 tentWidth := by
  let T := graphBand (Ioo 0 1) 0 tentWidth
  obtain ⟨c,hopen,hconv,hin,hout⟩ := tentTriangle_sandwich
  let j := AffineIsometryEquiv.vaddConst ℝ c
  let s := ball (0 : Plane) 1
  let t := j ⁻¹' T
  have hj : j 0 = c := zero_add _
  have htc : Convex ℝ t := hconv.affine_preimage j.toAffineEquiv.toAffineMap
  have hto : IsOpen t := hopen.preimage j.continuous
  have ht₀ : t ∈ 𝓝 (0 : Plane) := hto.mem_nhds (by
    change j 0 ∈ T
    rw [hj]
    exact hin (mem_ball_self (by norm_num)))
  have ht₁ : t ⊆ closedBall (0 : Plane) 1 := by
    intro z hz
    have h := hout hz
    change dist (j z) c < 1 at h
    rw [← hj,j.isometry.dist_eq] at h
    exact h.le
  have hsc : Convex ℝ s := convex_ball _ _
  have hs₀ : s ∈ 𝓝 (0 : Plane) := ball_mem_nhds _ zero_lt_one
  have hsb := NormedSpace.isVonNBounded_of_isBounded ℝ (s := s) isBounded_ball
  have htb := NormedSpace.isVonNBounded_of_isBounded ℝ (isBounded_closedBall.subset ht₁)
  let e := gaugeRescaleHomeomorph s t hsc hs₀ hsb htc ht₀ htb
  obtain ⟨L,hL,hlip⟩ := lipschitz_gauge_rescale hsc hs₀ htc ht₀ ht₁
  obtain ⟨K,hK,hback⟩ := lipschitz_gauge_rescale htc ht₀ hsc hs₀ ball_subset_closedBall
  have hst : e '' s = t := by
    simpa only [isOpen_ball.interior_eq,hto.interior_eq,s] using
      image_gaugeRescaleHomeomorph_interior hsc hs₀ hsb htc ht₀ htb
  let f := e.trans j.toHomeomorph
  refine ⟨f,L,K,hL,hK,?_,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (j (e x)) (j (e y)) ≤ _
    rw [j.isometry.dist_eq]
    exact hlip.dist_le_mul x y
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (e.symm (j.symm x)) (e.symm (j.symm y)) ≤ _
    exact (hback.dist_le_mul (j.symm x) (j.symm y)).trans_eq (by rw [j.symm.isometry.dist_eq])
  · change (j ∘ e) '' s = T
    rw [image_comp,hst]
    exact image_preimage_eq _ j.surjective

end Mo510489
