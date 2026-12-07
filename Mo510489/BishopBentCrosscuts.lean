import Mo510489.BishopMobius
import Mo510489.BishopInput
import Mo510489.MedialAxisDisks
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Circular crosscuts in the half-plane and in the support disk -/

namespace Mo510489

open Set Metric Complex
open scoped ComplexConjugate InnerProductSpace NNReal
open OMA.S_mo_510489

noncomputable section

private def arcMidpoint (a b : ℝ) : ℝ := (a + b) / 2

def arcRadius (a b α : ℝ) : ℝ := (b - a) / (2 * Real.sin α)

def halfPlaneArcCenter (a b α : ℝ) : ℂ :=
  ⟨arcMidpoint a b, -(arcRadius a b α * Real.cos α)⟩

/-- The arc above the real axis joining `a` to `b`. Its endpoint tangent
makes angle `α` with the real axis when `0 < α < π/2`. -/
def halfPlaneBentArc (a b α t : ℝ) : ℂ :=
  let u := α * (2 * t - 1)
  ⟨arcMidpoint a b + arcRadius a b α * Real.sin u,
    arcRadius a b α * (Real.cos u - Real.cos α)⟩

theorem halfPlaneBentArc_eq_exp (a b α t : ℝ) :
    halfPlaneBentArc a b α t = halfPlaneArcCenter a b α +
      (arcRadius a b α : ℂ) * Complex.I * Complex.exp (((-(α * (2 * t - 1)) : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext <;>
    simp only [halfPlaneBentArc, halfPlaneArcCenter, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.cos_neg] <;> ring

theorem arcRadius_pos {a b α : ℝ} (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    0 < arcRadius a b α := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  exact div_pos (sub_pos.mpr hab) (by positivity)

theorem halfPlaneBentArc_continuous (a b α : ℝ) : Continuous (halfPlaneBentArc a b α) := by
  change Continuous (fun t => halfPlaneBentArc a b α t)
  simp only [halfPlaneBentArc_eq_exp]
  fun_prop

theorem halfPlaneBentArc_start_end {a b α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    halfPlaneBentArc a b α 0 = a ∧ halfPlaneBentArc a b α 1 = b := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])).ne'
  constructor <;> apply Complex.ext <;>
    norm_num [halfPlaneBentArc, arcMidpoint, arcRadius, Real.cos_neg, Real.sin_neg] <;>
    field_simp [hs] <;> ring

theorem halfPlaneBentArc_mem_sphere (a b α t : ℝ) (hr : 0 ≤ arcRadius a b α) :
    halfPlaneBentArc a b α t ∈ sphere (halfPlaneArcCenter a b α) (arcRadius a b α) := by
  rw [mem_sphere, dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [halfPlaneBentArc, halfPlaneArcCenter, Complex.sub_re, Complex.sub_im]
  have he := Real.sin_sq_add_cos_sq (α * (2 * t - 1))
  nlinarith only [congrArg (fun s : ℝ => arcRadius a b α ^ 2 * s) he]

theorem halfPlaneBentArc_im_pos {a b α t : ℝ} (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2)
    (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < (halfPlaneBentArc a b α t).im := by
  have hu : |α * (2 * t - 1)| < α := abs_lt.mpr
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hu' := Real.strictAntiOn_cos ⟨abs_nonneg _, hu.le.trans (by linarith [Real.pi_pos])⟩
    ⟨hα.le, by linarith [Real.pi_pos]⟩ hu
  rw [Real.cos_abs] at hu'
  exact mul_pos (arcRadius_pos hab hα hαπ) (sub_pos.mpr hu')

theorem halfPlaneBentArc_injOn {a b α : ℝ} (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    InjOn (halfPlaneBentArc a b α) interval := by
  have hmem (t : ℝ) (ht : t ∈ interval) : α * (2 * t - 1) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hR := arcRadius_pos hab hα hαπ
  intro s hs t ht he
  have hre := congrArg Complex.re he
  change arcMidpoint a b + arcRadius a b α * Real.sin (α * (2 * s - 1)) =
    arcMidpoint a b + arcRadius a b α * Real.sin (α * (2 * t - 1)) at hre
  have h := Real.strictMonoOn_sin.injOn (hmem s hs) (hmem t ht)
    (mul_left_cancel₀ hR.ne' (add_left_cancel hre))
  have heq := mul_left_cancel₀ hα.ne' h
  linarith

theorem halfPlaneBentArc_im_nonneg {a b α t : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi / 2) (ht : t ∈ interval) : 0 ≤ (halfPlaneBentArc a b α t).im := by
  obtain ⟨h₀, h₁⟩ := halfPlaneBentArc_start_end (a := a) (b := b) hα hαπ
  rcases eq_or_lt_of_le ht.1 with he | he
  · rw [← he, h₀, Complex.ofReal_im]
  rcases lt_or_eq_of_le ht.2 with he' | he'
  · exact (halfPlaneBentArc_im_pos hab hα hαπ ⟨he, he'⟩).le
  · rw [he', h₁, Complex.ofReal_im]

private theorem ne_neg_I_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : z ≠ -Complex.I := by
  rintro rfl
  norm_num at hz

/-- Pull the upper half-plane arc back to the Euclidean support disk. -/
def planeBentCrosscut (x q : ℂ) (a b α : ℝ) : Curve :=
  fun t => Complex.orthonormalBasisOneI.repr (bishopMobiusInverse x q (halfPlaneBentArc a b α t))

theorem inverse_halfPlaneBentArc_regular {x q : ℂ} {a b α : ℝ}
    (hq : q ≠ x) (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    ContinuousOn (fun t => bishopMobiusInverse x q (halfPlaneBentArc a b α t)) interval ∧
      InjOn (fun t => bishopMobiusInverse x q (halfPlaneBentArc a b α t)) interval := by
  let f := halfPlaneBentArc a b α
  have hn (t : ℝ) (ht : t ∈ interval) : f t ≠ -Complex.I :=
    ne_neg_I_of_im_nonneg (halfPlaneBentArc_im_nonneg hab hα hαπ ht)
  constructor
  · unfold bishopMobiusInverse
    apply continuousOn_const.sub (continuousOn_const.div ?_ ?_)
    · exact ((halfPlaneBentArc_continuous a b α).add continuous_const).continuousOn
    · exact fun t ht h => hn t ht (eq_neg_of_add_eq_zero_left h)
  · intro s hs t ht he
    have hd := congrArg (bishopMobius x q) he
    rw [bishopMobius_bishopMobiusInverse hq (hn s hs), bishopMobius_bishopMobiusInverse hq (hn t ht)] at hd
    exact halfPlaneBentArc_injOn hab hα hαπ hs ht hd

/-- A prescribed half-plane arc gives a genuine crosscut through any two
contacts away from the normalization pole. The contacts are ordered by
their real coordinates in the normalization. -/
theorem isCrosscut_planeBentCrosscut {P : Set Plane} {x q z w : ℂ} {a b α : ℝ}
    (hq : q ≠ x) (hz : z ≠ q) (hw : w ≠ q) (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2)
    (ha : bishopMobius x q z = a) (hb : bishopMobius x q w = b)
    (hzF : Complex.orthonormalBasisOneI.repr z ∈ frontier P)
    (hwF : Complex.orthonormalBasisOneI.repr w ∈ frontier P)
    (hD : ball (Complex.orthonormalBasisOneI.repr x) ‖q - x‖ ⊆ P) :
    IsCrosscut P (planeBentCrosscut x q a b α) ∧
      MapsTo (planeBentCrosscut x q a b α) (Ioo 0 1) (ball (Complex.orthonormalBasisOneI.repr x) ‖q - x‖) ∧
      planeBentCrosscut x q a b α 0 = Complex.orthonormalBasisOneI.repr z ∧
      planeBentCrosscut x q a b α 1 = Complex.orthonormalBasisOneI.repr w := by
  let f := halfPlaneBentArc a b α
  let e := Complex.orthonormalBasisOneI.repr
  have hn (t : ℝ) (ht : t ∈ interval) : f t ≠ -Complex.I :=
    ne_neg_I_of_im_nonneg (halfPlaneBentArc_im_nonneg hab hα hαπ ht)
  obtain ⟨hcont, hinj⟩ := inverse_halfPlaneBentArc_regular hq hab hα hαπ
  have hi : InjOn (planeBentCrosscut x q a b α) interval := by
    intro s hs t ht he
    exact hinj hs ht (e.injective he)
  obtain ⟨h₀, h₁⟩ := halfPlaneBentArc_start_end (a := a) (b := b) hα hαπ
  have hf₀ : planeBentCrosscut x q a b α 0 = e z := by
    unfold planeBentCrosscut
    rw [h₀, ← ha, bishopMobiusInverse_bishopMobius hq hz]
  have hf₁ : planeBentCrosscut x q a b α 1 = e w := by
    unfold planeBentCrosscut
    rw [h₁, ← hb, bishopMobiusInverse_bishopMobius hq hw]
  have hin : MapsTo (planeBentCrosscut x q a b α) (Ioo 0 1) (ball (e x) ‖q - x‖) := by
    intro t ht
    let y := bishopMobiusInverse x q (f t)
    change e y ∈ ball (e x) ‖q - x‖
    rw [mem_ball, e.isometry.dist_eq, dist_eq_norm, ← bishopMobius_im_pos_iff
      (bishopMobiusInverse_ne_pole hq (hn t (mem_Icc_of_Ioo ht))),
      bishopMobius_bishopMobiusInverse hq (hn t (mem_Icc_of_Ioo ht))]
    exact halfPlaneBentArc_im_pos hab hα hαπ ht
  exact ⟨⟨e.continuous.comp_continuousOn hcont, hi, hf₀.symm ▸ hzF, hf₁.symm ▸ hwF, hin.mono_right hD⟩,
    hin, hf₀, hf₁⟩

/-- Complex inversion of a circle whose supporting circle misses the
origin. The signed denominator accounts for either side of the circle. -/
theorem norm_inv_sub_circleCenter {A u : ℂ} {R : ℝ} (hR : 0 ≤ R) (hu : u ≠ 0)
    (h : ‖u - A‖ = R) (hΔ : ‖A‖ ^ 2 - R ^ 2 ≠ 0) :
    ‖u⁻¹ - conj A / ((‖A‖ ^ 2 - R ^ 2 : ℝ) : ℂ)‖ = R / |‖A‖ ^ 2 - R ^ 2| := by
  let Δ : ℝ := ‖A‖ ^ 2 - R ^ 2
  have hDc : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ
  have hid : ‖((Δ : ℂ) - u * conj A)‖ ^ 2 - R ^ 2 * ‖u‖ ^ 2 =
      Δ * (‖u - A‖ ^ 2 - R ^ 2) := by
    dsimp [Δ]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have hnorm : ‖((Δ : ℂ) - u * conj A)‖ = R * ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))).mp
    rw [h, sub_self, mul_zero] at hid
    nlinarith only [hid]
  have he : u⁻¹ - conj A / (Δ : ℂ) = ((Δ : ℂ) - u * conj A) / ((Δ : ℂ) * u) := by
    field_simp [hDc, hu]
  change ‖u⁻¹ - conj A / (Δ : ℂ)‖ = R / |Δ|
  rw [he, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm]
  exact mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hu)

/-- If the half-plane supporting circle avoids the inverse pole, the
pulled-back crosscut is a circular arc in the original support disk. -/
theorem planeBentCrosscut_mapsTo_sphere {x q : ℂ} {a b α : ℝ} (hab : a < b)
    (hα : 0 < α) (hαπ : α < Real.pi / 2)
    (hΔ : ‖halfPlaneArcCenter a b α + Complex.I‖ ^ 2 ≠ arcRadius a b α ^ 2) :
    ∃ c : Plane, ∃ R : ℝ, MapsTo (planeBentCrosscut x q a b α) interval (sphere c R) := by
  let e := Complex.orthonormalBasisOneI.repr
  let A := halfPlaneArcCenter a b α + Complex.I
  let r := arcRadius a b α
  let Δ : ℝ := ‖A‖ ^ 2 - r ^ 2
  let C : ℂ := 2 * Complex.I * (q - x)
  let c : ℂ := q - C * (conj A / (Δ : ℂ))
  refine ⟨e c, ‖C‖ * (r / |Δ|), ?_⟩
  intro t ht
  let w := halfPlaneBentArc a b α t
  let u := w + Complex.I
  have hu : u ≠ 0 := fun he => ne_neg_I_of_im_nonneg (halfPlaneBentArc_im_nonneg hab hα hαπ ht)
    (eq_neg_of_add_eq_zero_left he)
  have h : ‖u - A‖ = r := by
    have he : u - A = w - halfPlaneArcCenter a b α := by dsimp [u, A]; abel
    rw [he, ← dist_eq_norm]
    exact mem_sphere.mp (halfPlaneBentArc_mem_sphere a b α t (arcRadius_pos hab hα hαπ).le)
  have hn := norm_inv_sub_circleCenter (arcRadius_pos hab hα hαπ).le hu h (sub_ne_zero.mpr hΔ)
  change e (bishopMobiusInverse x q w) ∈ sphere (e c) (‖C‖ * (r / |Δ|))
  rw [mem_sphere, e.isometry.dist_eq, dist_eq_norm]
  have heq : bishopMobiusInverse x q w - c = -C * (u⁻¹ - conj A / (Δ : ℂ)) := by
    simp only [bishopMobiusInverse, c, C, u, div_eq_mul_inv]
    ring
  rw [heq, norm_mul, norm_neg, hn]

theorem re_div_eq_half_of_circle_through_zero {A u : ℂ} (hu : u ≠ 0)
    (h : ‖u - A‖ ^ 2 = ‖A‖ ^ 2) : (A / u).re = 1 / 2 := by
  have hN : normSq u ≠ 0 := by rw [← Complex.sq_norm]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hu)
  rw [Complex.div_re]
  field_simp [hN]
  rw [Complex.sq_norm, Complex.sq_norm] at h
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h ⊢
  nlinarith only [h]

theorem mapsTo_segment_of_constant_re {f : ℝ → ℂ} {k : ℂ} {c : ℝ}
    (hk : k ≠ 0) (hc : ContinuousOn f interval) (hi : InjOn f interval)
    (hline : ∀ t ∈ interval, (k * f t).re = c) : MapsTo f interval (segment ℝ (f 0) (f 1)) := by
  let g (t : ℝ) := (k * f t).im
  have hgc : ContinuousOn g interval := Complex.continuous_im.comp_continuousOn (continuousOn_const.mul hc)
  have hgi : InjOn g interval := by
    intro s hs t ht he
    apply hi hs ht (mul_left_cancel₀ hk ?_)
    exact Complex.ext ((hline s hs).trans (hline t ht).symm) he
  have h₀ : (0 : ℝ) ∈ interval := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ interval := ⟨zero_le_one, le_rfl⟩
  intro t ht
  have hm : g t ∈ uIcc (g 0) (g 1) := by
    rcases hgc.strictMonoOn_of_injOn_Icc' zero_le_one hgi with h | h
    · rw [uIcc_of_le (h.monotoneOn h₀ h₁ zero_le_one)]
      exact ⟨h.monotoneOn h₀ ht ht.1, h.monotoneOn ht h₁ ht.2⟩
    · rw [uIcc_of_ge (h.antitoneOn h₀ h₁ zero_le_one)]
      exact ⟨h.antitoneOn ht h₁ ht.2, h.antitoneOn h₀ ht ht.1⟩
  rw [← segment_eq_uIcc, segment_eq_image_lineMap] at hm
  obtain ⟨s, hs, he⟩ := hm
  rw [segment_eq_image_lineMap]
  refine ⟨s, hs, mul_left_cancel₀ hk ?_⟩
  have he' : k * AffineMap.lineMap (f 0) (f 1) s = AffineMap.lineMap (k * f 0) (k * f 1) s := by
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module', Complex.real_smul, Complex.real_smul]
    ring
  rw [he', AffineMap.lineMap_apply_module', Complex.real_smul]
  apply Complex.ext
  · rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      hline 0 h₀, hline 1 h₁, hline t ht]
    ring
  · rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im]
    rw [AffineMap.lineMap_apply_module'] at he
    change s * (g 1 - g 0) + g 0 = g t at he
    change s * (g 1 - g 0) + 0 * (k * f 1 - k * f 0).re + g 0 = g t
    simpa using he

/-- A supporting circle through the inverse pole gives a straight segment. -/
theorem planeBentCrosscut_mapsTo_segment_of_pole_mem {x q : ℂ} {a b α : ℝ} (hq : q ≠ x)
    (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2)
    (hΔ : ‖halfPlaneArcCenter a b α + Complex.I‖ ^ 2 = arcRadius a b α ^ 2) :
    MapsTo (planeBentCrosscut x q a b α) interval
      (segment ℝ (planeBentCrosscut x q a b α 0) (planeBentCrosscut x q a b α 1)) := by
  let A := halfPlaneArcCenter a b α + Complex.I
  let r := arcRadius a b α
  change ‖A‖ ^ 2 = r ^ 2 at hΔ
  let C : ℂ := 2 * Complex.I * (q - x)
  have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (sub_ne_zero.mpr hq)
  have hA : A ≠ 0 := by
    intro he
    rw [he, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hΔ
    exact (sq_pos_of_pos (arcRadius_pos hab hα hαπ)).ne' hΔ.symm
  let k := A / C
  let f (t : ℝ) := bishopMobiusInverse x q (halfPlaneBentArc a b α t)
  obtain ⟨hc, hi⟩ := inverse_halfPlaneBentArc_regular hq hab hα hαπ
  have hline (t : ℝ) (ht : t ∈ interval) : (k * f t).re = (k * q).re - 1 / 2 := by
    let u := halfPlaneBentArc a b α t + Complex.I
    have hu : u ≠ 0 := fun he => ne_neg_I_of_im_nonneg (halfPlaneBentArc_im_nonneg hab hα hαπ ht)
      (eq_neg_of_add_eq_zero_left he)
    have hnorm : ‖u - A‖ = r := by
      have he : u - A = halfPlaneBentArc a b α t - halfPlaneArcCenter a b α := by dsimp [u, A]; abel
      rw [he, ← dist_eq_norm]
      exact mem_sphere.mp (halfPlaneBentArc_mem_sphere _ _ _ _ (arcRadius_pos hab hα hαπ).le)
    have hre := re_div_eq_half_of_circle_through_zero hu (by rw [hnorm, hΔ])
    have hf : k * f t = k * q - A / u := by
      change A / C * (q - C / u) = A / C * q - A / u
      field_simp [hC, hu]
    rw [hf, Complex.sub_re, hre]
  let e := Complex.orthonormalBasisOneI.repr
  have hseg := mapsTo_segment_of_constant_re (div_ne_zero hA hC) hc hi hline
  intro t ht
  change e (f t) ∈ segment ℝ (e (f 0)) (e (f 1))
  exact (image_segment ℝ e.toLinearEquiv.toLinearMap.toAffineMap (f 0) (f 1)) ▸
    mem_image_of_mem e (hseg ht)

/-- The pulled-back crosscut is circular unless its supporting circle
passes through the inverse pole, in which case it is a straight segment. -/
theorem planeBentCrosscut_mapsTo_sphere_or_segment {x q : ℂ} {a b α : ℝ} (hq : q ≠ x)
    (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    (∃ c : Plane, ∃ R : ℝ, MapsTo (planeBentCrosscut x q a b α) interval (sphere c R)) ∨
      MapsTo (planeBentCrosscut x q a b α) interval
        (segment ℝ (planeBentCrosscut x q a b α 0) (planeBentCrosscut x q a b α 1)) := by
  by_cases hΔ : ‖halfPlaneArcCenter a b α + Complex.I‖ ^ 2 = arcRadius a b α ^ 2
  · exact Or.inr (planeBentCrosscut_mapsTo_segment_of_pole_mem hq hab hα hαπ hΔ)
  · exact Or.inl (planeBentCrosscut_mapsTo_sphere hab hα hαπ hΔ)

private def halfPlaneBentVelocity (a b α t : ℝ) : ℂ :=
  let d := 2 * α * arcRadius a b α
  let u := α * (2 * t - 1)
  ((d * Real.cos u : ℝ) : ℂ) + ((-(d * Real.sin u) : ℝ) : ℂ) * Complex.I

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_halfPlaneBentArc (a b α t : ℝ) :
    HasDerivAt (halfPlaneBentArc a b α) (halfPlaneBentVelocity a b α t) t := by
  let r := arcRadius a b α
  let u (s : ℝ) := α * (2 * s - 1)
  have hu : HasDerivAt u (α * 2) t := by
    convert! (((hasDerivAt_id t).const_mul 2).sub_const 1 |>.const_mul α) using 1
    rw [mul_one]
  have hcos := (Real.hasDerivAt_cos (u t)).comp t hu
  have hsin := (Real.hasDerivAt_sin (u t)).comp t hu
  have hre := (hsin.const_mul r).const_add (arcMidpoint a b)
  have him := (hcos.sub_const (Real.cos α)).const_mul r
  let L := ContinuousLinearMap.toSpanSingleton ℝ Complex.I
  have he := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hre).add (L.hasFDerivAt.comp_hasDerivAt t him)
  convert! he using 1
  · funext s
    apply Complex.ext <;>
      simp only [halfPlaneBentArc, L, u, r, Pi.add_apply, Function.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, Complex.ofRealCLM_apply, Complex.real_smul,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  · apply Complex.ext <;>
      simp only [halfPlaneBentVelocity, L, u, r, ContinuousLinearMap.toSpanSingleton_apply,
        Complex.ofRealCLM_apply, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

private theorem norm_halfPlaneBentVelocity (a b α t : ℝ) (hd : 0 ≤ 2 * α * arcRadius a b α) :
    ‖halfPlaneBentVelocity a b α t‖ = 2 * α * arcRadius a b α := by
  apply (sq_eq_sq₀ (norm_nonneg _) hd).mp
  simp only [halfPlaneBentVelocity, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have h := congrArg (fun s : ℝ => (2 * α * arcRadius a b α) ^ 2 * s)
    (Real.sin_sq_add_cos_sq (α * (2 * t - 1)))
  nlinarith only [h]

/-- In half-plane coordinates the two endpoint tangents have the
prescribed angle with the boundary line. -/
theorem halfPlaneBentArc_endpoint_angle {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi / 2) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    ∃ v : ℂ, v ≠ 0 ∧ HasDerivAt (halfPlaneBentArc a b α) v t ∧ |v.im| / ‖v‖ = Real.sin α := by
  let d := 2 * α * arcRadius a b α
  have hd : 0 < d := mul_pos (mul_pos (by norm_num) hα) (arcRadius_pos hab hα hαπ)
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  let v := halfPlaneBentVelocity a b α t
  have hnorm : ‖v‖ = d := norm_halfPlaneBentVelocity a b α t hd.le
  have hv_im : v.im = -(d * Real.sin (α * (2 * t - 1))) := by
    simp only [v, halfPlaneBentVelocity, d, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : |v.im| = d * Real.sin α := by
    rw [hv_im, abs_neg, abs_mul, abs_of_pos hd]
    rcases ht with rfl | rfl <;> norm_num [Real.sin_neg, abs_of_pos hs]
  exact ⟨v, norm_ne_zero_iff.mp (hnorm ▸ hd.ne'), hasDerivAt_halfPlaneBentArc a b α t,
    (by rw [hnorm, him]; exact mul_div_cancel_left₀ _ hd.ne')⟩

/-- The geometric crosscut has the prescribed endpoint angle in the
normalization of its support circle. -/
theorem planeBentCrosscut_endpoint_angle {x q : ℂ} {a b α t : ℝ} (hq : q ≠ x)
    (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2) (ht : t = 0 ∨ t = 1) :
    ∃ v : ℂ, v ≠ 0 ∧ HasDerivWithinAt (fun s => bishopMobius x q
      (Complex.orthonormalBasisOneI.repr.symm (planeBentCrosscut x q a b α s))) v interval t ∧
      |v.im| / ‖v‖ = Real.sin α := by
  have he : EqOn (fun s => bishopMobius x q
      (Complex.orthonormalBasisOneI.repr.symm (planeBentCrosscut x q a b α s)))
      (halfPlaneBentArc a b α) interval := by
    intro s hs
    simp only [planeBentCrosscut, LinearIsometryEquiv.symm_apply_apply]
    exact bishopMobius_bishopMobiusInverse hq
      (ne_neg_I_of_im_nonneg (halfPlaneBentArc_im_nonneg hab hα hαπ hs))
  have hIt : t ∈ interval := ht.elim (fun h => h.symm ▸ (show (0 : ℝ) ∈ interval from ⟨le_rfl, zero_le_one⟩))
    (fun h => h.symm ▸ (show (1 : ℝ) ∈ interval from ⟨zero_le_one, le_rfl⟩))
  obtain ⟨v, hv, hd, ha⟩ := halfPlaneBentArc_endpoint_angle hab hα hαπ ht
  exact ⟨v, hv, hd.hasDerivWithinAt.congr_of_mem he hIt, ha⟩

/-- The original support disk sees the same endpoint angle. This gives
the radial projection bound used in the normalized limit construction. -/
theorem planeBentCrosscut_radial_angle {x q : ℂ} {a b α t : ℝ} (hq : q ≠ x)
    (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2) (ht : t = 0 ∨ t = 1) :
    ∃ v : Plane, v ≠ 0 ∧ HasDerivAt (planeBentCrosscut x q a b α) v t ∧
      |⟪v, planeBentCrosscut x q a b α t - Complex.orthonormalBasisOneI.repr x⟫_ℝ| =
        Real.sin α * ‖v‖ * ‖q - x‖ := by
  let f := halfPlaneBentArc a b α
  let g := fun s => bishopMobiusInverse x q (f s)
  let e := Complex.orthonormalBasisOneI.repr
  have hIt : t ∈ interval := ht.elim (fun h => h.symm ▸ (show (0 : ℝ) ∈ interval from ⟨le_rfl, zero_le_one⟩))
    (fun h => h.symm ▸ (show (1 : ℝ) ∈ interval from ⟨zero_le_one, le_rfl⟩))
  have hne (s : ℝ) (hs : s ∈ interval) : f s ≠ -Complex.I :=
    ne_neg_I_of_im_nonneg (halfPlaneBentArc_im_nonneg hab hα hαπ hs)
  have he : EqOn (fun s => bishopMobius x q (g s)) f interval :=
    fun s hs => bishopMobius_bishopMobiusInverse hq (hne s hs)
  have hzero : (f t).im = 0 := by
    obtain ⟨h₀, h₁⟩ := halfPlaneBentArc_start_end (a := a) (b := b) hα hαπ
    rcases ht with rfl | rfl
    · exact congrArg Complex.im h₀
    · exact congrArg Complex.im h₁
  have hp : g t ≠ q := bishopMobiusInverse_ne_pole hq (hne t hIt)
  have hr : ‖g t - x‖ = ‖q - x‖ := (bishopMobius_im_eq_zero_iff hp).mp
    ((congrArg Complex.im (he hIt)).trans hzero)
  obtain ⟨v, hv, hd, ha⟩ := halfPlaneBentArc_endpoint_angle hab hα hαπ ht
  let v' := (((2 * Complex.I * (q - x)) / (f t + Complex.I) ^ 2) * v)
  have hgd : HasDerivAt g v' t := hasDerivAt_bishopMobiusInverse_curve hd (hne t hIt)
  have hnorm := hasDerivAt_bishopMobius_curve (x := x) hgd hp
  have hdiff : UniqueDiffWithinAt ℝ interval t := uniqueDiffOn_Icc_zero_one t hIt
  have hVel : bishopMobiusDeriv x q (g t) * v' = v := by
    have hnd := hnorm.hasDerivWithinAt.congr_of_mem he.symm hIt
    exact (hnd.derivWithin hdiff).symm.trans (hd.hasDerivWithinAt.derivWithin hdiff)
  have hv' : v' ≠ 0 := fun he' => hv (by simpa [he'] using hVel.symm)
  have hangle := bishopTangentSine_eq_radialProjection (v := v') hq hp hr
  rw [bishopTangentSine, hVel, ha, hr] at hangle
  have hangle' := (div_eq_iff (mul_ne_zero (norm_ne_zero_iff.mpr hv')
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq)))).mp hangle.symm
  refine ⟨e v', fun he' => hv' (e.injective (he'.trans e.map_zero.symm)), ?_, ?_⟩
  · exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hgd
  · change |⟪e v', e (g t) - e x⟫_ℝ| = _
    rw [real_inner_comm, ← e.map_sub, e.inner_map_map, Complex.inner, e.norm_map]
    simpa only [mul_assoc] using hangle'

/-- A partition-length bound for a single cut, in terms of the support
radius and the speed of its half-plane parametrization. -/
theorem lengthLE_planeBentCrosscut {x q : ℂ} {a b α : ℝ} (hab : a < b)
    (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    LengthLE (planeBentCrosscut x q a b α) (2 * ‖q - x‖ * (2 * α * arcRadius a b α)) := by
  let d := 2 * α * arcRadius a b α
  have hd : 0 < d := mul_pos (mul_pos (by norm_num) hα) (arcRadius_pos hab hα hαπ)
  let K : ℝ≥0 := ⟨2 * ‖q - x‖ * d, by positivity⟩
  apply length_le_of_lipschitz (K := K)
  let e := Complex.orthonormalBasisOneI.repr
  let f := halfPlaneBentArc a b α
  let v (t : ℝ) : ℂ := (2 * Complex.I * (q - x)) / (f t + Complex.I) ^ 2 * halfPlaneBentVelocity a b α t
  have him (t : ℝ) (ht : t ∈ interval) : 0 ≤ (f t).im := halfPlaneBentArc_im_nonneg hab hα hαπ ht
  have hD (t : ℝ) (ht : t ∈ interval) : HasDerivAt (planeBentCrosscut x q a b α) (e (v t)) t :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_bishopMobiusInverse_curve (hasDerivAt_halfPlaneBentArc a b α t) (ne_neg_I_of_im_nonneg (him t ht)))
  apply (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t ht => (hD t ht).hasDerivWithinAt)
  intro t ht
  have hnorm : 1 ≤ ‖f t + Complex.I‖ := by
    have he : 1 ≤ (f t + Complex.I).im := by rw [Complex.add_im, Complex.I_im]; linarith [him t ht]
    exact he.trans (Complex.im_le_norm _)
  have hv : ‖e (v t)‖ ≤ (K : ℝ) := by
    rw [e.norm_map]
    change ‖(2 * Complex.I * (q - x)) / (f t + Complex.I) ^ 2 * halfPlaneBentVelocity a b α t‖ ≤ _
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, norm_pow,
      norm_halfPlaneBentVelocity a b α t hd.le]
    have hsq : 1 ≤ ‖f t + Complex.I‖ ^ 2 := by nlinarith [norm_nonneg (f t + Complex.I)]
    exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hsq) hd.le
  exact_mod_cast hv

/-- The bent arc satisfies the support-disk certificate with the chosen
angle. The length-to-chord constant here may depend on the cut. -/
theorem exists_bishopSupportedCut_planeBentCrosscut {P : Set Plane} {x q z w : ℂ} {a b α : ℝ}
    (hq : q ≠ x) (hz : z ≠ q) (hw : w ≠ q) (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2)
    (ha : bishopMobius x q z = a) (hb : bishopMobius x q w = b)
    (hzF : Complex.orthonormalBasisOneI.repr z ∈ frontier P)
    (hwF : Complex.orthonormalBasisOneI.repr w ∈ frontier P)
    (hD : ball (Complex.orthonormalBasisOneI.repr x) ‖q - x‖ ⊆ P) :
    IsCrosscut P (planeBentCrosscut x q a b α) ∧
      ∃ M > 0, BishopSupportedCut P (planeBentCrosscut x q a b α) M (Real.sin α) := by
  let e := Complex.orthonormalBasisOneI.repr
  let γ := planeBentCrosscut x q a b α
  obtain ⟨hγ, hgeom, h₀, h₁⟩ := isCrosscut_planeBentCrosscut hq hz hw hab hα hαπ ha hb hzF hwF hD
  have hchord : 0 < dist (γ 0) (γ 1) := dist_pos.mpr (fun he => zero_ne_one
    (hγ.2.1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ he))
  let L := 2 * ‖q - x‖ * (2 * α * arcRadius a b α)
  have hL : 0 < L := by
    have hrad := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
    have hR := arcRadius_pos hab hα hαπ
    dsimp [L]
    positivity
  let M := L / dist (γ 0) (γ 1)
  have hM : M * dist (γ 0) (γ 1) = L := div_mul_cancel₀ _ hchord.ne'
  have hnorm {p : ℂ} {c : ℝ} (hp : p ≠ q) (he : bishopMobius x q p = c) : ‖p - x‖ = ‖q - x‖ :=
    (bishopMobius_im_eq_zero_iff hp).mp (he ▸ Complex.ofReal_im c)
  obtain ⟨v, hv, hd, hangle⟩ := planeBentCrosscut_radial_angle hq hab hα hαπ (t := 0) (Or.inl rfl)
  refine ⟨hγ, M, div_pos hL hchord, ⟨e x, ‖q - x‖⟩, hD, ?_, ?_, hgeom, ?_, ?_,
    v, hv, hd.hasDerivWithinAt, hangle.ge⟩
  · rw [h₀, EuclideanGeometry.mem_sphere, e.isometry.dist_eq, dist_eq_norm]
    exact hnorm hz ha
  · rw [h₁, EuclideanGeometry.mem_sphere, e.isometry.dist_eq, dist_eq_norm]
    exact hnorm hw hb
  · rcases planeBentCrosscut_mapsTo_sphere_or_segment hq hab hα hαπ with ⟨c, R, h⟩ | h
    · exact Or.inr ⟨⟨c, R⟩, h⟩
    · exact Or.inl h
  · rw [hM]
    exact lengthLE_planeBentCrosscut hab hα hαπ

/-- Two distinct contacts and a choice of pole on their support circle
give a cut with the prescribed endpoint angle. Either parametrization
order is allowed. -/
theorem exists_bentCrosscut_of_medialContacts {P : Set Plane} {x a b q : Plane} {α : ℝ}
    (ho : IsOpen P) (hproper : P ≠ univ) (hx : x ∈ P)
    (ha : a ∈ medialContacts P x) (hb : b ∈ medialContacts P x) (hab : a ≠ b)
    (hq : q ∈ sphere x (clearance P x)) (hqa : a ≠ q) (hqb : b ≠ q)
    (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    ∃ γ : Curve, IsCrosscut P γ ∧ (γ 0 = a ∧ γ 1 = b ∨ γ 0 = b ∧ γ 1 = a) ∧
      ∃ M > 0, BishopSupportedCut P γ M (Real.sin α) := by
  let e := Complex.orthonormalBasisOneI.repr
  let x' := e.symm x
  let q' := e.symm q
  let a' := e.symm a
  let b' := e.symm b
  have hr := clearance_pos ho hproper hx
  have hnorm (z : Plane) (hz : z ∈ sphere x (clearance P x)) : ‖e.symm z - x'‖ = clearance P x := by
    rw [← dist_eq_norm, e.symm.isometry.dist_eq]
    exact mem_sphere.mp hz
  have hq' : q' ≠ x' := by
    intro he
    have hn := hnorm q hq
    rw [show e.symm q = x' from he, sub_self, norm_zero] at hn
    exact hr.ne' hn.symm
  have ha' : a' ≠ q' := fun he => hqa (e.symm.injective he)
  have hb' : b' ≠ q' := fun he => hqb (e.symm.injective he)
  let f := bishopMobius x' q'
  have hreal {z : Plane} (hz : z ∈ sphere x (clearance P x)) (hne : e.symm z ≠ q') :
      f (e.symm z) = ((f (e.symm z)).re : ℂ) := by
    have him := (bishopMobius_im_eq_zero_iff hne).mpr ((hnorm z hz).trans (hnorm q hq).symm)
    exact Complex.ext (by simp) (by simpa using him)
  have hdistinct : (f a').re ≠ (f b').re := by
    intro he
    have heq : f a' = f b' := (hreal ha.2 ha').trans ((congrArg Complex.ofReal he).trans (hreal hb.2 hb').symm)
    have hab' : a' = b' := calc
      _ = bishopMobiusInverse x' q' (f a') := (bishopMobiusInverse_bishopMobius hq' ha').symm
      _ = bishopMobiusInverse x' q' (f b') := congrArg (bishopMobiusInverse x' q') heq
      _ = _ := bishopMobiusInverse_bishopMobius hq' hb'
    exact hab (e.symm.injective hab')
  have hball : ball (e x') ‖q' - x'‖ ⊆ P := by
    rw [hnorm q hq, e.apply_symm_apply]
    exact ball_clearance_subset P x
  have hcut {s t : Plane} (hs : s ∈ medialContacts P x) (ht : t ∈ medialContacts P x)
      (hsq : e.symm s ≠ q') (htq : e.symm t ≠ q') (hst : (f (e.symm s)).re < (f (e.symm t)).re) :
      ∃ γ, IsCrosscut P γ ∧ γ 0 = s ∧ γ 1 = t ∧ ∃ M > 0, BishopSupportedCut P γ M (Real.sin α) := by
    have hsF : e (e.symm s) ∈ frontier P := by simpa using hs.1
    have htF : e (e.symm t) ∈ frontier P := by simpa using ht.1
    have haS := hreal hs.2 hsq
    have hbS := hreal ht.2 htq
    let γ := planeBentCrosscut x' q' (f (e.symm s)).re (f (e.symm t)).re α
    obtain ⟨hγ, hcert⟩ := exists_bishopSupportedCut_planeBentCrosscut hq' hsq htq hst hα hαπ
      haS hbS hsF htF hball
    obtain ⟨_, _, h₀, h₁⟩ := isCrosscut_planeBentCrosscut hq' hsq htq hst hα hαπ haS hbS hsF htF hball
    exact ⟨γ, hγ, h₀.trans (e.apply_symm_apply s), h₁.trans (e.apply_symm_apply t), hcert⟩
  rcases lt_or_gt_of_ne hdistinct with h | h
  · obtain ⟨γ, hγ, h₀, h₁, hcert⟩ := hcut ha hb ha' hb' h
    exact ⟨γ, hγ, Or.inl ⟨h₀, h₁⟩, hcert⟩
  · obtain ⟨γ, hγ, h₀, h₁, hcert⟩ := hcut hb ha hb' ha' h
    exact ⟨γ, hγ, Or.inr ⟨h₀, h₁⟩, hcert⟩

end

end Mo510489
