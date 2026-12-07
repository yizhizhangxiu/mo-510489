import Mo510489.PolygonWinding
import Mathlib.Analysis.Complex.Convex

/-!
# Winding of an axis-aligned rectangle

We use the logarithm increments of the four counterclockwise sides. Their
sum is one period of the exponential inside the rectangle and zero outside.
-/

namespace Mo510489

open Set

noncomputable section

/-- Counterclockwise sum of the logarithmic increments of a rectangle. -/
def rectangleLog (p : ℂ) (x₀ x₁ y₀ y₁ : ℝ) : ℂ :=
  edgeLog p ⟨x₀, y₀⟩ ⟨x₁, y₀⟩ + edgeLog p ⟨x₁, y₀⟩ ⟨x₁, y₁⟩ +
    edgeLog p ⟨x₁, y₁⟩ ⟨x₀, y₁⟩ + edgeLog p ⟨x₀, y₁⟩ ⟨x₀, y₀⟩

private theorem im_edgeQuotient_pos {p a b : ℂ}
    (h : 0 < (b.im - p.im) * (a.re - p.re) - (b.re - p.re) * (a.im - p.im)) :
    0 < ((b - p) / (a - p)).im := by
  have ha : a - p ≠ 0 := by
    intro he
    have ha := sub_eq_zero.mp he
    simp [ha] at h
  rw [Complex.div_im, ← sub_div]
  exact div_pos h (Complex.normSq_pos.mpr ha)

private theorem edgeLog_im_mem_Ioo {p a b : ℂ} (h : 0 < ((b - p) / (a - p)).im) :
    (edgeLog p a b).im ∈ Ioo 0 Real.pi := by
  rw [edgeLog, Complex.log_im]
  exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le) (fun he =>
    h.ne' (Complex.arg_eq_zero_iff.mp he.symm).2),
    Complex.arg_lt_pi_iff.mpr (Or.inr h.ne')⟩

private theorem exp_edgeLog {p a b : ℂ} (ha : a - p ≠ 0) (hb : b - p ≠ 0) :
    Complex.exp (edgeLog p a b) = (b - p) / (a - p) :=
  Complex.exp_log (div_ne_zero hb ha)

/-- The rectangle winds once counterclockwise about a strictly interior point. -/
theorem rectangleLog_eq_period_of_inside {p : ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (hx : p.re ∈ Ioo x₀ x₁) (hy : p.im ∈ Ioo y₀ y₁) :
    rectangleLog p x₀ x₁ y₀ y₁ = 2 * (Real.pi : ℂ) * Complex.I := by
  let a : ℂ := ⟨x₀, y₀⟩
  let b : ℂ := ⟨x₁, y₀⟩
  let c : ℂ := ⟨x₁, y₁⟩
  let d : ℂ := ⟨x₀, y₁⟩
  have hab : 0 < ((b - p) / (a - p)).im := by
    apply im_edgeQuotient_pos
    change 0 < (y₀ - p.im) * (x₀ - p.re) - (x₁ - p.re) * (y₀ - p.im)
    have e := mul_pos (sub_pos.mpr (hx.1.trans hx.2)) (sub_pos.mpr hy.1)
    nlinarith only [e]
  have hbc : 0 < ((c - p) / (b - p)).im := by
    apply im_edgeQuotient_pos
    change 0 < (y₁ - p.im) * (x₁ - p.re) - (x₁ - p.re) * (y₀ - p.im)
    have e := mul_pos (sub_pos.mpr (hy.1.trans hy.2)) (sub_pos.mpr hx.2)
    nlinarith only [e]
  have hcd : 0 < ((d - p) / (c - p)).im := by
    apply im_edgeQuotient_pos
    change 0 < (y₁ - p.im) * (x₁ - p.re) - (x₀ - p.re) * (y₁ - p.im)
    have e := mul_pos (sub_pos.mpr (hx.1.trans hx.2)) (sub_pos.mpr hy.2)
    nlinarith only [e]
  have hda : 0 < ((a - p) / (d - p)).im := by
    apply im_edgeQuotient_pos
    change 0 < (y₀ - p.im) * (x₀ - p.re) - (x₀ - p.re) * (y₁ - p.im)
    have e := mul_pos (sub_pos.mpr (hy.1.trans hy.2)) (sub_pos.mpr hx.1)
    nlinarith only [e]
  have ha : a - p ≠ 0 := by
    intro he
    have hre := congrArg Complex.re (sub_eq_zero.mp he)
    exact hx.1.ne hre
  have hb : b - p ≠ 0 := by
    intro he
    have hre := congrArg Complex.re (sub_eq_zero.mp he)
    exact hx.2.ne' hre
  have hc : c - p ≠ 0 := by
    intro he
    have hre := congrArg Complex.re (sub_eq_zero.mp he)
    exact hx.2.ne' hre
  have hd : d - p ≠ 0 := by
    intro he
    have hre := congrArg Complex.re (sub_eq_zero.mp he)
    exact hx.1.ne hre
  have hexp : Complex.exp (rectangleLog p x₀ x₁ y₀ y₁) = 1 := by
    change Complex.exp (edgeLog p a b + edgeLog p b c + edgeLog p c d + edgeLog p d a) = _
    simp only [Complex.exp_add, exp_edgeLog ha hb, exp_edgeLog hb hc,
      exp_edgeLog hc hd, exp_edgeLog hd ha]
    field_simp [ha, hb, hc, hd]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have hIm₁ : 0 < (rectangleLog p x₀ x₁ y₀ y₁).im := by
    change 0 < (edgeLog p a b + edgeLog p b c + edgeLog p c d + edgeLog p d a).im
    simp only [Complex.add_im]
    linarith only [(edgeLog_im_mem_Ioo hab).1, (edgeLog_im_mem_Ioo hbc).1,
      (edgeLog_im_mem_Ioo hcd).1, (edgeLog_im_mem_Ioo hda).1]
  have hIm₂ : (rectangleLog p x₀ x₁ y₀ y₁).im < 4 * Real.pi := by
    change (edgeLog p a b + edgeLog p b c + edgeLog p c d + edgeLog p d a).im < _
    simp only [Complex.add_im]
    linarith only [(edgeLog_im_mem_Ioo hab).2, (edgeLog_im_mem_Ioo hbc).2,
      (edgeLog_im_mem_Ioo hcd).2, (edgeLog_im_mem_Ioo hda).2]
  have hkIm : (rectangleLog p x₀ x₁ y₀ y₁).im = (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
  have h₁ : 0 < (k : ℝ) := by
    rw [hkIm] at hIm₁
    exact pos_of_mul_pos_left hIm₁ Real.two_pi_pos.le
  have h₂ : (k : ℝ) < 2 := by
    rw [hkIm] at hIm₂
    by_contra! hn
    have h := mul_le_mul_of_nonneg_right hn Real.two_pi_pos.le
    linarith
  have h₁' : (0 : ℤ) < k := by exact_mod_cast h₁
  have h₂' : k < (2 : ℤ) := by exact_mod_cast h₂
  rw [hk, show k = 1 by omega, Int.cast_one, one_mul]

private theorem quadrilateralLog_eq_zero_of_convex {U : Set ℂ} (hU : IsOpen U)
    (hconv : Convex ℝ U) {p a b c d : ℂ} (hp : p ∉ U)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U) :
    edgeLog p a b + edgeLog p b c + edgeLog p c d + edgeLog p d a = 0 := by
  have : ContractibleSpace U := hconv.contractibleSpace ⟨a, ha⟩
  have hsc : IsSimplyConnected U := inferInstanceAs (SimplyConnectedSpace U)
  obtain ⟨F, hF, hexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hU
    (g := fun z => z - p) (continuous_id.sub continuous_const).continuousOn (by
      rintro ⟨z, hz, he⟩
      exact hp ((sub_eq_zero.mp he) ▸ hz))
  have h (u v : ℂ) (hu : u ∈ U) (hv : v ∈ U) : edgeLog p u v = F v - F u :=
    edgeLog_eq_sub_of_continuous_log hF (fun _ hz => hexp hz) hp (hconv.segment_subset hu hv)
  rw [h a b ha hb, h b c hb hc, h c d hc hd, h d a hd ha]
  ring

/-- If a coordinate strictly separates the point from the rectangle, the
boundary has zero logarithmic increment about the point. -/
theorem rectangleLog_eq_zero_of_outside {p : ℂ} {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (h : p.re < x₀ ∨ x₁ < p.re ∨ p.im < y₀ ∨ y₁ < p.im) :
    rectangleLog p x₀ x₁ y₀ y₁ = 0 := by
  unfold rectangleLog
  rcases h with h | h | h | h
  · exact quadrilateralLog_eq_zero_of_convex (isOpen_lt continuous_const Complex.continuous_re)
      (convex_halfSpace_re_gt p.re) (lt_irrefl p.re) h (h.trans_le hx) (h.trans_le hx) h
  · exact quadrilateralLog_eq_zero_of_convex (isOpen_lt Complex.continuous_re continuous_const)
      (convex_halfSpace_re_lt p.re) (lt_irrefl p.re) (hx.trans_lt h) h h (hx.trans_lt h)
  · exact quadrilateralLog_eq_zero_of_convex (isOpen_lt continuous_const Complex.continuous_im)
      (convex_halfSpace_im_gt p.im) (lt_irrefl p.im) h h (h.trans_le hy) (h.trans_le hy)
  · exact quadrilateralLog_eq_zero_of_convex (isOpen_lt Complex.continuous_im continuous_const)
      (convex_halfSpace_im_lt p.im) (lt_irrefl p.im) (hy.trans_lt h) (hy.trans_lt h) h h

end

end Mo510489
