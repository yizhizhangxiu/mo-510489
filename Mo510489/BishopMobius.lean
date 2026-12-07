import Mo510489.ArcParameters
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Mapping a medial disk to the upper half-plane -/

namespace Mo510489

open Set Complex
open scoped ComplexConjugate

noncomputable section

/-- The fractional linear map with pole `q` on the circle centered at
`x`. Its imaginary part is positive on the inside of the circle. -/
def bishopMobius (x q z : ℂ) : ℂ :=
  -Complex.I * (((z - x) + (q - x)) / (z - q))

theorem bishopMobius_im (x q z : ℂ) :
    (bishopMobius x q z).im = (‖q - x‖ ^ 2 - ‖z - x‖ ^ 2) / ‖z - q‖ ^ 2 := by
  rw [bishopMobius, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    neg_zero, zero_mul, zero_add, neg_mul, one_mul, Complex.div_re,
    Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

theorem bishopMobius_im_pos_iff {x q z : ℂ} (hz : z ≠ q) :
    0 < (bishopMobius x q z).im ↔ ‖z - x‖ < ‖q - x‖ := by
  rw [bishopMobius_im, div_pos_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz))),
    sub_pos, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem bishopMobius_im_eq_zero_iff {x q z : ℂ} (hz : z ≠ q) :
    (bishopMobius x q z).im = 0 ↔ ‖z - x‖ = ‖q - x‖ := by
  rw [bishopMobius_im, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))),
    sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), eq_comm]

/-- Separate the pole term so the derivative can be computed directly. -/
theorem bishopMobius_eq_inv {x q z : ℂ} (hz : z ≠ q) :
    bishopMobius x q z = -Complex.I - (2 * Complex.I * (q - x)) * (z - q)⁻¹ := by
  unfold bishopMobius
  field_simp [sub_ne_zero.mpr hz]
  ring

private theorem bishopMobius_add_I {x q z : ℂ} (hz : z ≠ q) :
    bishopMobius x q z + Complex.I = -(2 * Complex.I * (q - x)) / (z - q) := by
  rw [bishopMobius_eq_inv hz, div_eq_mul_inv]
  ring

def bishopMobiusInverse (x q w : ℂ) : ℂ := q - (2 * Complex.I * (q - x)) / (w + Complex.I)

theorem bishopMobiusInverse_ne_pole {x q w : ℂ} (hq : q ≠ x) (hw : w ≠ -Complex.I) :
    bishopMobiusInverse x q w ≠ q := by
  have hW : w + Complex.I ≠ 0 := fun h => hw (eq_neg_of_add_eq_zero_left h)
  have hC : 2 * Complex.I * (q - x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (sub_ne_zero.mpr hq)
  intro h
  exact (div_ne_zero hC hW) (sub_eq_self.mp h)

theorem bishopMobiusInverse_bishopMobius {x q z : ℂ} (hq : q ≠ x) (hz : z ≠ q) :
    bishopMobiusInverse x q (bishopMobius x q z) = z := by
  have hC : 2 * Complex.I * (q - x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (sub_ne_zero.mpr hq)
  unfold bishopMobiusInverse
  rw [bishopMobius_add_I hz]
  field_simp [hC, sub_ne_zero.mpr hz]
  ring

theorem bishopMobius_bishopMobiusInverse {x q w : ℂ} (hq : q ≠ x) (hw : w ≠ -Complex.I) :
    bishopMobius x q (bishopMobiusInverse x q w) = w := by
  have hW : w + Complex.I ≠ 0 := fun h => hw (eq_neg_of_add_eq_zero_left h)
  have hC : 2 * Complex.I * (q - x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (sub_ne_zero.mpr hq)
  apply add_right_cancel (b := Complex.I)
  rw [bishopMobius_add_I (bishopMobiusInverse_ne_pole hq hw), bishopMobiusInverse]
  field_simp [hC, hW]
  ring

theorem bishopMobius_image_ball {x q : ℂ} (hq : q ≠ x) :
    bishopMobius x q '' Metric.ball x ‖q - x‖ = {w | 0 < w.im} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hp : z ≠ q := by
      intro he
      have h := Metric.mem_ball.mp hz
      rw [he, dist_eq_norm] at h
      exact (lt_irrefl _ h)
    exact (bishopMobius_im_pos_iff hp).mpr (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
  · intro hw
    have hne : w ≠ -Complex.I := by
      change 0 < w.im at hw
      rintro rfl
      norm_num at hw
    let z := bishopMobiusInverse x q w
    have he : bishopMobius x q z = w := bishopMobius_bishopMobiusInverse hq hne
    refine ⟨z, Metric.mem_ball.mpr ?_, he⟩
    rw [dist_eq_norm, ← bishopMobius_im_pos_iff (bishopMobiusInverse_ne_pole hq hne), he]
    exact hw

theorem bishopMobius_image_sphere_sdiff_pole {x q : ℂ} (hq : q ≠ x) :
    bishopMobius x q '' (Metric.sphere x ‖q - x‖ \ {q}) = {w | w.im = 0} := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hzne⟩, rfl⟩
    exact (bishopMobius_im_eq_zero_iff hzne).mpr (by simpa [Metric.mem_sphere, dist_eq_norm] using hz)
  · intro hw
    have hne : w ≠ -Complex.I := by
      change w.im = 0 at hw
      rintro rfl
      norm_num at hw
    let z := bishopMobiusInverse x q w
    have he : bishopMobius x q z = w := bishopMobius_bishopMobiusInverse hq hne
    have hz : z ≠ q := bishopMobiusInverse_ne_pole hq hne
    have hs : z ∈ Metric.sphere x ‖q - x‖ := by
      rw [Metric.mem_sphere, dist_eq_norm, ← bishopMobius_im_eq_zero_iff hz, he]
      exact hw
    exact ⟨z, ⟨hs, hz⟩, he⟩

/-- Exact chord distortion in terms of the two distances to the pole. -/
theorem dist_bishopMobius {x q z w : ℂ} (hz : z ≠ q) (hw : w ≠ q) :
    dist (bishopMobius x q z) (bishopMobius x q w) =
      2 * ‖q - x‖ * dist z w / (dist z q * dist w q) := by
  have he : bishopMobius x q z - bishopMobius x q w =
      (2 * Complex.I * (q - x)) * (z - w) / ((z - q) * (w - q)) := by
    rw [bishopMobius_eq_inv hz, bishopMobius_eq_inv hw]
    field_simp [sub_ne_zero.mpr hz, sub_ne_zero.mpr hw]
    ring
  rw [dist_eq_norm, he, norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_two, Complex.norm_I, mul_one]
  simp only [dist_eq_norm]

theorem dist_bishopMobius_le_of_awayFromPole {x q z w : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hz : δ ≤ dist z q) (hw : δ ≤ dist w q) :
    dist (bishopMobius x q z) (bishopMobius x q w) ≤ (2 * ‖q - x‖ / δ ^ 2) * dist z w := by
  have hdz := hδ.trans_le hz
  have hdw := hδ.trans_le hw
  rw [dist_bishopMobius (dist_pos.mp hdz) (dist_pos.mp hdw), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ)
  simpa only [pow_two] using mul_le_mul hz hw hδ.le hdz.le

/-- The complex derivative of the disk normalization at a non-pole point. -/
def bishopMobiusDeriv (x q z : ℂ) : ℂ := (2 * Complex.I * (q - x)) / (z - q) ^ 2

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_bishopMobius {x q z : ℂ} (hz : z ≠ q) :
    HasDerivAt (bishopMobius x q) (bishopMobiusDeriv x q z) z := by
  have hd : HasDerivAt (fun w : ℂ => w - q) 1 z := (hasDerivAt_id z).sub_const q
  have hi := hd.inv (sub_ne_zero.mpr hz)
  have hf := (hi.const_mul (2 * Complex.I * (q - x))).const_sub (-Complex.I)
  have hf' : HasDerivAt (fun w : ℂ => -Complex.I - (2 * Complex.I * (q - x)) * (w - q)⁻¹)
      (bishopMobiusDeriv x q z) z := by
    convert! hf using 1
    simp [bishopMobiusDeriv, div_eq_mul_inv]
  apply hf'.congr_of_eventuallyEq
  have hnb : ∀ᶠ w in nhds z, w ∈ ({q} : Set ℂ)ᶜ :=
    isClosed_singleton.isOpen_compl.mem_nhds hz
  exact hnb.mono fun _ hw => bishopMobius_eq_inv hw

theorem bishopMobiusDeriv_ne_zero {x q z : ℂ} (hq : q ≠ x) (hz : z ≠ q) :
    bishopMobiusDeriv x q z ≠ 0 := by
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (sub_ne_zero.mpr hq))
    (pow_ne_zero _ (sub_ne_zero.mpr hz))

theorem norm_bishopMobiusDeriv (x q z : ℂ) :
    ‖bishopMobiusDeriv x q z‖ = 2 * ‖q - x‖ / ‖z - q‖ ^ 2 := by
  simp [bishopMobiusDeriv, norm_pow]

set_option backward.isDefEq.respectTransparency false in
/-- Applying the normalization to a real-parametrized curve multiplies
the tangent by its complex derivative. -/
theorem hasDerivAt_bishopMobius_curve {γ : ℝ → ℂ} {t : ℝ} {v x q : ℂ}
    (hγ : HasDerivAt γ v t) (ht : γ t ≠ q) :
    HasDerivAt (fun s => bishopMobius x q (γ s)) (bishopMobiusDeriv x q (γ t) * v) t := by
  have h := ((hasDerivAt_bishopMobius (x := x) ht).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ
  convert! h using 1
  rw [mul_comm]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_bishopMobiusInverse_curve {γ : ℝ → ℂ} {t : ℝ} {v x q : ℂ}
    (hγ : HasDerivAt γ v t) (ht : γ t ≠ -Complex.I) :
    HasDerivAt (fun s => bishopMobiusInverse x q (γ s))
      (((2 * Complex.I * (q - x)) / (γ t + Complex.I) ^ 2) * v) t := by
  let C : ℂ := 2 * Complex.I * (q - x)
  have hW : γ t + Complex.I ≠ 0 := fun h => ht (eq_neg_of_add_eq_zero_left h)
  have hs : HasDerivAt (fun w : ℂ => w + Complex.I) 1 (γ t) := (hasDerivAt_id _).add_const _
  have hf : HasDerivAt (bishopMobiusInverse x q) (C / (γ t + Complex.I) ^ 2) (γ t) := by
    convert! ((hs.inv hW).const_mul C).const_sub q using 1
    simp [div_eq_mul_inv]
  have h := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ
  convert! h using 1
  rw [mul_comm]
  rfl

/-- A nondegenerate Möbius normalization preserves the ratio of two
tangents at the same point, hence their relative angle. -/
theorem bishopMobius_tangent_ratio {x q z v w : ℂ} (hq : q ≠ x) (hz : z ≠ q) :
    (bishopMobiusDeriv x q z * v) / (bishopMobiusDeriv x q z * w) = v / w := by
  by_cases hw : w = 0
  · simp [hw]
  · field_simp [bishopMobiusDeriv_ne_zero hq hz, hw]

/-- The absolute sine of the normalized tangent's angle with the real
axis. It is unchanged by reversal of the tangent. -/
def bishopTangentSine (x q z v : ℂ) : ℝ :=
  |(bishopMobiusDeriv x q z * v).im| / ‖bishopMobiusDeriv x q z * v‖

theorem bishopTangentSine_mem_Icc (x q z v : ℂ) : bishopTangentSine x q z v ∈ Icc 0 1 := by
  let w := bishopMobiusDeriv x q z * v
  change |w.im| / ‖w‖ ∈ Icc 0 1
  refine ⟨div_nonneg (abs_nonneg _) (norm_nonneg _), ?_⟩
  by_cases hw : w = 0
  · simp [hw]
  · exact (div_le_one (norm_pos_iff.mpr hw)).mpr (Complex.abs_im_le_norm w)

theorem bishopTangentSine_neg (x q z v : ℂ) :
    bishopTangentSine x q z (-v) = bishopTangentSine x q z v := by
  rw [bishopTangentSine, bishopTangentSine, mul_neg, Complex.neg_im, abs_neg, norm_neg]

private theorem bishopMobiusDeriv_radius_re_eq_zero {x q z : ℂ} (hz : z ≠ q)
    (hs : ‖z - x‖ = ‖q - x‖) : (bishopMobiusDeriv x q z * (z - x)).re = 0 := by
  let a := z - x
  let b := q - x
  let u := z - q
  have hu : u ≠ 0 := sub_ne_zero.mpr hz
  have hdiff : u = a - b := by dsimp [u, a, b]; ring
  have hab : a * conj a = b * conj b := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.sq_norm, ← Complex.sq_norm, hs]
  have hprod : a * b * (normSq u : ℂ) = -(normSq a : ℂ) * u ^ 2 := by
    calc
      _ = a * b * (u * conj u) := by rw [Complex.mul_conj]
      _ = u * (b * (a * conj a) - a * (b * conj b)) := by
        rw [hdiff, map_sub]
        ring
      _ = _ := by rw [← hab, Complex.mul_conj, hdiff]; ring
  have hn : normSq u ≠ 0 := fun h => hu (Complex.normSq_eq_zero.mp h)
  have hval : bishopMobiusDeriv x q z * (z - x) =
      (((-(2 * normSq a) / normSq u : ℝ) : ℂ)) * Complex.I := by
    change (2 * Complex.I * b) / u ^ 2 * a = _
    have hn' : (normSq u : ℂ) ≠ 0 := by exact_mod_cast hn
    calc
      _ = 2 * Complex.I * (a * b * (normSq u : ℂ)) / (u ^ 2 * (normSq u : ℂ)) := by
        field_simp [hu, hn']
      _ = _ := by
        rw [hprod]
        push_cast
        field_simp [hu, hn']
  rw [hval, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private theorem abs_div_re_div_norm_of_re_eq_zero {w n : ℂ} (hn : n ≠ 0) (he : n.re = 0) :
    |(w / n).re| / ‖w / n‖ = |w.im| / ‖w‖ := by
  have hnorm : ‖n‖ = |n.im| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [Complex.sq_norm, Complex.normSq_apply, he, zero_mul, zero_add, sq_abs, pow_two]
  have hnpos := norm_pos_iff.mpr hn
  rw [Complex.div_re, he, mul_zero, zero_div, zero_add, abs_div, abs_mul,
    abs_of_nonneg (Complex.normSq_nonneg _), norm_div, Complex.normSq_eq_norm_sq, ← hnorm]
  by_cases hw : w = 0
  · simp [hw]
  · field_simp [hnpos.ne', norm_ne_zero_iff.mpr hw]

/-- On the support circle, the normalized angle with the real axis equals
the absolute radial projection of the original unit tangent. -/
theorem bishopTangentSine_eq_radialProjection {x q z v : ℂ} (hq : q ≠ x) (hz : z ≠ q)
    (hs : ‖z - x‖ = ‖q - x‖) :
    bishopTangentSine x q z v = |(v * conj (z - x)).re| / (‖v‖ * ‖z - x‖) := by
  let a := z - x
  let L := bishopMobiusDeriv x q z
  have ha : 0 < ‖a‖ := hs.symm ▸ norm_pos_iff.mpr (sub_ne_zero.mpr hq)
  have hLn := mul_ne_zero (bishopMobiusDeriv_ne_zero hq hz) (norm_ne_zero_iff.mp ha.ne')
  have hre := bishopMobiusDeriv_radius_re_eq_zero hz hs
  have hangle := abs_div_re_div_norm_of_re_eq_zero (w := L * v) hLn hre
  rw [bishopMobius_tangent_ratio (v := v) (w := a) hq hz] at hangle
  change _ / _ = bishopTangentSine x q z v at hangle
  rw [← hangle, Complex.div_re, ← add_div, abs_div, abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq, norm_div]
  have he : v.re * a.re + v.im * a.im = (v * conj a).re := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [he]
  by_cases hv : v = 0
  · simp [hv, a]
  · change |(v * conj a).re| / ‖a‖ ^ 2 / (‖v‖ / ‖a‖) = |(v * conj a).re| / (‖v‖ * ‖a‖)
    field_simp [ha.ne', norm_ne_zero_iff.mpr hv]

/-- The angle depends continuously on the support center, pole, point
and nonzero tangent, provided the point stays off the pole. -/
theorem continuousOn_bishopTangentSine :
    ContinuousOn (fun p : ℂ × ℂ × ℂ × ℂ => bishopTangentSine p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p : ℂ × ℂ × ℂ × ℂ | p.2.1 ≠ p.1 ∧ p.2.2.1 ≠ p.2.1 ∧ p.2.2.2 ≠ 0} := by
  let S : Set (ℂ × ℂ × ℂ × ℂ) := {p | p.2.1 ≠ p.1 ∧ p.2.2.1 ≠ p.2.1 ∧ p.2.2.2 ≠ 0}
  let T (p : ℂ × ℂ × ℂ × ℂ) := bishopMobiusDeriv p.1 p.2.1 p.2.2.1 * p.2.2.2
  have hT : ContinuousOn T S := by
    unfold T bishopMobiusDeriv
    refine (ContinuousOn.div (by fun_prop) (by fun_prop) ?_).mul (by fun_prop)
    exact fun p hp => pow_ne_zero _ (sub_ne_zero.mpr hp.2.1)
  have hne : ∀ p ∈ S, ‖T p‖ ≠ 0 := fun p hp =>
    norm_ne_zero_iff.mpr (mul_ne_zero (bishopMobiusDeriv_ne_zero hp.1 hp.2.1) hp.2.2)
  exact ((Complex.continuous_im.comp_continuousOn hT).abs).div hT.norm hne

end

end Mo510489
