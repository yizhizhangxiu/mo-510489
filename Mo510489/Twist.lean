import Mo510489.Geometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The metric estimate for the logarithmic radial twist

This treats an arbitrary 1-Lipschitz angle function. The choice of angles
sending a given unbounded complement into the desired configuration is separate.
-/

namespace Mo510489

noncomputable section

open OMA.S_mo_510489

/-- Multiplying by a unit complex number rotates each circle independently.
Mathlib defines `Real.log 0 = 0`; the factor `z` makes the twist fix zero. -/
def radialTwist (φ : ℝ → ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp (Complex.I * (φ (Real.log ‖z‖) : ℂ))

@[simp] theorem norm_radialTwist (φ : ℝ → ℝ) (z : ℂ) : ‖radialTwist φ z‖ = ‖z‖ := by
  simp [radialTwist, Complex.norm_exp_I_mul_ofReal]

private theorem phase_dist_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have he : Complex.exp (Complex.I * (a : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  rw [he, ← mul_sub_one, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

private theorem radialTwist_bound_of_norm_le (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ)
    (z w : ℂ) (hle : ‖w‖ ≤ ‖z‖) :
    ‖radialTwist φ z - radialTwist φ w‖ ≤ 2 * ‖z - w‖ := by
  by_cases hw : w = 0
  · subst w
    simpa [radialTwist, norm_mul, Complex.norm_exp_I_mul_ofReal] using
      (show ‖z‖ ≤ 2 * ‖z‖ by linarith [norm_nonneg z])
  let a := φ (Real.log ‖z‖)
  let b := φ (Real.log ‖w‖)
  let u := Complex.exp (Complex.I * (a : ℂ))
  let v := Complex.exp (Complex.I * (b : ℂ))
  have hu : ‖u‖ = 1 := Complex.norm_exp_I_mul_ofReal a
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hzpos : 0 < ‖z‖ := hwpos.trans_le hle
  have hlog : Real.log ‖w‖ ≤ Real.log ‖z‖ := Real.log_le_log hwpos hle
  have hangle : |a - b| ≤ Real.log ‖z‖ - Real.log ‖w‖ := by
    have hd := hφ.dist_le_mul (Real.log ‖z‖) (Real.log ‖w‖)
    simpa [a, b, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlog)] using hd
  have hratio : ‖w‖ * (Real.log ‖z‖ - Real.log ‖w‖) ≤ ‖z‖ - ‖w‖ := by
    rw [← Real.log_div hzpos.ne' hwpos.ne']
    calc
      _ ≤ ‖w‖ * (‖z‖ / ‖w‖ - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hzpos hwpos)) hwpos.le
      _ = ‖z‖ - ‖w‖ := by field_simp
  calc
    ‖radialTwist φ z - radialTwist φ w‖ = ‖(z - w) * u + w * (u - v)‖ := by
      change ‖z * u - w * v‖ = _
      congr 1
      ring
    _ ≤ ‖(z - w) * u‖ + ‖w * (u - v)‖ := norm_add_le _ _
    _ = ‖z - w‖ + ‖w‖ * ‖u - v‖ := by rw [norm_mul, norm_mul, hu, mul_one]
    _ ≤ ‖z - w‖ + ‖w‖ * (Real.log ‖z‖ - Real.log ‖w‖) :=
      add_le_add_right (mul_le_mul_of_nonneg_left ((phase_dist_le a b).trans hangle) hwpos.le) _
    _ ≤ ‖z - w‖ + (‖z‖ - ‖w‖) := add_le_add_right hratio _
    _ ≤ 2 * ‖z - w‖ := by linarith [norm_sub_norm_le z w]

/-- The forward radial twist has Lipschitz constant at most 2. -/
theorem lipschitz_radialTwist {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) :
    LipschitzWith 2 (radialTwist φ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  simp only [dist_eq_norm, NNReal.coe_ofNat]
  rcases le_total ‖w‖ ‖z‖ with h | h
  · exact radialTwist_bound_of_norm_le φ hφ z w h
  · simpa only [norm_sub_rev] using radialTwist_bound_of_norm_le φ hφ w z h

private theorem radialTwist_neg_radialTwist (φ : ℝ → ℝ) (z : ℂ) :
    radialTwist (-φ) (radialTwist φ z) = z := by
  rw [radialTwist, norm_radialTwist]
  rw [show (-φ) (Real.log ‖z‖) = -(φ (Real.log ‖z‖)) from rfl]
  rw [radialTwist]
  rw [mul_assoc, ← Complex.exp_add, Complex.ofReal_neg, mul_neg, add_neg_cancel,
    Complex.exp_zero, mul_one]

/-- The twist and its inverse form a homeomorphism of the complex plane. -/
def radialTwistHomeomorph (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) : ℂ ≃ₜ ℂ where
  toFun := radialTwist φ
  invFun := radialTwist (-φ)
  left_inv := radialTwist_neg_radialTwist φ
  right_inv z := by simpa using radialTwist_neg_radialTwist (-φ) z
  continuous_toFun := (lipschitz_radialTwist hφ).continuous
  continuous_invFun := (lipschitz_radialTwist hφ.neg).continuous

/-- Transfer the metric bound to the exact `Plane` used by the statement. -/
theorem exists_plane_radialTwist (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) :
    ∃ e : Plane ≃ₜ Plane, LipschitzWith 2 e ∧ LipschitzWith 2 e.symm ∧
      ∀ z, Complex.orthonormalBasisOneI.repr.symm (e z) =
        radialTwist φ (Complex.orthonormalBasisOneI.repr.symm z) := by
  let i := Complex.orthonormalBasisOneI.repr.symm
  let twist := radialTwistHomeomorph φ hφ
  refine ⟨i.toHomeomorph.trans (twist.trans i.symm.toHomeomorph), ?_, ?_, ?_⟩
  · change LipschitzWith 2 (fun z : Plane => i.symm (radialTwist φ (i z)))
    simpa only [one_mul, mul_one, Function.comp_def] using
      i.symm.isometry.lipschitz.comp ((lipschitz_radialTwist hφ).comp i.isometry.lipschitz)
  · change LipschitzWith 2 (fun z : Plane => i.symm (radialTwist (-φ) (i z)))
    simpa only [one_mul, mul_one, Function.comp_def] using
      i.symm.isometry.lipschitz.comp ((lipschitz_radialTwist hφ.neg).comp i.isometry.lipschitz)
  · intro z
    change i (i.symm (radialTwist φ (i z))) = _
    exact i.apply_symm_apply _

end

end Mo510489
