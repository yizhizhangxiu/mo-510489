import Mo510489.BishopCrescentExtension

/-!
# Bi-Lipschitz maps under matched changes of pole

If a plane map sends p to q, changing the source and target coordinates
by z ↦ 1/(z-p) and w ↦ 1/(w-q) preserves a global quantitative bound.
The constants depend on the initial bi-Lipschitz distortion alone.
-/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489

private noncomputable def conjugateAt (f : ℂ → ℂ) (p z : ℂ) : ℂ :=
  (f (z⁻¹ + p) - f p)⁻¹

private theorem conjugateAt_lipschitz (f : ℂ ≃ₜ ℂ) (p : ℂ) {L K : ℝ≥0}
    (hf : LipschitzWith L f) (hi : LipschitzWith K f.symm) :
    LipschitzWith (L*K^2) (conjugateAt f p) := by
  let g (z : ℂ) := f (z+p) - f p
  have hg (z t : ℂ) : dist (g z) (g t) ≤ (L:ℝ)*dist z t := by
    simpa only [g,dist_sub_right,dist_add_right] using hf.dist_le_mul (z+p) (t+p)
  have hc (z : ℂ) : ‖z‖ ≤ (K:ℝ)*‖g z‖ := by
    have h := hi.dist_le_mul (f (z+p)) (f p)
    simpa only [Homeomorph.symm_apply_apply,dist_eq_norm,add_sub_cancel_right,g] using h
  have hn {z : ℂ} (hz : z ≠ 0) : g z ≠ 0 := by
    intro he
    have h := congrArg f.symm (sub_eq_zero.mp he)
    simp at h
    exact hz h
  have hratio {z : ℂ} (hz : z ≠ 0) : ‖z‖ / ‖g z‖ ≤ K :=
    (div_le_iff₀ (norm_pos_iff.mpr (hn hz))).mpr (hc z)
  have hLK : (1:ℝ) ≤ (L:ℝ)*K := by
    have h := hg 1 0
    have h₀ : g 0 = 0 := by simp [g]
    rw [h₀,dist_zero_right,dist_zero_right,norm_one,mul_one] at h
    have h' := (hc 1).trans (mul_le_mul_of_nonneg_left h K.coe_nonneg)
    simpa only [norm_one,mul_comm (K:ℝ)] using h'
  have hKL : (K:ℝ) ≤ (L:ℝ)*K^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hLK K.coe_nonneg]
  have hzero (z : ℂ) : ‖conjugateAt f p z‖ ≤ (L:ℝ)*K^2*‖z‖ := by
    by_cases hz : z = 0
    · simp [hz,conjugateAt]
    have hr := hratio (inv_ne_zero hz)
    rw [norm_inv] at hr
    change ‖(g z⁻¹)⁻¹‖ ≤ _
    rw [norm_inv]
    calc
      _ = (‖z‖⁻¹ / ‖g z⁻¹‖) * ‖z‖ := by field_simp [norm_ne_zero_iff.mpr hz]
      _ ≤ (K:ℝ) * ‖z‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hKL (norm_nonneg _)
  have h₀ : conjugateAt f p 0 = 0 := by simp [conjugateAt]
  apply LipschitzWith.of_dist_le_mul
  intro z t
  push_cast
  by_cases hz : z = 0
  · simpa only [hz,h₀,dist_zero_left] using hzero t
  by_cases ht : t = 0
  · simpa only [ht,h₀,dist_zero_right] using hzero z
  have hx := inv_ne_zero hz
  have hy := inv_ne_zero ht
  have hnx := norm_pos_iff.mpr (hn hx)
  have hny := norm_pos_iff.mpr (hn hy)
  have hd : dist z⁻¹ t⁻¹ = dist z t * (‖z⁻¹‖ * ‖t⁻¹‖) := by
    rw [dist_inv_inv₀ hz ht,norm_inv,norm_inv]
    ring
  change dist (g z⁻¹)⁻¹ (g t⁻¹)⁻¹ ≤ _
  rw [dist_inv_inv₀ (hn hx) (hn hy)]
  calc
    _ ≤ (L:ℝ)*dist z⁻¹ t⁻¹ / (‖g z⁻¹‖ * ‖g t⁻¹‖) :=
      div_le_div_of_nonneg_right (hg _ _) (by positivity)
    _ = (L:ℝ)*dist z t * ((‖z⁻¹‖/‖g z⁻¹‖)*(‖t⁻¹‖/‖g t⁻¹‖)) := by rw [hd]; ring
    _ ≤ (L:ℝ)*dist z t * ((K:ℝ)*K) := by
      gcongr
      · exact hratio hx
      · exact hratio hy
    _ = _ := by ring

private theorem conjugateAt_inverse (f : ℂ ≃ₜ ℂ) (p z : ℂ) :
    conjugateAt f.symm (f p) (conjugateAt f p z) = z := by
  simp [conjugateAt]

/-- Inversion coordinates with a specified pole. The value assigned to
the pole is zero, which makes the identity below valid there as well. -/
noncomputable def poleInversion (p z : Plane) : Plane :=
  let e := Complex.orthonormalBasisOneI.repr
  e ((e.symm z - e.symm p)⁻¹)

/-- Matched changes of pole produce a global plane homeomorphism with
forward bound L*K² and inverse bound K*L². No diameter or pole clearance
appears in either bound. The last identity transports domains and boundaries. -/
theorem exists_bilipschitz_pole_conjugate (F : Plane ≃ₜ Plane) (p : Plane) {L K : ℝ≥0}
    (hF : LipschitzWith L F) (hI : LipschitzWith K F.symm) :
    ∃ H : Plane ≃ₜ Plane, LipschitzWith (L*K^2) H ∧ LipschitzWith (K*L^2) H.symm ∧
      ∀ z, H (poleInversion p z) = poleInversion (F p) (F z) := by
  let e := Complex.orthonormalBasisOneI.repr
  let f := e.toHomeomorph.trans (F.trans e.symm.toHomeomorph)
  have hf : LipschitzWith L f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (e.symm (F (e x))) (e.symm (F (e y))) ≤ _
    rw [e.symm.isometry.dist_eq]
    simpa only [e.isometry.dist_eq] using hF.dist_le_mul (e x) (e y)
  have hi : LipschitzWith K f.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (e.symm (F.symm (e x))) (e.symm (F.symm (e y))) ≤ _
    rw [e.symm.isometry.dist_eq]
    simpa only [e.isometry.dist_eq] using hI.dist_le_mul (e x) (e y)
  let a := e.symm p
  let h : ℂ ≃ₜ ℂ := {
    toFun := conjugateAt f a
    invFun := conjugateAt f.symm (f a)
    left_inv := conjugateAt_inverse f a
    right_inv := fun z => by simpa using conjugateAt_inverse f.symm (f a) z
    continuous_toFun := (conjugateAt_lipschitz f a hf hi).continuous
    continuous_invFun := (conjugateAt_lipschitz f.symm (f a) hi hf).continuous }
  let H := e.symm.toHomeomorph.trans (h.trans e.toHomeomorph)
  refine ⟨H,?_,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (e (conjugateAt f a (e.symm x))) (e (conjugateAt f a (e.symm y))) ≤ _
    rw [e.isometry.dist_eq]
    simpa only [e.symm.isometry.dist_eq] using (conjugateAt_lipschitz f a hf hi).dist_le_mul (e.symm x) (e.symm y)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (e (conjugateAt f.symm (f a) (e.symm x))) (e (conjugateAt f.symm (f a) (e.symm y))) ≤ _
    rw [e.isometry.dist_eq]
    simpa only [e.symm.isometry.dist_eq] using (conjugateAt_lipschitz f.symm (f a) hi hf).dist_le_mul (e.symm x) (e.symm y)
  · intro z
    change e (conjugateAt f a (e.symm (e ((e.symm z - e.symm p)⁻¹)))) = _
    simp only [e.symm_apply_apply,conjugateAt,inv_inv,a,sub_add_cancel]
    change e ((e.symm (F (e (e.symm z))) - e.symm (F (e (e.symm p))))⁻¹) = _
    simp only [e.apply_symm_apply,poleInversion,e]

end Mo510489