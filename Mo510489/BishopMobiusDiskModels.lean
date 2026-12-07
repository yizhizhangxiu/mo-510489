import Mo510489.BishopInvertedDisk
import Mo510489.BishopCrescentDiskModels

/-!
# Disk models of bounded Möbius images of the normalized graph crescents

A non-affine fractional linear map is the composition of a change of pole
and a similarity. Its value at the pole in the totalized field convention
does not affect the model because a bounded image of an open domain has
the pole outside the closure.
-/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489 (Plane interval)

private noncomputable abbrev coord := Complex.orthonormalBasisOneI.repr

/-- A complex fractional linear map in the registered Euclidean coordinates.
Its denominator and determinant conditions are imposed by the theorems. -/
noncomputable def fractionalLinearPlane (a b c d : ℂ) (z : Plane) : Plane :=
  coord ((a * coord.symm z + b) / (c * coord.symm z + d))

private theorem exists_complex_similarity (u v : ℂ) (hv : v ≠ 0) :
    ∃ S : Plane ≃ₜ Plane, LipschitzWith ‖v‖₊ S ∧ LipschitzWith ‖v‖₊⁻¹ S.symm ∧
      ∀ x, S x = coord (u + v * coord.symm x) := by
  let h := (Homeomorph.mulLeft₀ v hv).trans (Homeomorph.addLeft u)
  let S := coord.symm.toHomeomorph.trans (h.trans coord.toHomeomorph)
  refine ⟨S,?_,?_,fun _ => rfl⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (coord (u+v*coord.symm x)) (coord (u+v*coord.symm y)) ≤ ‖v‖ * dist x y
    rw [coord.isometry.dist_eq,dist_add_left,dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm,coord.symm.isometry.dist_eq]
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (coord (v⁻¹*(-u+coord.symm x))) (coord (v⁻¹*(-u+coord.symm y))) ≤ ‖v‖⁻¹ * dist x y
    rw [coord.isometry.dist_eq,dist_eq_norm,← mul_sub,norm_mul,norm_inv,← dist_eq_norm,dist_add_left,coord.symm.isometry.dist_eq]

private theorem postcompose_disk_similarity (E S : Plane ≃ₜ Plane) {L K R : ℝ≥0}
    (hL : 0 < L) (hK : 0 < K) (hR : 0 < R) (hf : LipschitzWith L E) (hi : LipschitzWith K E.symm)
    (hS : LipschitzWith R S) (hJ : LipschitzWith R⁻¹ S.symm) :
    ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
      LipschitzWith k H.symm ∧ l*k = L*K ∧ H '' ball 0 1 = S '' (E '' ball 0 1) := by
  refine ⟨E.trans S,R*L,K*R⁻¹,mul_pos hR hL,mul_pos hK (inv_pos.mpr hR),hS.comp hf,hi.comp hJ,?_,?_⟩
  · calc
      _ = (R*R⁻¹)*(L*K) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hR.ne',one_mul]
  · exact image_comp S E _

private theorem fractionalLinear_split {a b c d z : ℂ} (hc : c ≠ 0) (hz : z ≠ -d/c) :
    (a*z+b)/(c*z+d) = a/c + ((b*c-a*d)/c^2)*(z - (-d/c))⁻¹ := by
  have hcd : c*z+d ≠ 0 := by
    intro he
    apply hz
    apply (eq_div_iff hc).mpr
    linear_combination he
  have hdiff : z - (-d/c) = (c*z+d)/c := by field_simp; ring
  rw [hdiff, inv_div]
  generalize hden : c*z+d = den
  have hn : den ≠ 0 := hden ▸ hcd
  field_simp [hc, hn]
  rw [← hden]
  ring

/-- Quantitative invariance of disk models under an arbitrary bounded
fractional-linear image. A postcomposition by a similarity cancels from
the distortion product. -/
theorem diskModel_of_bounded_fractionalLinear (E : Plane ≃ₜ Plane) {L K : ℝ≥0}
    (hL : 0 < L) (hK : 0 < K) (hE : LipschitzWith L E) (hJ : LipschitzWith K E.symm)
    (a b c d : ℂ) (hdet : a*d-b*c ≠ 0)
    (hb : Bornology.IsBounded (fractionalLinearPlane a b c d '' (E '' ball 0 1))) :
    ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
      LipschitzWith k H.symm ∧ l*k ≤ max (L*K) ((L*K)^3) ∧
      H '' ball 0 1 = fractionalLinearPlane a b c d '' (E '' ball 0 1) := by
  let V := E '' ball (0:Plane) 1
  let M := fractionalLinearPlane a b c d
  by_cases hc : c = 0
  · subst c
    have hv : a/d ≠ 0 := by
      apply div_ne_zero
      · rintro rfl
        simp at hdet
      · rintro rfl
        simp at hdet
    obtain ⟨S,hS,hI,hseq⟩ := exists_complex_similarity (b/d) (a/d) hv
    obtain ⟨H,l,k,hl,hk,hH,hJ',hprod,himg⟩ := postcompose_disk_similarity E S hL hK
      (nnnorm_pos.mpr hv) hE hJ hS hI
    refine ⟨H,l,k,hl,hk,hH,hJ',hprod.le.trans (le_max_left ..),himg.trans (image_congr ?_)⟩
    intro z _
    rw [hseq,fractionalLinearPlane,zero_mul,zero_add,add_div]
    congr 1
    ring
  · let q := coord (-d/c)
    let v := (b*c-a*d)/c^2
    have hv : v ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hdet))) (pow_ne_zero _ hc)
    obtain ⟨S,hS,hI,hseq⟩ := exists_complex_similarity (a/c) v hv
    have heq {z : Plane} (hz : z ≠ q) : S (poleInversion q z) = M z := by
      have hz' : coord.symm z ≠ -d/c := fun h => hz (coord.symm.injective (by simpa [q] using h))
      rw [hseq]
      change coord (a/c+v*(coord.symm (coord ((coord.symm z - coord.symm q)⁻¹)))) = _
      rw [coord.symm_apply_apply]
      change coord (a/c+v*(coord.symm z - coord.symm (coord (-d/c)))⁻¹) = _
      rw [coord.symm_apply_apply]
      exact congrArg coord (fractionalLinear_split hc hz').symm
    have hbound : Bornology.IsBounded (poleInversion q '' V) := by
      apply (hI.isBounded_image (hb.union (Bornology.isBounded_singleton (x := S 0)))).subset
      rintro _ ⟨z,hz,rfl⟩
      refine ⟨S (poleInversion q z),?_,S.symm_apply_apply _⟩
      by_cases he : z = q
      · right
        simp [he,poleInversion]
      · left
        rw [heq he]
        exact mem_image_of_mem M hz
    have hp := pole_notMem_closure_of_bounded_inversion (E.isOpenMap _ isOpen_ball) q hbound
    have hset : S '' (poleInversion q '' V) = M '' V := by
      rw [image_image]
      exact image_congr (fun z hz => heq (fun he => hp (he ▸ subset_closure hz)))
    have hbound' : Bornology.IsBounded (poleInversion (E (E.symm q)) '' (E '' ball 0 1)) := by
      simpa only [E.apply_symm_apply] using hbound
    obtain ⟨H,l,k,hl,hk,hH,hN,hprod,himg⟩ :=
      diskModel_of_bounded_poleInversion E (E.symm q) hL hK hE hJ hbound'
    rw [E.apply_symm_apply] at himg
    obtain ⟨H',l',k',hl',hk',hH',hN',hprod',himg'⟩ := postcompose_disk_similarity H S hl hk
      (nnnorm_pos.mpr hv) hH hN hS hI
    refine ⟨H',l',k',hl',hk',hH',hN',(hprod'.trans hprod).le.trans (le_max_right ..),?_⟩
    rw [himg',himg]
    exact hset

/-- One product bound works for all bounded Möbius images of normalized
crescents with the given two fixed cap centers and lower slope bound. -/
theorem exists_disk_models_of_mobius_circular_top {a b : ℝ} (ha : 0 < a) (hab : a < b) (F : ℝ≥0) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ f : ℝ → ℝ, LipschitzOnWith F f interval →
      f 0 = 0 → f 1 = 0 → (∀ s ∈ interval, f s ≤ circularCapHeight b s) →
      ∀ α β γ δ : ℂ, α*δ-β*γ ≠ 0 →
        let V := graphBand (Ioo 0 1) f (circularCapHeight a - f)
        Bornology.IsBounded (fractionalLinearPlane α β γ δ '' V) →
        ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
          LipschitzWith k H.symm ∧ l*k ≤ D ∧ H '' ball 0 1 = fractionalLinearPlane α β γ δ '' V := by
  obtain ⟨L,K,hL,hK,hmodels⟩ := exists_disk_models_of_circular_top ha hab F
  refine ⟨max (L*K) ((L*K)^3),(mul_pos hL hK).trans_le (le_max_left ..),?_⟩
  intro f hf h₀ h₁ hcap α β γ δ hdet
  dsimp only
  intro hb
  obtain ⟨E,hE,hJ,hset⟩ := hmodels f hf h₀ h₁ hcap
  rw [← hset] at hb ⊢
  exact diskModel_of_bounded_fractionalLinear E hL hK hE hJ α β γ δ hdet hb

end Mo510489