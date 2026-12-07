import Mo510489.BishopRootLens
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The actual crossing angle at a tip of the two-contact root lens -/

namespace Mo510489

open Set Metric Complex
open scoped NNReal InnerProductSpace ComplexConjugate
open OMA.S_mo_510489

set_option backward.isDefEq.respectTransparency false

private noncomputable abbrev e := Complex.orthonormalBasisOneI.repr

private theorem cap_deriv_zero {c : ℝ} (hc : 0 < c) :
    HasDerivAt (circularCapHeight c) (1/(2*c)) 0 := by
  have hi := hasDerivAt_id (0:ℝ)
  have hg : HasDerivAt (fun t : ℝ => c^2 + t*(1-t)) 1 0 := by
    simpa using (hi.mul (hi.const_sub 1)).const_add (c^2)
  have hs := (hg.sqrt (by simp [hc.ne'])).sub_const c
  rw [zero_mul,add_zero,Real.sqrt_sq hc.le] at hs
  exact hs

private noncomputable def tangentFactor (c : ℝ) (u : Bool) : ℂ :=
  ⟨1, if u then 1/(2*c) else -(1/(2*c))⟩

private theorem root_deriv {c : ℝ} (hc : 0 < c) (u : Bool) :
    HasDerivAt (fun s => e.symm (rootLensArc c u s)) (tangentFactor c u) 0 := by
  have h := cap_deriv_zero hc
  have h' : HasDerivAt (fun s : ℝ => if u then circularCapHeight c s else -circularCapHeight c s)
      (if u then 1/(2*c) else -(1/(2*c))) 0 := by
    cases u <;> first | exact h | exact h.neg
  have pair := HasDerivAt.prodMk (hasDerivAt_id (0:ℝ)) h'
  have hh := Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 pair
  simp only [rootLensArc,LinearIsometryEquiv.symm_apply_apply]
  exact hh

private theorem tangent_sine {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi/2) (u : Bool) :
    Real.sin α * ‖tangentFactor (Real.tan α/2) u‖ = 1 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (show α ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],hαπ⟩)
  have hr : 1/(2*(Real.tan α/2)) = Real.cos α/Real.sin α := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have hf : ‖tangentFactor (Real.tan α/2) u‖^2 = 1 + (Real.cos α/Real.sin α)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    cases u <;> simp [tangentFactor,hr] <;> ring
  apply (sq_eq_sq₀ (mul_nonneg hs.le (norm_nonneg _)) zero_le_one).mp
  rw [mul_pow,hf]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq α]

/-- In the contact chart the derivative at zero is a complex multiple of
the support radius. Its radial component gives exactly sin α when c=tan α/2.
The coefficient t can be arbitrary, so the formula applies to every pair
of contacts used by the root construction. -/
theorem rootLensChart_radial_angle {X A : ℂ} (hax : A ≠ X) (t : ℝ) {α : ℝ}
    (hα : 0 < α) (hαπ : α < Real.pi/2) (u : Bool) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (A*t-2*Complex.I*(A-X)) (A*Complex.I) t Complex.I
    ∃ v : Plane, v ≠ 0 ∧ HasDerivAt (M ∘ rootLensArc c u) v 0 ∧
      |⟪v,e A-e X⟫_ℝ| = Real.sin α * ‖v‖ * ‖A-X‖ := by
  let c := Real.tan α/2
  have hc : 0 < c := div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hα hαπ) (by norm_num)
  let z := fun s => e.symm (rootLensArc c u s)
  let d := tangentFactor c u
  let V := (-2*(A-X))*d
  have hd : d ≠ 0 := by
    intro hh
    have he := congrArg Complex.re hh
    norm_num [d,tangentFactor] at he
  have hV : V ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hax)) hd
  have hz : HasDerivAt z d 0 := root_deriv hc u
  have hz₀ : z 0 = 0 := by simp only [z,(rootLensArc_start_end hc u).1,map_zero]
  let N := A*t-2*Complex.I*(A-X)
  let B := A*Complex.I
  have hdv := ((hz.const_mul N).add_const B).div ((hz.const_mul (t:ℂ)).add_const Complex.I)
    (by rw [hz₀,mul_zero,zero_add]; exact Complex.I_ne_zero)
  have heq : (N*d*((t:ℂ)*z 0+Complex.I) - (N*z 0+B)*((t:ℂ)*d)) / ((t:ℂ)*z 0+Complex.I)^2 = V := by
    rw [hz₀,mul_zero,mul_zero,zero_add,zero_add,Complex.I_sq,div_neg,div_one]
    dsimp [N,B,V]
    linear_combination 2*(A-X)*d*Complex.I_sq
  have hder : HasDerivAt (fun s => (N*z s+B)/((t:ℂ)*z s+Complex.I)) V 0 := by
    rw [← heq]
    exact hdv
  refine ⟨e V,fun h => hV (e.injective (h.trans e.map_zero.symm)),?_,?_⟩
  · exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hder
  · rw [real_inner_comm,← e.map_sub,e.inner_map_map,e.norm_map,Complex.inner]
    have hfac := tangent_sine hα hαπ u
    have hre : d.re = 1 := rfl
    have hreal : (V * conj (A-X)).re = -2 * ‖A-X‖^2 := by
      change ((-2*(A-X)*d) * conj (A-X)).re = _
      rw [show (-2*(A-X)*d)*conj (A-X) = (-2*d)*((A-X)*conj (A-X)) by ring,
        Complex.mul_conj,← Complex.sq_norm]
      simp [Complex.mul_re,-Complex.ofReal_pow,hre]
    rw [hreal,abs_mul,show |(-2:ℝ)|=2 by norm_num,abs_of_nonneg (sq_nonneg _)]
    have hn : ‖V‖ = 2*‖A-X‖*‖d‖ := by simp [V]
    change Real.sin α * ‖d‖ = 1 at hfac
    rw [hn]
    linear_combination -2 * ‖A-X‖^2 * hfac

end Mo510489