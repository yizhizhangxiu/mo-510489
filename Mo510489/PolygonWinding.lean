import Mo510489.Complement
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Logarithmic increments on straight edges

The principal logarithm of the endpoint quotient measures the change of any
continuous logarithm along the edge. Consequently an oriented polygonal chain
in a simply connected domain has zero winding about points outside the domain.
-/

namespace Mo510489

open Set
open scoped Topology BigOperators

noncomputable section

/-- Change in the logarithm along an edge, when the excluded point is off it. -/
def edgeLog (p a b : ℂ) : ℂ := Complex.log ((b - p) / (a - p))

private theorem lineMap_sub_div (p a b : ℂ) (t : ℝ) (ha : a - p ≠ 0) :
    (AffineMap.lineMap (k := ℝ) a b t - p) / (a - p) =
      (1 - (t : ℂ)) + (t : ℂ) * ((b - p) / (a - p)) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  field_simp [ha]
  ring

theorem edgeQuotient_mem_slitPlane {p a b : ℂ} {t : ℝ}
    (hp : p ∉ segment ℝ a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    (AffineMap.lineMap (k := ℝ) a b t - p) / (a - p) ∈ Complex.slitPlane := by
  have ha : a - p ≠ 0 := sub_ne_zero.mpr fun e => hp (e ▸ left_mem_segment ℝ a b)
  let w := (b - p) / (a - p)
  have hw : w ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra! hn
    obtain ⟨hr, hi⟩ := hn
    have hden : 0 < 1 - w.re := by linarith
    let s : ℝ := (1 - w.re)⁻¹
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨(inv_pos.mpr hden).le,
      inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1 - w.re)⟩
    have he : (1 - (s : ℂ)) + (s : ℂ) * w = 0 := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
        dsimp [s]
        field_simp
        ring
      · simp [Complex.mul_im, hi]
    have hz : AffineMap.lineMap (k := ℝ) a b s = p := by
      have hq := (lineMap_sub_div p a b s ha).trans he
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hq).resolve_right ha)
    exact hp (hz ▸ lineMap_mem_segment ℝ a b hs)
  rw [lineMap_sub_div p a b t ha, Complex.mem_slitPlane_iff]
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst t
    simp
  rcases Complex.mem_slitPlane_iff.mp hw with hreal | him
  · left
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h hreal)
  · right
    simpa [Complex.mul_im] using mul_ne_zero h.ne' him

/-- Any continuous logarithm on an ambient set changes by the principal
endpoint log quotient on a straight edge in that set. -/
theorem edgeLog_eq_sub_of_continuous_log {U : Set ℂ} {p a b : ℂ} {F : ℂ → ℂ}
    (hF : ContinuousOn F U) (hexp : ∀ z ∈ U, Complex.exp (F z) = z - p)
    (hp : p ∉ U) (hseg : segment ℝ a b ⊆ U) :
    edgeLog p a b = F b - F a := by
  let seg (t : unitInterval) := AffineMap.lineMap (k := ℝ) a b (t : ℝ)
  have hsegc : Continuous seg := by
    unfold seg
    fun_prop
  have hsegIn (t : unitInterval) : seg t ∈ U := hseg (lineMap_mem_segment ℝ a b t.property)
  have ha : a ∈ U := hseg (left_mem_segment ℝ a b)
  have hap : a - p ≠ 0 := sub_ne_zero.mpr (fun e => hp (e ▸ ha))
  let q (t : unitInterval) := (seg t - p) / (a - p)
  have hqslit (t : unitInterval) : q t ∈ Complex.slitPlane :=
    edgeQuotient_mem_slitPlane (fun h => hp (hseg h)) t.property
  let G (t : unitInterval) := Complex.log (q t)
  let L (t : unitInterval) := F (seg t) - F a
  have hL : Continuous L := (hF.comp_continuous hsegc hsegIn).sub continuous_const
  have hq : Continuous q := (hsegc.sub continuous_const).div_const _
  have hG : Continuous G := hq.clog hqslit
  let e (z : ℂ) : {w : ℂ // w ≠ 0} := ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  have heq : e ∘ L = e ∘ G := by
    funext t
    apply Subtype.ext
    change Complex.exp (F (seg t) - F a) = Complex.exp (Complex.log (q t))
    rw [Complex.exp_sub, hexp _ (hsegIn t), hexp _ ha,
      Complex.exp_log (Complex.slitPlane_ne_zero (hqslit t))]
  have hconn : PreconnectedSpace unitInterval :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hzero : L 0 = G 0 := by simp [L, G, q, seg, hap]
  have hLG : L = G := Complex.isCoveringMap_exp.eq_of_comp_eq hL hG heq 0 hzero
  simpa [L, G, q, seg, edgeLog] using (congrFun hLG 1).symm

/-- The edge contribution reverses sign when the orientation is reversed. -/
theorem edgeLog_reverse {p a b : ℂ} (hp : p ∉ segment ℝ a b) :
    edgeLog p b a = -edgeLog p a b := by
  have ha : a - p ≠ 0 := sub_ne_zero.mpr fun e => hp (e ▸ left_mem_segment ℝ a b)
  have hb : b - p ≠ 0 := sub_ne_zero.mpr fun e => hp (e ▸ right_mem_segment ℝ a b)
  have hslit : (b - p) / (a - p) ∈ Complex.slitPlane := by
    simpa using edgeQuotient_mem_slitPlane hp (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  rw [edgeLog, edgeLog, ← inv_div]
  apply Complex.log_inv
  exact (Complex.arg_lt_pi_iff.mpr ((Complex.mem_slitPlane_iff.mp hslit).imp
    (fun h => h.le) id)).ne

/-- Finite oriented edges with zero boundary have zero logarithmic increment
in a simply connected open set, about any point outside it. -/
theorem sum_edgeLog_eq_zero {ι : Type*} (s : Finset ι) (a b : ι → ℂ) (w : ι → ℂ)
    {U : Set ℂ} (hU : IsOpen U) (hsc : IsSimplyConnected U) {p : ℂ} (hp : p ∉ U)
    (hseg : ∀ i ∈ s, segment ℝ (a i) (b i) ⊆ U)
    (hbalance : ∀ F : ℂ → ℂ, ∑ i ∈ s, w i * (F (b i) - F (a i)) = 0) :
    ∑ i ∈ s, w i * edgeLog p (a i) (b i) = 0 := by
  obtain ⟨F, hF, hexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hU
    (g := fun z => z - p) (continuous_id.sub continuous_const).continuousOn (by
      rintro ⟨z, hz, he⟩
      exact hp ((sub_eq_zero.mp he) ▸ hz))
  rw [← hbalance F]
  apply Finset.sum_congr rfl
  intro i hi
  rw [edgeLog_eq_sub_of_continuous_log hF (fun z hz => hexp hz) hp (hseg i hi)]

end

end Mo510489
