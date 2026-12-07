import Mo510489.BishopCrescentExtension
import Mo510489.BishopCrescentCaps
import Mo510489.BishopTriangleDisk

/-! # Ambient disk models of normalized crescents with a circular upper edge -/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489 (Plane interval)

/-- The unit disk and all normalized graph bands with the same quantitative
data have whole-plane coordinates with one common pair of Lipschitz bounds. -/
theorem exists_disk_models_of_tent_bounds (F W q Q : ℝ≥0) (hq : 0 < q) :
    ∃ L K : ℝ≥0, 0 < L ∧ 0 < K ∧ ∀ f w : ℝ → ℝ,
      LipschitzOnWith F f interval → LipschitzOnWith W w interval →
      (∀ s ∈ interval, (q:ℝ) * tentWidth s ≤ w s ∧ w s ≤ (Q:ℝ) * tentWidth s) →
      ∃ e : Plane ≃ₜ Plane, LipschitzWith L e ∧ LipschitzWith K e.symm ∧
        e '' ball 0 1 = graphBand (Ioo 0 1) f w := by
  obtain ⟨d,A,B,hA,hB,hd,hb,htri⟩ := exists_disk_model_tentTriangle
  obtain ⟨L,K,hL,hK,h⟩ := exists_ambient_bilipschitz_graphBand F W q Q hq
  refine ⟨L*A,B*K,mul_pos hL hA,mul_pos hB hK,?_⟩
  intro f w hf hw hwidth
  obtain ⟨e,he,hi,_,him⟩ := h f w hf hw hwidth
  refine ⟨d.trans e,he.comp hd,hb.comp hi,?_⟩
  change (e ∘ d) '' ball 0 1 = _
  rw [image_comp,htri,him _ Ioo_subset_Icc_self]

/-- The upper edge is a specified circular cap, and the lower Lipschitz graph
stays below a second cap with the same tips. The two radii and the lower
graph's slope suffice to bound the disk charts of all these pieces. -/
theorem exists_disk_models_of_circular_top {a b : ℝ} (ha : 0 < a) (hab : a < b) (F : ℝ≥0) :
    ∃ L K : ℝ≥0, 0 < L ∧ 0 < K ∧ ∀ f : ℝ → ℝ, LipschitzOnWith F f interval →
      f 0 = 0 → f 1 = 0 → (∀ s ∈ interval, f s ≤ circularCapHeight b s) →
      ∃ e : Plane ≃ₜ Plane, LipschitzWith L e ∧ LipschitzWith K e.symm ∧
        e '' ball 0 1 = graphBand (Ioo 0 1) f (circularCapHeight a - f) := by
  let H : ℝ≥0 := ⟨(2*a)⁻¹,by positivity⟩
  have hq : 0 < (b-a) / (2*(2*b+1)^2) := by positivity [sub_pos.mpr hab,ha.trans hab]
  let q : ℝ≥0 := ⟨_,hq.le⟩
  obtain ⟨L,K,hL,hK,h⟩ := exists_disk_models_of_tent_bounds F (H+F) q (H+F)
    (show 0 < q from hq)
  refine ⟨L,K,hL,hK,?_⟩
  intro f hf h₀ h₁ hcap
  have hw : LipschitzOnWith (H+F) (circularCapHeight a - f) interval := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have htop := (circularCapHeight_lipschitz ha).dist_le_mul s hs t ht
    have hlo := hf.dist_le_mul s hs t ht
    simp only [Real.dist_eq] at htop hlo ⊢
    change |(circularCapHeight a s - f s) - (circularCapHeight a t - f t)| ≤ _
    rw [show (circularCapHeight a s - f s) - (circularCapHeight a t - f t) =
      (circularCapHeight a s - circularCapHeight a t) - (f s - f t) by ring,NNReal.coe_add,add_mul]
    exact (abs_sub ..).trans (add_le_add htop hlo)
  apply h f _ hf hw
  intro s hs
  refine ⟨(circularCapHeight_sub_lower ha hab hs).trans ?_,width_le_tentWidth hw ?_ ?_ hs⟩
  · exact sub_le_sub_left (hcap s hs) _
  · simp [circularCapHeight,h₀,Real.sqrt_sq ha.le]
  · simp [circularCapHeight,h₁,Real.sqrt_sq ha.le]

end Mo510489
