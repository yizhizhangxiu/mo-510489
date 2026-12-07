import Mo510489.BishopBoundarySeparation
import Mo510489.BishopUniformModel
import Mo510489.SchoenfliesBridge

/-! # Reduction to disk models for the components of the polygonal cut family -/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489

noncomputable section

private theorem uniformPath_in_larger_domain {G W : Set Plane} (hsub : G ⊆ W)
    {A B : ℝ≥0} (hA : 0 < A) (hAB : A ≤ B) {x y : Plane} (h : UniformPath G A x y) :
    UniformPath W B x y := by
  obtain ⟨γ,⟨hc,hm,hx,hy⟩,hlip,hclear⟩ := h
  refine ⟨γ,⟨hc,hm.mono_right hsub,hx,hy⟩,hlip.weaken (by
    change (A:ℝ) * dist x y ≤ (B:ℝ) * dist x y
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hAB) dist_nonneg),?_⟩
  intro t ht z hz
  apply le_trans _ (hclear t ht z (fun h => hz (hsub h)))
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left dist_nonneg (by exact_mod_cast hA)
    (by exact_mod_cast hAB)) (le_min ht.1.le (sub_nonneg.mpr ht.2.le))

/-- Given disk models for the actual components, their common distortion bound
supplies both separation and uniform paths for the same family. The models may
have arbitrarily different sizes. -/
theorem separation_and_paths_of_disk_models {P : Set Plane} (hP : IsOpen P) {C : Set Curve}
    (hcross : ∀ γ ∈ C, IsCrosscut P γ)
    (hdis : ∀ γ ∈ C, ∀ η ∈ C, γ ≠ η → Disjoint (cutInterior γ) (cutInterior η))
    (hloc : LocallyFinite (fun γ : C => (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val))
    {D : ℝ≥0} (hmodels : ∀ w ∈ remainder P C, ∃ (F : Plane ≃ₜ Plane) (L J : ℝ≥0),
      0 < L ∧ 0 < J ∧ LipschitzWith L F ∧ LipschitzWith J F.symm ∧ L * J ≤ D ∧
      F '' ball 0 1 = connectedComponentIn (remainder P C) w) :
    CutSeparation P C (1 / (1 + D)) ∧
      ∀ x y, (∃ γ : Curve, IsPath (remainder P C) x y γ) → UniformPath (remainder P C) (2*D) x y := by
  constructor
  · apply cutSeparation_of_boundedTurning_frontiers hP hcross hdis hloc D.coe_nonneg
    intro w hw F₀ a ha b hb
    obtain ⟨F,L,J,_,_,hL,hJ,hD,hF⟩ := hmodels w hw
    change a ∈ frontier (connectedComponentIn (remainder P C) w) at ha
    change b ∈ frontier (connectedComponentIn (remainder P C) w) at hb
    rw [← hF] at ha hb
    obtain ⟨S,hS,hconn,haS,hbS,hbound⟩ := boundedTurning_frontier_of_disk_model F hL hJ ha hb
    have hSF : S ⊆ F₀ := by
      change S ⊆ frontier (connectedComponentIn (remainder P C) w)
      rwa [← hF]
    refine ⟨S,hSF,hconn,haS,hbS,hbound.trans (closedBall_subset_closedBall ?_)⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD) dist_nonneg
  · rintro x y ⟨γ,hc,hm,hx,hy⟩
    have h₀ : (0:ℝ) ∈ interval := ⟨le_rfl,zero_le_one⟩
    have h₁ : (1:ℝ) ∈ interval := ⟨zero_le_one,le_rfl⟩
    have hxW : x ∈ remainder P C := hx ▸ hm h₀
    have hxI : x ∈ γ '' interval := ⟨0,h₀,hx⟩
    have hyI : y ∈ γ '' interval := ⟨1,h₁,hy⟩
    have hsubset := (isPreconnected_Icc.image γ hc).subset_connectedComponentIn hxI hm.image_subset
    obtain ⟨F,L,J,hLp,hJp,hL,hJ,hD,hF⟩ := hmodels x hxW
    have hp := uniformPath_bilipschitz_disk F hLp hJp hL hJ (hF.symm ▸ hsubset hxI) (hF.symm ▸ hsubset hyI)
    have hconst : 2 * L * J ≤ 2 * D := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD (by positivity)
    rw [hF] at hp
    exact uniformPath_in_larger_domain (connectedComponentIn_subset _ _) (by positivity) hconst hp

/-- A sufficient remaining polygonal theorem for the registered conjecture.
All constants are shared across polygons and all component and support data
refer to the same cuts. -/
theorem crosscutDecomposition_of_polygon_disk_models {D : ℝ≥0} (hD : 1 ≤ D)
    {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ)
    (hpoly : ∀ P : Set Plane, JordanPolygon P → ∃ C : Set Curve,
      (∀ γ ∈ C, IsCrosscut P γ ∧ Nonempty (NormalizedCut P γ M κ)) ∧
      (∀ γ ∈ C, ∀ η ∈ C, γ ≠ η → Disjoint (cutInterior γ) (cutInterior η)) ∧
      LocallyFinite (fun γ : C => (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val) ∧
      ∀ w ∈ remainder P C, ∃ (F : Plane ≃ₜ Plane) (L J : ℝ≥0), 0 < L ∧ 0 < J ∧
        LipschitzWith L F ∧ LipschitzWith J F.symm ∧ L * J ≤ D ∧
        F '' ball 0 1 = connectedComponentIn (remainder P C) w) : CrosscutDecomposition := by
  apply crosscutDecomposition_of_normalized_bishop
  refine ⟨2*D,1/(1+(D:ℝ)),M,κ,by linarith,by positivity,hM,hκ,fun P hp => ?_⟩
  obtain ⟨C,hcut,hdis,hloc,hmodels⟩ := hpoly P hp
  exact ⟨C,hcut,separation_and_paths_of_disk_models hp.1 (fun _ h => (hcut _ h).1) hdis hloc hmodels⟩

end

end Mo510489
