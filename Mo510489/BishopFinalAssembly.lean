import Mo510489.BishopRootRemainder
import Mo510489.BishopNormalizedRootFamily
import Mo510489.BishopDiskModelReduction

/-! R11: final assembly of the registered conclusion. No claim of kernel
verification is made by the candidate author. The constants are chosen
before the polygon. This module does not use the registered main theorem. -/
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e := Complex.orthonormalBasisOneI.repr

/-- Uniform polygonal disk models, with no unproved coverage or cut-side
premise. All constants are independent of P and of the selected tree. -/
theorem polygon_disk_models₁₁ {lo hi α η : ℝ}
    (hlo : 0 < lo) (hlh : lo < hi) (hhi : hi ≤ 1/2)
    (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    (hsmall : 2*α < Real.pi/2)
    (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ))
    (hK₃ : (2*capAngleParameter₅ α)⁻¹ ≤ (K:ℝ)) :
    ∃ D : ℝ≥0, 1 ≤ D ∧ ∀ P : Set Plane, JordanPolygon P → ∃ C : Set Curve,
      (∀ γ ∈ C, IsCrosscut P γ ∧ Nonempty (NormalizedCut P γ (Real.pi^2/(2*α)) (Real.sin α))) ∧
      (∀ γ ∈ C, ∀ τ ∈ C, γ ≠ τ → Disjoint (cutInterior γ) (cutInterior τ)) ∧
      LocallyFinite (fun γ : C => (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val) ∧
      ∀ p ∈ remainder P C, ∃ (F : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧
        LipschitzWith l F ∧ LipschitzWith k F.symm ∧ l*k ≤ D ∧
        F '' ball 0 1 = connectedComponentIn (remainder P C) p := by
  obtain ⟨D₀,_,hroot⟩ := exists_normalized_compatible_root_family₄ hα hαπ
  obtain ⟨D₁,_,hcrescent⟩ := exists_rootBranch_disk_models₁₀ hα hαπ hη hηα K
  let D := max 1 (max D₀ D₁)
  have hD₀ : D₀ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD₁ : D₁ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D,le_max_left _ _,?_⟩
  intro P hp
  have hproper : P ≠ univ := fun h => hp.2.1.isCompact_closure.ne_univ (by rw [h,closure_univ])
  obtain ⟨T⟩ := hp.exists_regular_stopping_tree hproper hlo hlh hα hαπ
  obtain ⟨A,B,hAB,hpair,t,H,σ,hσ,hfinite,hcut,hdis,hloc,hrem,hcomp,F₀,l₀,k₀,hl₀,hk₀,hF₀,hI₀,hprod₀,himage₀⟩ :=
    hroot T hlo hhi hgap
  let c := Real.tan α/2
  let M := fractionalLinearPlane (e.symm A*t-2*I*(e.symm A-e.symm T.root.val)) (e.symm A*I) t I
  let C := range σ ∪ T.positiveCuts
  refine ⟨C,hcut,?_,hloc,?_⟩
  · intro γ hγ τ hτ hne
    exact hdis hγ hτ hne
  · intro p hpR
    by_cases hn : p ∈ M '' rootLens c
    · exact ⟨F₀,l₀,k₀,hl₀,hk₀,hF₀,hI₀,hprod₀.trans hD₀,himage₀.trans (hcomp p hn).symm⟩
    · have hR : p ∈ remainder P (rootLensCuts M c ∪ T.positiveCuts) := hrem ▸ hpR
      have hchart := T.nonlens_remainder_crescent₁₁ hlo hhi hα hαπ hgap hsmall hη hηlo hηα K hK₁ hK₂ hK₃ hAB hpair H p hR hn
      let W := connectedComponentIn (remainder P (rootLensCuts M c ∪ T.positiveCuts)) p
      have hWP : W ⊆ P := (connectedComponentIn_subset _ _).trans (fun _ h => h.1)
      obtain ⟨F,l,k,hl,hk,hF,hI,hprod,himage⟩ := hcrescent W (hp.2.1.subset hWP) hchart
      have he : F '' ball 0 1 = connectedComponentIn (remainder P C) p := by
        change F '' ball 0 1 = connectedComponentIn (remainder P (range σ ∪ T.positiveCuts)) p
        rw [hrem]
        exact himage
      exact ⟨F,l,k,hl,hk,hF,hI,hprod.trans hD₁,he⟩

/-- Fixed admissible parameters. Choose α=π/6, η=α/2,
lo=sin η and hi=sin α=1/2. The slope bound is the finite max of the
three bounds actually required by R9/R10; no numerical approximation. -/
theorem crosscutDecomposition₁₁ : CrosscutDecomposition := by
  let α : ℝ := Real.pi/6
  let η : ℝ := α/2
  let lo : ℝ := Real.sin η
  let hi : ℝ := Real.sin α
  have hα : 0 < α := by dsimp [α]; positivity
  have hαπ : α < Real.pi/2 := by dsimp [α]; linarith [Real.pi_pos]
  have hsmall : 2*α < Real.pi/2 := by dsimp [α]; linarith [Real.pi_pos]
  have hη : 0 < η := by dsimp [η]; positivity
  have hηα : η < α := by dsimp [η]; linarith
  have hlo : 0 < lo := Real.sin_pos_of_pos_of_lt_pi hη (by linarith [Real.pi_pos])
  have hhi : hi ≤ 1/2 := by
    change Real.sin (Real.pi/6) ≤ 1/2
    rw [Real.sin_pi_div_six] <;> norm_num
  have hlh : lo < hi := Real.strictMonoOn_sin
    (show η ∈ Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],by linarith⟩)
    (show α ∈ Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],hαπ.le⟩) hηα
  have hgap : hi ≤ Real.sin α := le_rfl
  have hηlo : η ≤ Real.arcsin lo := by
    change η ≤ Real.arcsin (Real.sin η)
    rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)]
  let k : ℝ := max 1 (max (1/Real.cos (2*α)) (2*capAngleParameter₅ α)⁻¹)
  have hk : 0 ≤ k := (zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  let K : ℝ≥0 := ⟨k,hk⟩
  have hK₁ : 1 ≤ K := by change (1:ℝ) ≤ k; exact le_max_left _ _
  have hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ) := (le_max_left _ _).trans (le_max_right _ _)
  have hK₃ : (2*capAngleParameter₅ α)⁻¹ ≤ (K:ℝ) := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨D,hD,hpoly⟩ := polygon_disk_models₁₁ hlo hlh hhi hα hαπ hgap hsmall hη hηlo hηα K hK₁ hK₂ hK₃
  exact crosscutDecomposition_of_polygon_disk_models hD (div_pos (sq_pos_of_pos Real.pi_pos) (by positivity))
    (Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])) hpoly

end
end Mo510489
