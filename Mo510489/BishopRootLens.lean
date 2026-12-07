import Mo510489.BishopMobiusDiskModels
import Mo510489.BishopRegularRoot
import Mo510489.BishopMobius

/-!
# The two-contact root lens

The reference support disk has diameter [0,1]. Its two crosscuts are
opposite circular caps through the tips, and the common region between
them is itself a normalized graph domain.
-/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489

private noncomputable abbrev coords := Complex.orthonormalBasisOneI.repr

/-- The two signs select the upper and lower sides of the root bigon. -/
noncomputable def rootLensArc (c : ℝ) (upper : Bool) (t : ℝ) : Plane :=
  coords ⟨t, if upper then circularCapHeight c t else -circularCapHeight c t⟩

/-- Open lens with the two opposite fixed-radius boundary arcs. -/
noncomputable def rootLens (c : ℝ) : Set Plane :=
  graphBand (Ioo 0 1) (-circularCapHeight c) (circularCapHeight c - (-circularCapHeight c))

private theorem cap_nonneg {c t : ℝ} (hc : 0 < c) (ht : t ∈ interval) : 0 ≤ circularCapHeight c t := by
  unfold circularCapHeight
  have hp := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  nlinarith [Real.sq_sqrt (show 0 ≤ c^2+t*(1-t) by positivity),Real.sqrt_nonneg (c^2+t*(1-t))]

private theorem cap_pos {c t : ℝ} (hc : 0 < c) (ht : t ∈ Ioo (0:ℝ) 1) : 0 < circularCapHeight c t := by
  unfold circularCapHeight
  have hp := mul_pos ht.1 (sub_pos.mpr ht.2)
  nlinarith [Real.sq_sqrt (show 0 ≤ c^2+t*(1-t) by positivity),Real.sqrt_nonneg (c^2+t*(1-t))]

private theorem cap_in_refDisk {c t v : ℝ} (hc : 0 < c) (ht : t ∈ Ioo (0:ℝ) 1)
    (hv : |v| ≤ circularCapHeight c t) :
    ‖(⟨t,v⟩ : ℂ) - (1/2:ℂ)‖ < 1/2 := by
  have htop := circularCapHeight_circle ⟨ht.1.le,ht.2.le⟩ c
  have hpos := cap_pos hc ht
  have hs : v^2 ≤ (circularCapHeight c t)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg v) hpos.le).mpr hv
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,show ((1/2:ℂ)).re = 1/2 by norm_num,
    show ((1/2:ℂ)).im = 0 by norm_num,sub_zero]
  nlinarith [mul_pos hc hpos]

theorem rootLensArc_start_end {c : ℝ} (hc : 0 < c) (u : Bool) :
    rootLensArc c u 0 = 0 ∧ rootLensArc c u 1 = coords 1 := by
  cases u <;> simp [rootLensArc,circularCapHeight,Real.sqrt_sq hc.le,show (⟨0,0⟩ : ℂ) = 0 from rfl,show (⟨1,0⟩ : ℂ) = 1 from rfl]

theorem rootLensArc_cont {c : ℝ} (hc : 0 < c) (u : Bool) :
    ContinuousOn (rootLensArc c u) interval := by
  have hf := (circularCapHeight_lipschitz hc).continuousOn
  cases u
  · exact coords.continuous.comp_continuousOn (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk hf.neg))
  · exact coords.continuous.comp_continuousOn (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk hf))

theorem rootLensArc_injective (c : ℝ) (u : Bool) : Function.Injective (rootLensArc c u) := by
  intro t s he
  exact congrArg Complex.re (coords.injective he)

theorem rootLensArc_interior_mem {c : ℝ} (hc : 0 < c) (u : Bool) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    rootLensArc c u t ∈ ball (coords (1/2)) (1/2) := by
  rw [mem_ball,rootLensArc,coords.isometry.dist_eq,dist_eq_norm]
  apply cap_in_refDisk hc ht
  cases u <;> simp [abs_of_pos (cap_pos hc ht)]

theorem rootLensArc_interiors_disjoint {c : ℝ} (hc : 0 < c) :
    Disjoint (cutInterior (rootLensArc c true)) (cutInterior (rootLensArc c false)) := by
  apply disjoint_left.mpr
  rintro _ ⟨t,ht,rfl⟩ ⟨s,hs,he⟩
  have h := coords.injective he
  have hst : s=t := congrArg Complex.re h
  have hval : -circularCapHeight c s = circularCapHeight c t := congrArg Complex.im h
  subst s
  linarith [cap_pos hc ht]

theorem rootLens_subset_refDisk {c : ℝ} (hc : 0 < c) : rootLens c ⊆ ball (coords (1/2)) (1/2) := by
  rintro _ ⟨s,hs,a,ha,rfl⟩
  rw [mem_ball,graphFiber,coords.isometry.dist_eq,dist_eq_norm]
  apply cap_in_refDisk hc hs
  change |-circularCapHeight c s + a*(circularCapHeight c s - -circularCapHeight c s)| ≤ _
  apply abs_le.mpr
  have hp := cap_pos hc hs
  constructor <;> nlinarith [mul_pos ha.1 hp, mul_pos (sub_pos.mpr ha.2) hp]

/-- The root lens, and all its bounded Möbius distortions, admit disk models
whose common distortion bound depends only on the chosen cap. -/
theorem rootLens_mobius_diskModels {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ α β γ δ : ℂ, α*δ-β*γ ≠ 0 →
      Bornology.IsBounded (fractionalLinearPlane α β γ δ '' rootLens c) →
      ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
        LipschitzWith k H.symm ∧ l*k ≤ D ∧ H '' ball 0 1 = fractionalLinearPlane α β γ δ '' rootLens c := by
  let L : ℝ≥0 := ⟨(2*c)⁻¹,by positivity⟩
  obtain ⟨D,hD,h⟩ := exists_disk_models_of_mobius_circular_top hc (show c<c+1 by linarith) L
  have hneg : LipschitzOnWith L (-circularCapHeight c) interval := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simpa [L] using (circularCapHeight_lipschitz hc).dist_le_mul s hs t ht
  refine ⟨D,hD,h _ hneg ?_ ?_ ?_⟩
  · simp [circularCapHeight,Real.sqrt_sq hc.le]
  · simp [circularCapHeight,Real.sqrt_sq hc.le]
  · intro s hs
    exact (neg_nonpos.mpr (cap_nonneg hc hs)).trans (cap_nonneg (by linarith) hs)

/-- A closed strip containing the lens and both circular sides. -/
noncomputable def rootClosedLens (c : ℝ) : Set Plane :=
  graphBand interval (-circularCapHeight c) (circularCapHeight c - (-circularCapHeight c))

theorem rootLens_subset_closedLens (c : ℝ) : rootLens c ⊆ rootClosedLens c := by
  rintro z ⟨s,hs,a,ha,rfl⟩
  exact ⟨s,⟨hs.1.le,hs.2.le⟩,a,⟨ha.1.le,ha.2.le⟩,rfl⟩

theorem isCompact_rootClosedLens (c : ℝ) : IsCompact (rootClosedLens c) := by
  let v (p : ℝ × ℝ) := graphFiber (-circularCapHeight c) (circularCapHeight c - (-circularCapHeight c)) p.1 p.2
  have hf : Continuous (circularCapHeight c) := by unfold circularCapHeight; fun_prop
  have hv : Continuous v := coords.continuous.comp (Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_fst.prodMk ((hf.comp continuous_fst).neg.add
      (continuous_snd.mul ((hf.comp continuous_fst).sub (hf.comp continuous_fst).neg)))))
  have he : v '' (interval ×ˢ interval) = rootClosedLens c := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.1,hp.1,p.2,hp.2,rfl⟩
    · rintro ⟨s,hs,a,ha,rfl⟩
      exact ⟨(s,a),⟨hs,ha⟩,rfl⟩
  exact he ▸ (isCompact_Icc.prod isCompact_Icc).image hv

theorem rootLensArc_mem_closedLens {c t : ℝ} (u : Bool) (ht : t ∈ interval) :
    rootLensArc c u t ∈ rootClosedLens c := by
  cases u
  · refine ⟨t,ht,0,⟨le_rfl,zero_le_one⟩,?_⟩
    simp [graphFiber,rootLensArc]
  · refine ⟨t,ht,1,⟨zero_le_one,le_rfl⟩,?_⟩
    simp [graphFiber,rootLensArc]

theorem rootClosedLens_cases {c : ℝ} (hc : 0 < c) {z : Plane} (hz : z ∈ rootClosedLens c) :
    z ∈ rootLens c ∨ ∃ u : Bool, ∃ t ∈ interval, rootLensArc c u t = z := by
  obtain ⟨s,hs,a,ha,rfl⟩ := hz
  have htip (t : ℝ) (h : t = 0 ∨ t = 1) : circularCapHeight c t = 0 := by
    rcases h with rfl|rfl <;> simp [circularCapHeight,Real.sqrt_sq hc.le]
  by_cases hs' : s ∈ Ioo (0:ℝ) 1
  · by_cases ha' : a ∈ Ioo (0:ℝ) 1
    · exact Or.inl ⟨s,hs',a,ha',rfl⟩
    · have he : a = 0 ∨ a = 1 := by
        by_contra! h
        exact ha' ⟨lt_of_le_of_ne ha.1 h.1.symm,lt_of_le_of_ne ha.2 h.2⟩
      rcases he with rfl|rfl
      · exact Or.inr ⟨false,s,hs,by simp [graphFiber,rootLensArc]⟩
      · exact Or.inr ⟨true,s,hs,by simp [graphFiber,rootLensArc]⟩
  · have he : s = 0 ∨ s = 1 := by
      by_contra! h
      exact hs' ⟨lt_of_le_of_ne hs.1 h.1.symm,lt_of_le_of_ne hs.2 h.2⟩
    exact Or.inr ⟨true,s,hs,by simp [graphFiber,rootLensArc,htip s he]⟩

theorem rootLensArc_mem_closedDisk {c : ℝ} (hc : 0 < c) (u : Bool) {t : ℝ} (ht : t ∈ interval) :
    rootLensArc c u t ∈ closedBall (coords (1/2)) (1/2) := by
  rcases eq_or_lt_of_le ht.1 with h|h
  · rw [← h,(rootLensArc_start_end hc u).1,mem_closedBall,dist_zero_left,coords.norm_map]
    norm_num
  rcases eq_or_lt_of_le ht.2 with h'|h'
  · rw [h',(rootLensArc_start_end hc u).2,mem_closedBall,coords.isometry.dist_eq,dist_eq_norm]
    norm_num
  exact ball_subset_closedBall (rootLensArc_interior_mem hc u ⟨h,h'⟩)

theorem rootClosedLens_subset_closedDisk {c : ℝ} (hc : 0 < c) :
    rootClosedLens c ⊆ closedBall (coords (1/2)) (1/2) := by
  intro z hz
  rcases rootClosedLens_cases hc hz with hm|⟨u,t,ht,rfl⟩
  · exact ball_subset_closedBall (rootLens_subset_refDisk hc hm)
  · exact rootLensArc_mem_closedDisk hc u ht

theorem rootLensArc_notMem_rootLens {c : ℝ} (hc : 0 < c) (u : Bool) (t : ℝ) :
    rootLensArc c u t ∉ rootLens c := by
  rintro ⟨s,hs,a,ha,he⟩
  have h := coords.injective he
  have hst : s=t := congrArg Complex.re h
  subst t
  have hp := cap_pos hc hs
  have hv := congrArg Complex.im h
  change -circularCapHeight c s + a*(circularCapHeight c s - -circularCapHeight c s) =
    (if u then circularCapHeight c s else -circularCapHeight c s) at hv
  cases u <;> simp only [Bool.false_eq_true,↓reduceIte] at hv <;>
    nlinarith [mul_pos ha.1 hp,mul_pos (sub_pos.mpr ha.2) hp]

end Mo510489