import Mo510489.BishopUncutSubtree
import Mo510489.BishopTransformedCut
import Mo510489.BishopBentPoleInvariance

/-! # Orientation of a stopped far arc in its ancestor's chart -/

namespace Mo510489

open Set Metric Complex
open OMA.S_mo_510489

noncomputable section

/-- In the chart of its ancestor, a far arc with maximal tangent sine
strictly below one lies wholly on one open semicircle of its own
transformed support circle. -/
theorem farArc_upper_or_lower {P : Set Plane} (hp : JordanPolygon P) {x q : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hq : q ∈ sphere x (clearance P x))
    (z : ↥(medialAxis P \ {x})) (hsafe : q ∉ closedBall z.val (clearance P z.val))
    (hstop : rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z < 1) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F w := bishopMobius (e x) (e q) (e w)
    let C := bishopDiskCenter (e x) (e q) (e z.val) (clearance P z.val)
    (∀ w ∈ rootMedialFarArc hp hx hproper z, (F w-C).im < 0) ∨
      (∀ w ∈ rootMedialFarArc hp hx hproper z, 0 < (F w-C).im) := by
  intro e F C
  let A := rootMedialFarArc hp hx hproper z
  let R := bishopDiskRadius (e x) (e q) (e z.val) (clearance P z.val)
  let Y w := (F w-C).im
  obtain ⟨hR,_,hbound⟩ := normalized_closed_disk_bound hp hx hproper hq z hsafe le_rfl
  have hno {w : Plane} (hw : w ∈ A) : Y w ≠ 0 := by
    intro he
    have hnorm : ‖F w-C‖ = R := by rw [← dist_eq_norm]; exact mem_sphere.mp (hbound w hw).1
    have h := Complex.abs_re_eq_norm.mpr he
    have hlt := (hbound w hw).2.trans_lt (mul_lt_mul_of_pos_right hstop hR)
    change |(F w-C).re| < 1*R at hlt
    rw [h,hnorm,one_mul] at hlt
    exact hlt.false
  have hF : ContinuousOn F A := by
    intro w hw
    have hn : e w ≠ e q := fun h => hsafe (e.injective h ▸ sphere_subset_closedBall hw.1)
    exact ((hasDerivAt_bishopMobius hn).continuousAt.comp e.continuous.continuousAt).continuousWithinAt
  have hY : IsPreconnected (Y '' A) := (isPreconnected_rootMedialFarArc hp hx hproper z).image Y
    (Complex.continuous_im.comp_continuousOn (hF.sub continuousOn_const))
  by_cases hneg : ∀ w ∈ A, Y w < 0
  · exact Or.inl hneg
  · right
    push Not at hneg
    obtain ⟨w,hw,hpos⟩ := hneg
    intro v hv
    change 0 < Y v
    by_contra! he
    have hz := hY.ordConnected.out (mem_image_of_mem Y hv) (mem_image_of_mem Y hw) ⟨he,hpos⟩
    obtain ⟨s,hs,hs0⟩ := hz
    exact hno hs hs0

private theorem hasDerivAt_rotating_point (y m : ℂ) (t : ℝ) :
    HasDerivAt (supportCircleRotation y m) (I*(supportCircleRotation y m t-y)) t := by
  have hcoe : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) t
    exact (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
  have he := (Complex.hasDerivAt_exp ((t : ℂ)*I)).comp t (hcoe.mul_const I)
  have hd := (he.const_mul (m-y)).const_add y
  convert! hd using 1
  · funext s; simp [supportCircleRotation_apply]
  · simp [supportCircleRotation_apply]; ring

/-- Along the actual positively oriented boundary interval of a descendant
gap, its coordinates in the ancestor chart increase in real part on the
lower semicircle and decrease on the upper one. -/
theorem farArc_rotation_horizontal_order {P : Set Plane} (hp : JordanPolygon P) {x q : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hq : q ∈ sphere x (clearance P x))
    (z : ↥(medialAxis P \ {x})) (hsafe : q ∉ closedBall z.val (clearance P z.val))
    (hstop : rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z < 1)
    (m : ℂ) (l u : ℝ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let f := supportCircleRotation (e z.val) m
    let g t := bishopMobius (e x) (e q) (f t)
    let C := bishopDiskCenter (e x) (e q) (e z.val) (clearance P z.val)
    MapsTo (fun t => e.symm (f t)) (Icc l u) (rootMedialFarArc hp hx hproper z) →
    ((∀ t ∈ Icc l u, (g t-C).im < 0) ∧ StrictMonoOn (fun t => (g t).re) (Icc l u)) ∨
      ((∀ t ∈ Icc l u, 0 < (g t-C).im) ∧ StrictAntiOn (fun t => (g t).re) (Icc l u)) := by
  intro e f g C hfar
  let r := clearance P z.val
  let Δ := diskPolePower (e q) (e z.val) r
  have hr := clearance_pos hp.1 hproper z.property.1.1
  have hdist : r < ‖e z.val-e q‖ := by
    rw [← dist_eq_norm,e.isometry.dist_eq,dist_comm]
    exact lt_of_not_ge hsafe
  have hΔ : 0 < Δ := sub_pos.mpr ((sq_lt_sq₀ hr.le (norm_nonneg _)).mpr hdist)
  have hsph {t : ℝ} (ht : t ∈ Icc l u) : f t ∈ sphere (e z.val) r := by
    rw [mem_sphere,← e.apply_symm_apply (f t),e.isometry.dist_eq]
    exact mem_sphere.mp (hfar ht).1
  have hn {t : ℝ} (ht : t ∈ Icc l u) : f t ≠ e q := by
    intro he; apply hsafe
    have hh := sphere_subset_closedBall (hfar ht).1
    change e.symm (f t) ∈ closedBall z.val r at hh
    rwa [he,e.symm_apply_apply] at hh
  let k t := Δ/Complex.normSq (f t-e q)
  have hk {t : ℝ} (ht : t ∈ Icc l u) : 0 < k t := div_pos hΔ (Complex.normSq_pos.mpr (sub_ne_zero.mpr (hn ht)))
  have hg {t : ℝ} (ht : t ∈ Icc l u) : HasDerivAt (fun s => (g s).re) (-(k t*(g t-C).im)) t := by
    have h := hasDerivAt_bishopMobius_curve (x := e x) (hasDerivAt_rotating_point (e z.val) m t) (hn ht)
    rw [bishopMobius_tangent_on_transformed_sphere hΔ (hsph ht) (hn ht)] at h
    have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
    convert! h' using 1
    change -(k t*(g t-C).im) = ((k t : ℂ)*I*(g t-C)).re
    simp [Complex.mul_re,Complex.mul_im]
  have hc : ContinuousOn (fun t => (g t).re) (Icc l u) := fun _ ht => (hg ht).continuousAt.continuousWithinAt
  rcases farArc_upper_or_lower hp hx hproper hq z hsafe hstop with hl|hu
  · left
    have hside (t : ℝ) (ht : t ∈ Icc l u) : (g t-C).im < 0 := by
      have h := hl _ (hfar ht)
      change (bishopMobius (e x) (e q) (e (e.symm (f t)))-C).im < 0 at h
      rwa [e.apply_symm_apply] at h
    refine ⟨hside,strictMonoOn_of_deriv_pos (convex_Icc ..) hc ?_⟩
    intro t ht
    rw [(hg (interior_subset ht)).deriv]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (hk (interior_subset ht)) (hside t (interior_subset ht)))
  · right
    have hside (t : ℝ) (ht : t ∈ Icc l u) : 0 < (g t-C).im := by
      have h := hu _ (hfar ht)
      change 0 < (bishopMobius (e x) (e q) (e (e.symm (f t)))-C).im at h
      rwa [e.apply_symm_apply] at h
    refine ⟨hside,strictAntiOn_of_deriv_neg (convex_Icc ..) hc ?_⟩
    intro t ht
    rw [(hg (interior_subset ht)).deriv]
    exact neg_neg_of_pos (mul_pos (hk (interior_subset ht)) (hside t (interior_subset ht)))

/-- For every actual outgoing component at a stopped child, the two
endpoints of its gap are the contact endpoints in increasing angular
order. The sign of the semicircle determines their horizontal order in
the ancestor chart. -/
theorem JordanPolygon.outgoing_gap_horizontal_order {P : Set Plane} (hp : JordanPolygon P)
    {x q y : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (hq : q ∈ sphere x (clearance P x)) (z : ↥(medialAxis P \ {x}))
    (hy : y ∈ medialAxis P \ {z.val})
    (hdiff : y ∉ connectedComponentIn (medialAxis P \ {z.val}) x)
    (hsafe : q ∉ closedBall z.val (clearance P z.val))
    (hstop : rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z < 1) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ m ∈ sphere (e z.val) (clearance P z.val), ∃ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e z.val) m
      let g t := bishopMobius (e x) (e q) (f t)
      let C := bishopDiskCenter (e x) (e q) (e z.val) (clearance P z.val)
      e '' medialNearArc hp z.property.1 hy hproper = f '' Ioo (-δ) δ ∧
      f (-δ) ∈ e '' medialContacts P z.val ∧ f δ ∈ e '' medialContacts P z.val ∧
      (((∀ t ∈ Icc (-δ) δ, (g t-C).im < 0) ∧ StrictMonoOn (fun t => (g t).re) (Icc (-δ) δ)) ∨
       ((∀ t ∈ Icc (-δ) δ, 0 < (g t-C).im) ∧ StrictAntiOn (fun t => (g t).re) (Icc (-δ) δ))) := by
  intro e
  have hx' : x ∈ medialAxis P \ {z.val} := ⟨hx,fun he => z.property.2 he.symm⟩
  obtain ⟨m,hm,δ,hδ,hgap,hleft,hright,_,_⟩ := exists_medialNearArc_rotation hp z.property.1 hy hproper
  let f := supportCircleRotation (e z.val) m
  let N := medialNearArc hp z.property.1 hy hproper
  have hf : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]; fun_prop
  have hcl : f '' Icc (-δ) δ ⊆ closure (e '' N) := by
    rw [show e '' N = f '' Ioo (-δ) δ from hgap,← closure_Ioo (show -δ ≠ δ by linarith [hδ.1])]
    exact image_closure_subset_closure_image hf
  have hr : ‖m-e z.val‖ = clearance P z.val := by rw [← dist_eq_norm]; exact mem_sphere.mp hm
  have hfar : MapsTo (fun t => e.symm (f t)) (Icc (-δ) δ) (rootMedialFarArc hp hx hproper z) := by
    intro t ht
    have hc := image_closure_subset_closure_image e.symm.continuous
      (mem_image_of_mem e.symm (hcl (mem_image_of_mem f ht)))
    rw [← image_comp,e.symm_comp_self,image_id] at hc
    refine ⟨?_,fun h => disjoint_left.mp (hp.nearArc_disjoint_closure_other z.property.1 hx' hy hproper hdiff) h hc⟩
    rw [mem_sphere,← e.isometry.dist_eq,e.apply_symm_apply,dist_eq_norm]
    simp [f,supportCircleRotation_apply,Complex.norm_exp,Complex.mul_re,hr]
  exact ⟨m,hm,δ,hδ,hgap,hleft,hright,farArc_rotation_horizontal_order hp hx hproper hq z hsafe hstop m (-δ) δ hfar⟩

end

end Mo510489
