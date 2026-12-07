import Mo510489.BishopAncestorBarrier

/-! # The quantitative smaller crossing angle in tilted chord coordinates -/

namespace Mo510489

open Set Metric Complex
open scoped ComplexConjugate

noncomputable section

private theorem midpoint_height_le {m h φ : ℝ}
    (hA : m-h*Real.sin φ ≤ 0) (hB : m+h*Real.sin φ ≤ 0) :
    m ≤ -h * |Real.sin φ| := by
  rcases le_total 0 (Real.sin φ) with h₁|h₁
  · rw [abs_of_nonneg h₁]
    linarith
  · rw [abs_of_nonpos h₁]
    linarith

/-- In the downward orientation a bent circular arc over a tilted chord
with both endpoints below the real axis stays below the real axis. -/
theorem downward_chord_cap_below {m : ℂ} {h φ γ : ℝ} (hh : 0 < h)
    (hcos : 0 ≤ Real.cos φ) (hγ : 0 < γ) (hγπ : γ < Real.pi/2)
    (hA : m.im-h*Real.sin φ ≤ 0) (hB : m.im+h*Real.sin φ ≤ 0)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (m + exp ((φ:ℂ)*I) * conj (halfPlaneBentArc (-h) h γ t)).im ≤ 0 := by
  let w := halfPlaneBentArc (-h) h γ t
  have hr := halfPlaneBentArc_inside_diameter_disk (a := -h) (b := h) (by linarith) hγ hγπ ht
  have hnorm : ‖w‖ < h := by
    simpa [w,show (h - -h)/2 = h by ring] using mem_ball.mp hr
  have hre := (Complex.abs_re_le_norm w).trans hnorm.le
  have him : 0 ≤ w.im := (halfPlaneBentArc_im_pos (a := -h) (b := h) (by linarith) hγ hγπ ht).le
  have hprod : w.re * Real.sin φ ≤ h * |Real.sin φ| := calc
    _ ≤ |w.re * Real.sin φ| := le_abs_self _
    _ = |w.re| * |Real.sin φ| := abs_mul .. 
    _ ≤ _ := mul_le_mul_of_nonneg_right hre (abs_nonneg _)
  change (m + exp ((φ:ℂ)*I) * conj w).im ≤ 0
  simp only [add_im,mul_im,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im,conj_im,conj_re]
  nlinarith only [hprod,midpoint_height_le hA hB,mul_nonneg hcos him]

/-- Let φ be the chord slope, δ the half-angle of the far arc, and α the bend
angle. For the upward choice the cap half-angle is γ = α−δ and the stopping
angle is ε = δ+|φ|. Visibility and the two endpoint heights then give real
intercepts of the circle and a crossing angle β ≤ α−ε, uniformly in the
scale and in the absolute height of the chord. -/
theorem upward_chord_cap_crossing_angle {C w : ℂ} {m h r φ δ α ε γ : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hε : 0 < ε) (hεα : ε < α) (hαπ : α < Real.pi/2)
    (hang : ε = δ + |φ|) (hbend : γ = α-δ) (hwidth : h = r * Real.sin γ)
    (hA : m-h*Real.sin φ ≤ 0) (hB : m+h*Real.sin φ ≤ 0)
    (hC : C.im = m - r * Real.cos γ * Real.cos φ)
    (hw : w ∈ sphere C r) (hvisible : 0 < w.im) :
    ∃ a b β : ℝ, a < b ∧ 0 < β ∧ β ≤ α-ε ∧ β < α ∧
      halfPlaneArcCenter a b β = C ∧ arcRadius a b β = r := by
  have hγ : 0 < γ := by linarith [abs_nonneg φ]
  have hγπ : γ < Real.pi := by linarith [Real.pi_pos]
  have hsγ := Real.sin_pos_of_pos_of_lt_pi hγ hγπ
  have hφ : |φ| ≤ Real.pi := by linarith [Real.pi_pos]
  have hmid := midpoint_height_le hA hB
  have hcent : C.im ≤ -r * Real.cos (α-ε) := by
    rw [show α-ε = γ-|φ| by linarith,Real.cos_sub,Real.cos_abs,
      ← Real.abs_sin_eq_sin_abs_of_abs_le_pi hφ]
    rw [hwidth] at hmid
    nlinarith only [hmid,hC]
  have hv : w.im - C.im ≤ r := by
    have hd : ‖w - C‖ = r := by simpa only [mem_sphere,dist_eq_norm] using hw
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm (w-C)).trans_eq hd)
  let u := -C.im/r
  have hcu : Real.cos (α-ε) ≤ u := (le_div_iff₀ hr).mpr (by linarith [mul_comm r (Real.cos (α-ε))])
  have hu : u < 1 := (div_lt_iff₀ hr).mpr (by linarith)
  let β := Real.arccos u
  have hβ : 0 < β := Real.arccos_pos.mpr hu
  have hβα : β ≤ α-ε := by
    have h := Real.antitone_arccos hcu
    rwa [Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])] at h
  have hβcos : Real.cos β = u := Real.cos_arccos ((Real.neg_one_le_cos _).trans hcu) hu.le
  have hβsin := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [Real.pi_pos])
  let a := C.re-r*Real.sin β
  let b := C.re+r*Real.sin β
  have hrad : arcRadius a b β = r := by dsimp [arcRadius,a,b]; field_simp [hβsin.ne']; ring
  refine ⟨a,b,β,by dsimp [a,b]; linarith [mul_pos hr hβsin],hβ,hβα,by linarith,?_,hrad⟩
  apply Complex.ext
  · change (a+b)/2 = C.re
    dsimp [a,b]; ring
  · change -(arcRadius a b β*Real.cos β) = C.im
    rw [hrad,hβcos]
    dsimp [u]; field_simp [hr.ne']


/-- Disjointness of the physical curves follows from the oriented short-cap
description in the parent normalization. The visible cap case uses the
uniform angle gap, and the downward cap case never reaches the parent disk. -/
theorem disjoint_topCut_of_oriented_chord_cap {P : Set OMA.S_mo_510489.Plane}
    (hp : JordanPolygon P) {x y s : OMA.S_mo_510489.Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) (hs : s ∈ sphere x (clearance P x))
    (hsN : s ∉ closure (medialNearArc hp hx hy hproper))
    (hsafe : s ∉ closedBall y (clearance P y)) {α ε : ℝ}
    (hε : 0 < ε) (hεα : ε < α) (hαπ : α < Real.pi/2) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M := fun w : OMA.S_mo_510489.Plane => bishopMobius (e x) (e s) (e w)
    ∀ m ∈ sphere (e x) (clearance P x), ∀ θ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let a := (bishopMobius (e x) (e s) (f (-θ))).re
      let b := (bishopMobius (e x) (e s) (f θ)).re
      e '' medialNearArc hp hx hy hproper = f '' Ioo (-θ) θ →
      ∀ {σ τ : OMA.S_mo_510489.Curve}, OMA.S_mo_510489.IsCrosscut P τ →
      MapsTo τ OMA.S_mo_510489.interval (closedBall y (clearance P y)) →
      cutInterior σ = cutInterior (planeBentCrosscut (e x) (e s) a b α) →
      ∀ {c : ℂ} {h φ : ℝ}, 0 < h → 0 ≤ Real.cos φ →
      c.im-h*Real.sin φ ≤ 0 → c.im+h*Real.sin φ ≤ 0 →
      ((∃ δ : ℝ, 0 ≤ δ ∧ ε = δ + |φ| ∧
        MapsTo (M ∘ τ) (Ioo (0:ℝ) 1)
          ((fun w => c + exp ((φ:ℂ)*I)*w) '' (halfPlaneBentArc (-h) h (α-δ) '' Ioo 0 1))) ∨
      (∃ γ : ℝ, 0 < γ ∧ γ < Real.pi/2 ∧
        MapsTo (M ∘ τ) (Ioo (0:ℝ) 1)
          ((fun w => c + exp ((φ:ℂ)*I)*conj w) '' (halfPlaneBentArc (-h) h γ '' Ioo 0 1)))) →
      Disjoint (cutInterior σ) (cutInterior τ) := by
  intro e M m hm θ hθ f a b hgap σ τ hτ hball hσ c h φ hh hcos hA hB hcaps
  by_contra hdis
  obtain ⟨w,hwσ,hwτ⟩ := not_disjoint_iff_nonempty_inter.mp hdis
  obtain ⟨u,hu,heu⟩ := hσ ▸ hwσ
  obtain ⟨t,ht,het⟩ := hwτ
  have hR : ‖e s - e x‖ = clearance P x := by rw [← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp hs
  have hqx := sub_ne_zero.mp (norm_pos_iff.mp (hR ▸ clearance_pos hp.1 hproper hx.1))
  have hmc : ‖m-e x‖ = clearance P x := by rw [← dist_eq_norm]; exact mem_sphere.mp hm
  have hθ' : -θ < θ := by linarith [hθ.1]
  have hF : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hs' : e s ∉ f '' Icc (-θ) θ := by
    intro hh
    rw [← closure_Ioo hθ'.ne] at hh
    have he := image_closure_subset_closure_image hF hh
    rw [← hgap] at he
    apply hsN
    have hpre := image_closure_subset_closure_image e.symm.continuous (mem_image_of_mem e.symm he)
    rw [e.symm_apply_apply, ← image_comp, e.symm_comp_self, image_id] at hpre
    exact hpre
  have hab : a < b := bishopMobius_re_strictMonoOn_rotated_gap
    (hmc ▸ clearance_pos hp.1 hproper hx.1) (hR.trans hmc.symm) hs'
    ⟨le_rfl,hθ'.le⟩ ⟨hθ'.le,le_rfl⟩ hθ'
  have huPos := halfPlaneBentArc_im_pos hab (hε.trans hεα) hαπ hu
  have hn : halfPlaneBentArc a b α u ≠ -I := by intro he; rw [he] at huPos; norm_num at huPos
  have hMv : M (τ t) = halfPlaneBentArc a b α u := by
    rw [het,← heu]
    change bishopMobius _ _ (e (e.symm _)) = _
    rw [e.apply_symm_apply]
    exact bishopMobius_bishopMobiusInverse hqx hn
  have hvis : 0 < (M (τ t)).im := hMv ▸ huPos
  rcases hcaps with ⟨δ,hδ,hε',hcap⟩ | ⟨γ,hγ,hγπ,hcap⟩
  · let γ := α-δ
    have hγ : 0 < γ := by dsimp only [γ]; linarith [abs_nonneg φ]
    have hγπ : γ < Real.pi/2 := by dsimp only [γ]; linarith
    let r := arcRadius (-h) h γ
    have hr : 0 < r := arcRadius_pos (by linarith) hγ hγπ
    let q := exp ((φ:ℂ)*I)
    let C := c+q*halfPlaneArcCenter (-h) h γ
    have hC : C.im = c.im-r*Real.cos γ*Real.cos φ := by
      change (c+q*⟨(-h+h)/2,-(r*Real.cos γ)⟩).im = _
      simp only [q,add_im,mul_im,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im]
      ring
    have hrad : h = r*Real.sin γ := by
      have hsine := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith [Real.pi_pos])
      dsimp only [r,arcRadius]
      field_simp [hsine.ne']
      ring
    have hsphere : ∀ v ∈ Ioo (0:ℝ) 1, M (τ v) ∈ sphere C r := by
      intro v hv
      obtain ⟨_,⟨j,_,rfl⟩,he⟩ := hcap hv
      change c+q*halfPlaneBentArc (-h) h γ j = M (τ v) at he
      rw [← he,mem_sphere,dist_eq_norm,show c+q*halfPlaneBentArc (-h) h γ j-C =
        q*(halfPlaneBentArc (-h) h γ j-halfPlaneArcCenter (-h) h γ) by dsimp only [C]; ring,
        norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,← dist_eq_norm]
      exact mem_sphere.mp (halfPlaneBentArc_mem_sphere _ _ _ _ hr.le)
    have hcont : ContinuousOn (M ∘ τ) OMA.S_mo_510489.interval := by
      have hecont : ContinuousOn (fun t => e (τ t)) OMA.S_mo_510489.interval :=
        e.continuous.comp_continuousOn hτ.1
      intro v hv
      have hn' : e (τ v) ≠ e s := fun he => hsafe (e.injective he ▸ hball hv)
      exact ContinuousAt.comp_continuousWithinAt (f := fun v : ℝ => e (τ v))
        (hasDerivAt_bishopMobius (x := e x) hn').continuousAt (hecont v hv)
    have hsphere' : MapsTo (M ∘ τ) OMA.S_mo_510489.interval (sphere C r) := by
      have hcl : closure (Ioo (0:ℝ) 1) = OMA.S_mo_510489.interval := closure_Ioo zero_ne_one
      rw [← hcl]
      have h := (show MapsTo (M ∘ τ) (Ioo (0:ℝ) 1) (sphere C r) from hsphere).closure_of_continuousOn
        (hcl.symm ▸ hcont)
      simpa only [isClosed_sphere.closure_eq] using h
    obtain ⟨l,u,β,hlu,hβ,_,hβα,hc,hr'⟩ := upward_chord_cap_crossing_angle hr hδ hε hεα hαπ
      hε' (show γ = α-δ from rfl) hrad hA hB hC (hsphere t ht) hvis
    exact hdis (disjoint_topCut_of_descendant_circle hp hx hy hproper hs hsN hsafe hβ hβα hαπ
      m hm θ hθ hgap σ τ l u hlu hτ hball hσ (hc.symm ▸ hr'.symm ▸ hsphere'))
  · obtain ⟨_,⟨j,hj,rfl⟩,he⟩ := hcap ht
    apply hvis.not_ge
    change c + exp ((φ:ℂ)*I)*conj (halfPlaneBentArc (-h) h γ j) = M (τ t) at he
    rw [← he]
    exact downward_chord_cap_below hh hcos hγ hγπ hA hB hj


end
end Mo510489
