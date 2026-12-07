import Mo510489.BishopActualRootProtection

/-! # Uniform angle gap below the actual parent cut
This deliberately strengthens the previously checked oriented barrier proof:
retain the crossing-angle bound instead of discarding it. Candidate, not compiled.
-/
namespace Mo510489
open Set Metric Complex
open scoped ComplexConjugate
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000

theorem visible_descendant_uniform_cap₅ {P : Set OMA.S_mo_510489.Plane}
    (hp : JordanPolygon P) {x y s : OMA.S_mo_510489.Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) (hs : s ∈ sphere x (clearance P x))
    (hsN : s ∉ closure (medialNearArc hp hx hy hproper))
    (hsafe : s ∉ closedBall y (clearance P y)) {α ε η : ℝ}
    (hε : 0 < ε) (hεα : ε < α) (hη : 0 < η) (hηε : η < ε) (hαπ : α < Real.pi/2) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M := fun w : OMA.S_mo_510489.Plane => bishopMobius (e x) (e s) (e w)
    ∀ m ∈ sphere (e x) (clearance P x), ∀ θ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let a := (bishopMobius (e x) (e s) (f (-θ))).re
      let b := (bishopMobius (e x) (e s) (f θ)).re
      e '' medialNearArc hp hx hy hproper = f '' Ioo (-θ) θ →
      ∀ {τ : OMA.S_mo_510489.Curve}, OMA.S_mo_510489.IsCrosscut P τ →
      MapsTo τ OMA.S_mo_510489.interval (closedBall y (clearance P y)) →
      ∀ {c : ℂ} {h φ : ℝ}, 0 < h → 0 ≤ Real.cos φ →
      c.im-h*Real.sin φ ≤ 0 → c.im+h*Real.sin φ ≤ 0 →
      ((∃ δ : ℝ, 0 ≤ δ ∧ ε = δ + |φ| ∧
        MapsTo (M ∘ τ) (Ioo (0:ℝ) 1)
          ((fun w => c + exp ((φ:ℂ)*I)*w) '' (halfPlaneBentArc (-h) h (α-δ) '' Ioo 0 1))) ∨
      (∃ γ : ℝ, 0 < γ ∧ γ < Real.pi/2 ∧
        MapsTo (M ∘ τ) (Ioo (0:ℝ) 1)
          ((fun w => c + exp ((φ:ℂ)*I)*conj w) '' (halfPlaneBentArc (-h) h γ '' Ioo 0 1)))) →
      ∀ t ∈ Ioo (0:ℝ) 1, 0 < (M (τ t)).im →
        0 < orientedTopBarrier a b (α-η) (M (τ t)) := by
  intro e M m hm θ hθ f a b hgap τ hτ hball c h φ hh hcos hA hB hcaps t ht hvis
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
    obtain ⟨l,u,β,hlu,hβ,hβgap,hβα,hc,hr'⟩ := upward_chord_cap_crossing_angle hr hδ hε hεα hαπ
      hε' (show γ = α-δ from rfl) hrad hA hB hC (hsphere t ht) hvis
    obtain ⟨hal,hub,hvisArc⟩ := visible_descendant_circle_in_top_interval hp hx hy hproper
      hs hsN hsafe hβ hβα hαπ m hm θ hθ hgap τ l u hlu hτ hball
      (hc.symm ▸ hr'.symm ▸ hsphere') t ht hvis
    obtain ⟨j,hj,he⟩ := hvisArc
    change halfPlaneBentArc l u β j = M (τ t) at he
    rw [← he]
    exact orientedTopBarrier_pos_of_smaller_arc hal hlu hub hβ
      (show β < α-η by linarith) (show α-η < Real.pi/2 by linarith) hj
  · obtain ⟨_,⟨j,hj,rfl⟩,he⟩ := hcap ht
    exfalso
    apply hvis.not_ge
    change c + exp ((φ:ℂ)*I)*conj (halfPlaneBentArc (-h) h γ j) = M (τ t) at he
    rw [← he]
    exact downward_chord_cap_below hh hcos hγ hγπ hA hB hj



/-- Same actual children, with one fixed positive angle gap. -/
theorem RegularMedialStoppingTree.child_visible_below_uniform_cap₅
    {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo)
    (x : medialAxis P) (y : ↥(medialAxis P \ {x.val})) (hy : y.val ∈ T.child x.val) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let s := T.pole x (medialBranchOf y)
    let M := fun w : Plane => bishopMobius (e x.val) (e s) (e w)
    ∀ m ∈ sphere (e x.val) (clearance P x.val), ∀ θ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x.val) m
      let a := (bishopMobius (e x.val) (e s) (f (-θ))).re
      let b := (bishopMobius (e x.val) (e s) (f θ)).re
      e '' medialNearArc hp x.property y.property hproper = f '' Ioo (-θ) θ →
      ∀ τ ∈ T.cuts ⟨y.val,y.property.1,((T.child_spec x).2.1 y.val hy).1.child_ne_root T.root.property⟩,
        ∀ w ∈ cutInterior τ, 0 < (M w).im → 0 < orientedTopBarrier a b (α-η) (M w) := by
  intro e s M m hm θ hθ f a b hnear τ hτ w hw hvisible
  let C := bishopDiskCenter (e x.val) (e s) (e y.val) (clearance P y.val)
  let ε := Real.arcsin (T.threshold x)
  obtain ⟨hout,_,⟨A,B,_,hpair⟩,_⟩ := (T.child_spec x).2.1 y.val hy
  obtain ⟨z,hz⟩ := hp.exists_outward_at_two_contacts
    ⟨T.root.property,Ne.symm (hout.child_ne_root T.root.property)⟩ y.property.1 hproper hpair
  have hθ₀ := hlo.trans (T.threshold_bounds x).1
  have hθ₁ := (T.threshold_bounds x).2.trans_le hgap
  have hε : 0 < ε := Real.arcsin_pos.mpr hθ₀
  have hεα : ε < α := by
    have hh := Real.arcsin_lt_arcsin (show -1 ≤ T.threshold x by linarith) hθ₁ (Real.sin_le_one _)
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) hαπ.le] at hh
  have hηε : η < ε := by
    apply hηlo.trans_lt
    exact Real.arcsin_lt_arcsin (by linarith) (T.threshold_bounds x).1 (by linarith [hθ₁,Real.sin_le_one α])
  have hh : rootFarArcSineMax hp x.property hproper (e s) y < 1 := by
    rw [(T.controlled_child_endpoint hhi x y hy).1]
    linarith [(T.threshold_bounds x).2]
  have hQ := T.pole_spec x (medialBranchOf y)
  have hs := hQ.1.1
  have hdir := (T.cuts_spec ⟨y.val,y.property.1,hout.child_ne_root T.root.property⟩).1.2.2.1 τ hτ
  have hball : MapsTo τ interval (closedBall y.val (clearance P y.val)) := by
    intro t ht
    by_cases h₀ : t = 0
    · exact h₀ ▸ sphere_subset_closedBall hdir.2.2.1.2
    by_cases h₁ : t = 1
    · exact h₁ ▸ sphere_subset_closedBall hdir.2.2.2.1.2
    exact ball_subset_closedBall (hdir.2.2.2.2 (mem_image_of_mem _ ⟨
      lt_of_le_of_ne ht.1 (Ne.symm h₀),lt_of_le_of_ne ht.2 h₁⟩))
  rcases farArc_upper_or_lower hp x.property hproper hs y
    (hQ.2 y (mem_connectedComponentIn y.property)) hh with h|h
  · obtain ⟨δ,φ,hδ,hε',hh,hcos,hA,hB,hcap⟩ :=
      T.lower_child_cut_is_upward_cap hhi hαπ x y hy z hz h hεα
    obtain ⟨t,ht,rfl⟩ := hw
    have H := visible_descendant_uniform_cap₅ hp x.property y.property hproper hs
      (hQ.notMem_closed_nearArc hp x.property hproper y)
      (hQ.2 y (mem_connectedComponentIn y.property)) hε hεα hη hηε hαπ
      m hm θ hθ hnear hdir.1 hball hh hcos hA hB
      (Or.inl ⟨δ,hδ.le,hε',fun t ht => hcap τ hτ (mem_image_of_mem _ (mem_image_of_mem _ ht))⟩)
    exact H t ht hvisible
  · obtain ⟨_,_,_,_,_,_,_,_,hcut⟩ := T.signed_child_cut_model hhi hαπ (-1) (Or.inr rfl) x y hy z hz
      (by intro w hw; simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,Complex.neg_im,neg_lt_zero]
        using h w hw) hεα
    have him : ∀ w ∈ cutInterior τ, (M w).im ≤ 0 := by
      simpa only [if_neg (by norm_num : (-1:ℝ) ≠ 1)] using hcut τ hτ
    exact ((him w hw).not_gt hvisible).elim

end
end Mo510489
