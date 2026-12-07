import Mo510489.BishopActualChildCap

/-! # Oriented adjacent-stop barrier (including the root)
The existing separation lemmas are strengthened to a strict signed cap inequality.
No new axioms or proof placeholders. Local compilation pending.
-/
namespace Mo510489
open Set Metric Complex
open scoped ComplexConjugate
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 1000000

/-- Positive on the open circular cap below the top arc in the upper half-plane. -/
def orientedTopBarrier (a b α : ℝ) (z : ℂ) : ℝ :=
  (z.re-a)*(b-z.re)-z.im^2-(b-a)*(Real.cos α/Real.sin α)*z.im

private theorem oriented_bentArc_equation {a b α : ℝ} (_hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi/2) (t : ℝ) :
    let w := halfPlaneBentArc a b α t
    Real.sin α * ((w.re-a)*(b-w.re)-w.im^2) = Real.cos α*(b-a)*w.im := by
  intro w
  let r := arcRadius a b α
  let u := α*(2*t-1)
  have hscale : 2*r*Real.sin α = b-a := by
    dsimp [r,arcRadius]
    field_simp [(Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])).ne']
  have hre : w.re = (a+b)/2+r*Real.sin u := rfl
  have him : w.im = r*(Real.cos u - Real.cos α) := rfl
  rw [hre,him]
  have hl : (a+b)/2 + r*Real.sin u - a = r*(Real.sin α+Real.sin u) := by linarith
  have hu : b-((a+b)/2 + r*Real.sin u) = r*(Real.sin α-Real.sin u) := by linarith
  rw [hl,hu,← hscale]
  have htrig : (Real.sin α+Real.sin u)*(Real.sin α-Real.sin u) -
      (Real.cos u-Real.cos α)^2 = 2*Real.cos α*(Real.cos u-Real.cos α) := by
    nlinarith only [Real.sin_sq_add_cos_sq α,Real.sin_sq_add_cos_sq u]
  linear_combination r^2 * Real.sin α * htrig

private def orientedArcLevel (a b u h : ℝ) : ℝ := ((u-a)*(b-u)-h^2)/(b-a)

private theorem orientedArcLevel_mono_interval {a b c d u h : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hu : u ∈ Icc c d) :
    orientedArcLevel c d u h ≤ orientedArcLevel a b u h := by
  have hab := hac.trans_lt (hcd.trans_le hdb)
  apply (div_le_div_iff₀ (sub_pos.mpr hcd) (sub_pos.mpr hab)).mpr
  have h₁ := mul_nonneg (sub_nonneg.mpr hac)
    (mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr (hu.2.trans hdb)))
  have h₂ := mul_nonneg (sub_nonneg.mpr hdb)
    (mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr (hac.trans hu.1)))
  have h₃ := mul_nonneg (sq_nonneg h) (show 0 ≤ (c-a)+(b-d) by linarith)
  nlinarith only [h₁,h₂,h₃]

private theorem orientedArcLevel_on_bentArc {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi/2) (t : ℝ) :
    let w := halfPlaneBentArc a b α t
    orientedArcLevel a b w.re w.im = (Real.cos α/Real.sin α)*w.im := by
  intro w
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  unfold orientedArcLevel
  field_simp [hs.ne',(sub_pos.mpr hab).ne']
  have h := oriented_bentArc_equation hab hα hαπ t
  change Real.sin α * (((w.re-a)*(b-w.re))-w.im^2) = _ at h
  linear_combination h

theorem orientedTopBarrier_on_arc {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi/2) (t : ℝ) :
    orientedTopBarrier a b α (halfPlaneBentArc a b α t) = 0 := by
  have h := orientedArcLevel_on_bentArc hab hα hαπ t
  dsimp only [orientedArcLevel] at h
  have he := (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp h
  unfold orientedTopBarrier
  nlinarith only [he]

/-- A visible smaller-angle arc lies strictly in the lower cap, not merely
away from the top edge. -/
theorem orientedTopBarrier_pos_of_smaller_arc {a b c d α β t : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hβ : 0 < β)
    (hβα : β < α) (hαπ : α < Real.pi/2) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < orientedTopBarrier a b α (halfPlaneBentArc c d β t) := by
  let z := halfPlaneBentArc c d β t
  have hab := hac.trans_lt (hcd.trans_le hdb)
  have hα := hβ.trans hβα
  have hβπ := hβα.trans hαπ
  have hz := halfPlaneBentArc_im_pos hcd hβ hβπ ht
  have hsinα := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hsinβ := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [Real.pi_pos])
  have hcot : Real.cos α/Real.sin α < Real.cos β/Real.sin β := by
    apply (div_lt_div_iff₀ hsinα hsinβ).mpr
    have h := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hβα)
      (show α-β < Real.pi by linarith [Real.pi_pos])
    rw [Real.sin_sub] at h
    linarith
  have hleft : z.re ∈ Icc c d := by
    have hbound := halfPlaneBentArc_inside_diameter_disk hcd hβ hβπ ht
    have h := (Complex.abs_re_le_norm (z-(((c+d)/2 : ℝ) : ℂ))).trans_lt
      (show ‖z-(((c+d)/2 : ℝ) : ℂ)‖ < (d-c)/2 by simpa only [dist_eq_norm] using mem_ball.mp hbound)
    simp only [Complex.sub_re,Complex.ofReal_re,abs_lt] at h
    constructor <;> linarith [h.1,h.2]
  have hsmall := orientedArcLevel_on_bentArc hcd hβ hβπ t
  have hmono := orientedArcLevel_mono_interval (h := z.im) hac hcd hdb hleft
  change orientedArcLevel c d z.re z.im = _ at hsmall
  rw [hsmall] at hmono
  have hlt := (mul_lt_mul_of_pos_right hcot hz).trans_le hmono
  have H := (lt_div_iff₀ (sub_pos.mpr hab)).mp hlt
  change (Real.cos α / Real.sin α * z.im) * (b-a) <
    (z.re-a)*(b-z.re)-z.im^2 at H
  change 0 < orientedTopBarrier a b α z
  unfold orientedTopBarrier
  nlinarith only [H]

private theorem real_intercepts_of_visible_circle_arc {g : ℝ → ℂ} {c d β : ℝ}
    (hcd : c < d) (hβ : 0 < β) (hβπ : β < Real.pi/2)
    (hc : ContinuousOn g interval) (hinj : InjOn g interval)
    (h₀ : (g 0).im ≤ 0) (h₁ : (g 1).im ≤ 0)
    (hsphere : MapsTo g interval (sphere (halfPlaneArcCenter c d β) (arcRadius c d β)))
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hpos : 0 < (g t).im) :
    ∀ r ∈ ({c,d} : Set ℝ), ∃ u ∈ interval, g u = (r : ℂ) := by
  let f := fun t => (g t).im
  have hf : ContinuousOn f interval := Complex.continuous_im.comp_continuousOn hc
  have hleft : Icc 0 t ⊆ interval := fun _ hs => ⟨hs.1,hs.2.trans ht.2.le⟩
  have hright : Icc t 1 ⊆ interval := fun _ hs => ⟨ht.1.le.trans hs.1,hs.2⟩
  obtain ⟨u,hu,heu⟩ := intermediate_value_Icc ht.1.le (hf.mono hleft)
    (show (0 : ℝ) ∈ Icc (f 0) (f t) from ⟨h₀,hpos.le⟩)
  obtain ⟨v,hv,hev⟩ := intermediate_value_Icc' ht.2.le (hf.mono hright)
    (show (0 : ℝ) ∈ Icc (f 1) (f t) from ⟨h₁,hpos.le⟩)
  have hune : u ≠ v := by
    intro he
    have hut := le_antisymm hu.2 (he ▸ hv.1)
    exact hpos.ne' (hut ▸ heu)
  have hU := (halfPlaneArcCircle_real_or_visible hcd hβ hβπ (hsphere (hleft hu))).1 heu
  have hV := (halfPlaneArcCircle_real_or_visible hcd hβ hβπ (hsphere (hright hv))).1 hev
  have hUV : (g u).re ≠ (g v).re := fun he =>
    hune (hinj (hleft hu) (hright hv) (Complex.ext he (heu.trans hev.symm)))
  have rep {i : ℝ} (hi : i ∈ interval) (hz : f i = 0) {r : ℝ} (he : (g i).re = r) :
      ∃ u ∈ interval, g u = (r : ℂ) := ⟨i,hi,Complex.ext he hz⟩
  rintro r (rfl|hr)
  · rcases hU with hu'|hu'
    · exact rep (hleft hu) heu hu'
    · rcases hV with hv'|hv'
      · exact rep (hright hv) hev hv'
      · exact (hUV (hu'.trans hv'.symm)).elim
  · obtain rfl : r = d := hr
    rcases hU with hu'|hu'
    · rcases hV with hv'|hv'
      · exact (hUV (hu'.trans hv'.symm)).elim
      · exact rep (hright hv) hev hv'
    · exact rep (hleft hu) heu hu'

theorem visible_descendant_circle_in_top_interval {P : Set Plane} (hp : JordanPolygon P)
    {x y s : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hs : s ∈ sphere x (clearance P x))
    (hsN : s ∉ closure (medialNearArc hp hx hy hproper))
    (hsafe : s ∉ closedBall y (clearance P y))
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (hαπ : α < Real.pi/2) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M := fun w : Plane => bishopMobius (e x) (e s) (e w)
    ∀ m ∈ sphere (e x) (clearance P x), ∀ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let a := (bishopMobius (e x) (e s) (f (-δ))).re
      let b := (bishopMobius (e x) (e s) (f δ)).re
      e '' medialNearArc hp hx hy hproper = f '' Ioo (-δ) δ →
      ∀ (τ : Curve) (c d : ℝ), c < d → IsCrosscut P τ →
      MapsTo τ interval (closedBall y (clearance P y)) →
      MapsTo (fun t => M (τ t)) interval (sphere (halfPlaneArcCenter c d β) (arcRadius c d β)) →
      ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (M (τ t)).im →
        a ≤ c ∧ d ≤ b ∧ M (τ t) ∈ halfPlaneBentArc c d β '' Ioo 0 1 := by
  intro e M m hm δ hδ f a b hnear τ c d hcd hτ hball hcircle t ht him
  let g := fun t => M (τ t)
  have hn (t : ℝ) (ht : t ∈ interval) : e (τ t) ≠ e s := fun he => hsafe (e.injective he ▸ hball ht)
  have hR : ‖e s-e x‖ = clearance P x := by
    rw [← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp hs
  have hqx := sub_ne_zero.mp (norm_pos_iff.mp (hR ▸ clearance_pos hp.1 hproper hx.1))
  have hecont : ContinuousOn (fun t => e (τ t)) interval := e.continuous.comp_continuousOn hτ.1
  have hMcont : ContinuousOn g interval := by
    intro t ht
    exact ContinuousAt.comp_continuousWithinAt (f := fun v : ℝ => e (τ v))
      (hasDerivAt_bishopMobius (x := e x) (hn t ht)).continuousAt (hecont t ht)
  have hMinj : InjOn g interval := by
    intro t ht u hu he
    have h := congrArg (bishopMobiusInverse (e x) (e s)) he
    change bishopMobiusInverse _ _ (bishopMobius _ _ (e (τ t))) =
      bishopMobiusInverse _ _ (bishopMobius _ _ (e (τ u))) at h
    rw [bishopMobiusInverse_bishopMobius hqx (hn t ht),bishopMobiusInverse_bishopMobius hqx (hn u hu)] at h
    exact hτ.2.1 ht hu (e.injective h)
  have hbelow {t : ℝ} (ht : t ∈ interval) (hfront : τ t ∈ frontier P) : (g t).im ≤ 0 := by
    by_contra! h
    have hlt := (bishopMobius_im_pos_iff (hn t ht)).mp h
    rw [hR,← dist_eq_norm,e.isometry.dist_eq] at hlt
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hfront
      (ball_clearance_subset P x (mem_ball.mpr hlt))
  have hf : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hcl : f '' Icc (-δ) δ ⊆ closure (e '' medialNearArc hp hx hy hproper) := by
    rw [hnear,← closure_Ioo (show -δ ≠ δ by linarith [hδ.1])]
    exact image_closure_subset_closure_image hf
  have hmiss : e s ∉ f '' Icc (-δ) δ := by
    intro h
    have hh := image_closure_subset_closure_image e.symm.continuous (mem_image_of_mem e.symm (hcl h))
    rw [e.symm_apply_apply,← image_comp,e.symm_comp_self,image_id] at hh
    exact hsN hh
  have hmR : ‖m-e x‖ = clearance P x := by rw [← dist_eq_norm]; exact mem_sphere.mp hm
  have hspan : -δ < δ := by linarith [hδ.1]
  have hab : a < b := bishopMobius_re_strictMonoOn_rotated_gap
    (hmR ▸ clearance_pos hp.1 hproper hx.1) (hR.trans hmR.symm) hmiss
    (left_mem_Icc.mpr hspan.le) (right_mem_Icc.mpr hspan.le) hspan
  have hp₀ : (g 0).im ≤ 0 := hbelow (left_mem_Icc.mpr zero_le_one) hτ.2.2.1
  have hp₁ : (g 1).im ≤ 0 := hbelow (right_mem_Icc.mpr zero_le_one) hτ.2.2.2.1
  have hends := real_intercepts_of_visible_circle_arc hcd hβ (hβα.trans hαπ)
    hMcont hMinj hp₀ hp₁ hcircle ht him
  have hphys : τ t ∈ ball x (clearance P x) := by
    have hi := (bishopMobius_im_pos_iff (hn t (Ioo_subset_Icc_self ht))).mp him
    rwa [hR,← dist_eq_norm,e.isometry.dist_eq] at hi
  have hover : dist x y < clearance P x + clearance P y := by
    have hh := dist_triangle x (τ t) y
    rw [dist_comm x (τ t)] at hh
    exact hh.trans_lt (add_lt_add_of_lt_of_le (mem_ball.mp hphys) (mem_closedBall.mp (hball (Ioo_subset_Icc_self ht))))
  have hends' (r : ℝ) (hr : r ∈ ({c,d} : Set ℝ)) :
      ∃ w ∈ sphere x (clearance P x) ∩ closedBall y (clearance P y),
        diskPoleCoordinate x s w = r := by
    obtain ⟨v,hv,he⟩ := hends r hr
    refine ⟨τ v,⟨?_,hball hv⟩,congrArg Complex.re he⟩
    rw [mem_sphere,← e.isometry.dist_eq,dist_eq_norm,← hR]
    exact (bishopMobius_im_eq_zero_iff (hn v hv)).mp (by change (g v).im = 0; rw [he]; rfl)
  obtain ⟨w,hw,hew⟩ := hends' c (mem_insert _ _)
  obtain ⟨v,hv,hev⟩ := hends' d (mem_insert_of_mem _ rfl)
  have hc := closedDisk_root_intercept_in_top_interval hp hx hy hproper hover hs hsN
    m hm δ hδ hnear w hw
  have hd := closedDisk_root_intercept_in_top_interval hp hx hy hproper hover hs hsN
    m hm δ hδ hnear v hv
  rw [hew] at hc
  rw [hev] at hd
  exact ⟨hc.1,hd.2,(halfPlaneArcCircle_real_or_visible hcd hβ (hβα.trans hαπ)
    (hcircle (Ioo_subset_Icc_self ht))).2 him⟩

theorem visible_descendant_of_oriented_chord_cap {P : Set OMA.S_mo_510489.Plane}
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
        0 < orientedTopBarrier a b α (M (τ t)) := by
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
    obtain ⟨l,u,β,hlu,hβ,_,hβα,hc,hr'⟩ := upward_chord_cap_crossing_angle hr hδ hε hεα hαπ
      hε' (show γ = α-δ from rfl) hrad hA hB hC (hsphere t ht) hvis
    obtain ⟨hal,hub,hvisArc⟩ := visible_descendant_circle_in_top_interval hp hx hy hproper
      hs hsN hsafe hβ hβα hαπ m hm θ hθ hgap τ l u hlu hτ hball
      (hc.symm ▸ hr'.symm ▸ hsphere') t ht hvis
    obtain ⟨j,hj,he⟩ := hvisArc
    change halfPlaneBentArc l u β j = M (τ t) at he
    rw [← he]
    exact orientedTopBarrier_pos_of_smaller_arc hal hlu hub hβ hβα hαπ hj
  · obtain ⟨_,⟨j,hj,rfl⟩,he⟩ := hcap ht
    exfalso
    apply hvis.not_ge
    change c + exp ((φ:ℂ)*I)*conj (halfPlaneBentArc (-h) h γ j) = M (τ t) at he
    rw [← he]
    exact downward_chord_cap_below hh hcos hγ hγπ hA hB hj


/-- The real positive-depth child lies strictly below the top edge in its
parent's outgoing chart, whenever it enters the parent disk. The parent may
be the root: no active-stop hypothesis on the parent is used. -/
theorem RegularMedialStoppingTree.child_visible_below_top
    {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α)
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
        ∀ w ∈ cutInterior τ, 0 < (M w).im → 0 < orientedTopBarrier a b α (M w) := by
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
    have H := visible_descendant_of_oriented_chord_cap hp x.property y.property hproper hs
      (hQ.notMem_closed_nearArc hp x.property hproper y)
      (hQ.2 y (mem_connectedComponentIn y.property)) hε hεα hαπ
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
