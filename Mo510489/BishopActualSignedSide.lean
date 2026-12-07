import Mo510489.BishopSignedSideGlue

/-! # A one-sided component construction in a genuine support disk chart.
The interface requires exact free-arc and contact images, and the actual
cut-interior image. It does not require an assumed side certificate.
Uncompiled candidate proofs. -/
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 1500000

private noncomputable abbrev e₂ := Complex.orthonormalBasisOneI.repr

/-- Physical chart and its continuous polynomial on the actual plane. -/
def signedSupportChart (x s : Plane) (w : Plane) : ℂ :=
  bishopMobius (e₂.symm x) (e₂.symm s) (e₂.symm w)

def signedSupportPolynomial (x s : Plane) (a b α : ℝ) (w : Plane) : ℝ :=
  physicalTopBarrier (e₂.symm x) (e₂.symm s) a b α (e₂.symm w)

def actualSignedOutward (P : Set Plane) (x y s : Plane) (a b α : ℝ) : Set Plane :=
  signedOutwardGlue P (ball x (clearance P x))
    (connectedComponentIn (P \ medialSpokes P x) y) (signedSupportPolynomial x s a b α)

def actualSignedOther (P : Set Plane) (x y s : Plane) (a b α : ℝ) : Set Plane :=
  signedOtherGlue P (ball x (clearance P x)) (P \ medialSpokes P x)
    (connectedComponentIn (P \ medialSpokes P x) y) (signedSupportPolynomial x s a b α)

/-- Exact coordinate data for a two-contact outgoing gap. The pole is
inside the polygon, outside the closed near arc. `cut_eq` is an equality
of physical interiors and does not change the original parametrization. -/
structure SignedGapChart₂ {P : Set Plane} (hp : JordanPolygon P) (hproper : P ≠ univ)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (α : ℝ) (σ : Curve) where
  pole : Plane
  pole_mem : pole ∈ sphere x (clearance P x) ∩ P
  pole_off : pole ∉ medialNearArc hp hx hy hproper
  a : ℝ
  b : ℝ
  ab : a < b
  gap_image : signedSupportChart x pole '' medialNearArc hp hx hy hproper = Complex.ofReal '' Ioo a b
  contact_image : signedSupportChart x pole '' medialContacts P x = {(a:ℂ),(b:ℂ)}
  cut_eq : cutInterior σ = cutInterior (planeBentCrosscut (e₂.symm x) (e₂.symm pole) a b α)

theorem nearArc_component_data₂ {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) :
    let N := medialNearArc hp hx hy hproper
    N.Nonempty ∧ IsPreconnected N ∧ N ⊆ sphere x (clearance P x) \ medialContacts P x := by
  obtain ⟨z,_,he⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨v,hv,hN⟩,_⟩ := overlapNearArc_spec hp.1 hproper hx z
  dsimp only
  rw [← he,hN]
  exact ⟨⟨v,mem_connectedComponentIn hv⟩,isPreconnected_connectedComponentIn,connectedComponentIn_subset _ _⟩

theorem chart_norm_radius₂ {P : Set Plane} {x s : Plane} (hs : s ∈ sphere x (clearance P x)) :
    ‖e₂.symm s-e₂.symm x‖ = clearance P x := by
  rw [← dist_eq_norm,e₂.symm.isometry.dist_eq]
  exact mem_sphere.mp hs

theorem chart_pole_ne_center₂ {P : Set Plane} {x s : Plane}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x)) : e₂.symm s ≠ e₂.symm x := by
  exact sub_ne_zero.mp (norm_ne_zero_iff.mp ((chart_norm_radius₂ hs).trans_gt hr).ne')

theorem chart_ball_im₂ {P : Set Plane} {x s w : Plane} (hs : s ∈ sphere x (clearance P x))
    (hw : w ∈ ball x (clearance P x)) : 0 < (signedSupportChart x s w).im := by
  have hn : e₂.symm w ≠ e₂.symm s := fun he => (mem_ball.mp hw).ne
    ((e₂.symm.injective he).symm ▸ mem_sphere.mp hs)
  apply (bishopMobius_im_pos_iff hn).mpr
  rw [chart_norm_radius₂ hs,← dist_eq_norm,e₂.symm.isometry.dist_eq]
  exact mem_ball.mp hw

theorem chart_inverse₂ {P : Set Plane} {x s : Plane} (hr : 0 < clearance P x)
    (hs : s ∈ sphere x (clearance P x)) {w : Plane} (hw : w ≠ s) :
    e₂ (bishopMobiusInverse (e₂.symm x) (e₂.symm s) (signedSupportChart x s w)) = w := by
  rw [signedSupportChart,bishopMobiusInverse_bishopMobius (chart_pole_ne_center₂ hr hs)
    (fun h => hw (e₂.symm.injective h)),e₂.apply_symm_apply]

theorem chart_inj_off₂ {P : Set Plane} {x s u v : Plane} (hr : 0 < clearance P x)
    (hs : s ∈ sphere x (clearance P x)) (hu : u ≠ s) (hv : v ≠ s)
    (he : signedSupportChart x s u = signedSupportChart x s v) : u = v := by
  have h := congrArg (fun w => e₂ (bishopMobiusInverse (e₂.symm x) (e₂.symm s) w)) he
  rwa [chart_inverse₂ hr hs hu,chart_inverse₂ hr hs hv] at h

theorem chart_ball_polynomial₂ {P : Set Plane} {x s w : Plane} {a b α : ℝ}
    (hs : s ∈ sphere x (clearance P x)) (hw : w ∈ ball x (clearance P x)) :
    signedSupportPolynomial x s a b α w = normSq (e₂.symm w-e₂.symm s)*
      orientedTopBarrier a b α (signedSupportChart x s w) := by
  apply physicalTopBarrier_eq_mul
  intro he
  exact (mem_ball.mp hw).ne ((e₂.symm.injective he).symm ▸ mem_sphere.mp hs)

/-- The polynomial's sign on the support circle is precisely the spoke
component label. The two contacts are excluded by w∈P. -/
theorem SignedGapChart₂.seam {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ}
    {x y : Plane} {hx : x ∈ medialAxis P} {hy : y ∈ medialAxis P \ {x}}
    {α : ℝ} {σ : Curve} (L : SignedGapChart₂ hp hproper hx hy α σ)
    {w : Plane} (hw : w ∈ sphere x (clearance P x) ∩ P) :
    (w ∈ connectedComponentIn (P \ medialSpokes P x) y → 0 < signedSupportPolynomial x L.pole L.a L.b α w) ∧
    (w ∉ connectedComponentIn (P \ medialSpokes P x) y → signedSupportPolynomial x L.pole L.a L.b α w < 0) := by
  let s := L.pole
  let J := signedSupportChart x s
  let G := signedSupportPolynomial x s L.a L.b α
  let N := medialNearArc hp hx hy hproper
  have hr := clearance_pos hp.1 hproper hx.1
  have hwfree : w ∈ sphere x (clearance P x) \ medialContacts P x :=
    (sphere_inter_eq_sdiff_medialContacts hp.1 hr) ▸ hw
  have hN := hp.mem_medialNearArc_iff_spokeComponent hx hy hproper hwfree
  have hsfree : s ∉ medialContacts P x := fun h =>
    disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) h.1 L.pole_mem.2
  by_cases he : w = s
  · subst w
    have hneg := physicalTopBarrier_pole_neg (chart_pole_ne_center₂ hr L.pole_mem.1) L.a L.b α
    exact ⟨fun h => (L.pole_off (hN.mpr h)).elim,fun _ => hneg⟩
  have hJzero : (J w).im = 0 := by
    apply (bishopMobius_im_eq_zero_iff (fun h => he (e₂.symm.injective h))).mpr
    rw [chart_norm_radius₂ L.pole_mem.1,← dist_eq_norm,e₂.symm.isometry.dist_eq]
    exact mem_sphere.mp hw.1
  have hreal : J w = ((J w).re:ℂ) := Complex.ext rfl (by rw [hJzero,Complex.ofReal_im])
  have hNiff : w ∈ N ↔ (J w).re ∈ Ioo L.a L.b := by
    constructor
    · intro h
      have hm : J w ∈ Complex.ofReal '' Ioo L.a L.b := L.gap_image ▸ mem_image_of_mem J h
      obtain ⟨v,hv,hvw⟩ := hm
      have he : v = (J w).re := by simpa only [Complex.ofReal_re] using congrArg Complex.re hvw
      exact he ▸ hv
    · intro h
      have hm : J w ∈ J '' N := L.gap_image.symm ▸ ⟨(J w).re,h,hreal.symm⟩
      obtain ⟨v,hv,hvw⟩ := hm
      have hvne : v ≠ s := fun h => L.pole_off (by simpa only [h] using hv)
      have hvw' := chart_inj_off₂ hr L.pole_mem.1 hvne he hvw
      exact (show w ∈ N by simpa only [hvw'] using hv)
  have hneA : (J w).re ≠ L.a := by
    intro h
    have hm : J w ∈ J '' medialContacts P x := L.contact_image.symm ▸
      (show J w ∈ ({(L.a:ℂ),(L.b:ℂ)} : Set ℂ) from Or.inl (hreal.trans (congrArg Complex.ofReal h)))
    obtain ⟨v,hv,hvw⟩ := hm
    exact hwfree.2 ((chart_inj_off₂ hr L.pole_mem.1 (fun h => hsfree (by simpa only [h] using hv)) he hvw) ▸ hv)
  have hneB : (J w).re ≠ L.b := by
    intro h
    have hm : J w ∈ J '' medialContacts P x := L.contact_image.symm ▸
      (show J w ∈ ({(L.a:ℂ),(L.b:ℂ)} : Set ℂ) from Or.inr (hreal.trans (congrArg Complex.ofReal h)))
    obtain ⟨v,hv,hvw⟩ := hm
    exact hwfree.2 ((chart_inj_off₂ hr L.pole_mem.1 (fun h => hsfree (by simpa only [h] using hv)) he hvw) ▸ hv)
  have hden := Complex.normSq_pos.mpr (sub_ne_zero.mpr (fun h => he (e₂.symm.injective h)))
  have hG : G w = normSq (e₂.symm w-e₂.symm s)*(((J w).re-L.a)*(L.b-(J w).re)) := by
    have hmul : G w = normSq (e₂.symm w-e₂.symm s) * orientedTopBarrier L.a L.b α (J w) :=
      physicalTopBarrier_eq_mul L.a L.b α (fun h => he (e₂.symm.injective h))
    rw [hmul]
    simp [orientedTopBarrier, hJzero]
  constructor
  · intro h
    have hi := hNiff.mp (hN.mpr h)
    rw [show signedSupportPolynomial x L.pole L.a L.b α w = G w from rfl,hG]
    exact mul_pos hden (mul_pos (sub_pos.mpr hi.1) (sub_pos.mpr hi.2))
  · intro h
    have hnot : (J w).re ∉ Ioo L.a L.b := fun hi => h (hN.mp (hNiff.mpr hi))
    have hmul : ((J w).re-L.a)*(L.b-(J w).re) < 0 := by
      by_cases hl : (J w).re < L.a
      · exact mul_neg_of_neg_of_pos (sub_neg.mpr hl) (sub_pos.mpr (hl.trans L.ab))
      · have hr' : L.b < (J w).re := by
          by_contra! hu
          exact hnot ⟨lt_of_le_of_ne (le_of_not_gt hl) hneA.symm,lt_of_le_of_ne hu hneB⟩
        exact mul_neg_of_pos_of_neg (sub_pos.mpr (L.ab.trans hr')) (sub_neg.mpr hr')
    rw [show signedSupportPolynomial x L.pole L.a L.b α w = G w from rfl,hG]
    exact mul_neg_of_pos_of_neg hden hmul

/-- The true interior zero set and containment of the entire actual cut. -/
theorem SignedGapChart₂.cut_zero {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ}
    {x y : Plane} {hx : x ∈ medialAxis P} {hy : y ∈ medialAxis P \ {x}}
    {α : ℝ} {σ : Curve} (L : SignedGapChart₂ hp hproper hx hy α σ)
    (hα : 0 < α) (hαπ : α < Real.pi/2) :
    cutInterior σ ⊆ ball x (clearance P x) ∧
    ∀ w ∈ ball x (clearance P x), signedSupportPolynomial x L.pole L.a L.b α w = 0 ↔ w ∈ cutInterior σ := by
  let s := L.pole
  let J := signedSupportChart x s
  have hr := clearance_pos hp.1 hproper hx.1
  have hSX := chart_pole_ne_center₂ hr L.pole_mem.1
  have hnon {u : ℂ} (hu : 0 < u.im) : u ≠ -I := by
    intro h
    rw [h,Complex.neg_im,Complex.I_im] at hu
    linarith
  have hinv {u : ℂ} (hu : 0 < u.im) :
      e₂ (bishopMobiusInverse (e₂.symm x) (e₂.symm s) u) ∈ ball x (clearance P x) := by
    let z := bishopMobiusInverse (e₂.symm x) (e₂.symm s) u
    have hi : 0 < (bishopMobius (e₂.symm x) (e₂.symm s) z).im := by
      change 0 < (bishopMobius (e₂.symm x) (e₂.symm s)
        (bishopMobiusInverse (e₂.symm x) (e₂.symm s) u)).im
      rw [bishopMobius_bishopMobiusInverse hSX (hnon hu)]
      exact hu
    have hnorm := (bishopMobius_im_pos_iff (bishopMobiusInverse_ne_pole hSX (hnon hu))).mp hi
    rw [chart_norm_radius₂ L.pole_mem.1,← dist_eq_norm] at hnorm
    apply mem_ball.mpr
    change dist (e₂ z) x < clearance P x
    rw [← e₂.symm.isometry.dist_eq (e₂ z) x,e₂.symm_apply_apply]
    exact hnorm
  constructor
  · rw [L.cut_eq]
    rintro _ ⟨t,ht,rfl⟩
    exact hinv (halfPlaneBentArc_im_pos L.ab hα hαπ ht)
  · intro w hw
    have him := chart_ball_im₂ L.pole_mem.1 hw
    have hwne : w ≠ s := fun h => (mem_ball.mp hw).ne (h.symm ▸ mem_sphere.mp L.pole_mem.1)
    have hd := (Complex.normSq_pos.mpr (sub_ne_zero.mpr (fun h => hwne (e₂.symm.injective h)))).ne'
    rw [chart_ball_polynomial₂ L.pole_mem.1 hw]
    rw [mul_eq_zero, or_iff_right hd]
    rw [orientedTopBarrier_zero_iff_arc L.ab hα hαπ him,L.cut_eq]
    constructor
    · rintro ⟨t,ht,he⟩
      refine ⟨t,ht,?_⟩
      change e₂ (bishopMobiusInverse (e₂.symm x) (e₂.symm s) (halfPlaneBentArc L.a L.b α t)) = w
      rw [he]
      exact chart_inverse₂ hr L.pole_mem.1 hwne
    · rintro ⟨t,ht,he⟩
      refine ⟨t,ht,?_⟩
      rw [← he]
      change _ = bishopMobius (e₂.symm x) (e₂.symm s)
        (e₂.symm (e₂ (bishopMobiusInverse (e₂.symm x) (e₂.symm s) (halfPlaneBentArc L.a L.b α t))))
      rw [e₂.symm_apply_apply,bishopMobius_bishopMobiusInverse hSX (hnon (halfPlaneBentArc_im_pos L.ab hα hαπ ht))]

/-- Vertical movement toward the free interval strictly increases the
barrier (except when height is unchanged). This supplies both accessibility
and accumulation of the entire physical cut. -/
theorem vertical_barrier_decreases₂ {a b α : ℝ} (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {u v v' : ℝ} (hv' : 0 ≤ v') (hvv : v' < v) :
    orientedTopBarrier a b α ⟨u,v⟩ < orientedTopBarrier a b α ⟨u,v'⟩ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (show α ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],hαπ⟩)
  have hsq := (sq_lt_sq₀ hv' (hv'.trans hvv.le)).mpr hvv
  have hmul := mul_pos (mul_pos (sub_pos.mpr hab) (div_pos hc hs)) (sub_pos.mpr hvv)
  unfold orientedTopBarrier
  change (u-a)*(b-u)-v^2-(b-a)*(Real.cos α/Real.sin α)*v <
    (u-a)*(b-u)-v'^2-(b-a)*(Real.cos α/Real.sin α)*v'
  nlinarith only [hsq,hmul]

/-- Points below/on the top arc have their real coordinate strictly between
its endpoints, as long as their height is positive. -/
theorem cap_real_between₂ {a b α : ℝ} {w : ℂ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi/2) (hw : 0 < w.im) (h : 0 ≤ orientedTopBarrier a b α w) :
    w.re ∈ Ioo a b := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (show α ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],hαπ⟩)
  have hp := mul_pos (mul_pos (sub_pos.mpr hab) (div_pos hc hs)) hw
  unfold orientedTopBarrier at h
  have hprod : 0 < (w.re-a)*(b-w.re) := by nlinarith only [h,hp,sq_nonneg w.im]
  rcases mul_pos_iff.mp hprod with h|h
  · exact ⟨sub_pos.mp h.1,sub_pos.mp h.2⟩
  · linarith [h.1,h.2]

/-- The entire selected free arc is in the actual glued outward region. -/
theorem SignedGapChart₂.nearArc_subset_outward {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {α : ℝ} {σ : Curve}
    (L : SignedGapChart₂ hp hproper hx hy α σ) :
    medialNearArc hp hx hy hproper ⊆ actualSignedOutward P x y L.pole L.a L.b α := by
  intro w hw
  have hf := (nearArc_component_data₂ hp hx hy hproper).2.2 hw
  have hSP : w ∈ sphere x (clearance P x) ∩ P :=
    (sphere_inter_eq_sdiff_medialContacts hp.1 (clearance_pos hp.1 hproper hx.1)).symm ▸ hf
  exact Or.inr ⟨⟨hSP.2,fun hb => (mem_ball.mp hb).ne (mem_sphere.mp hSP.1)⟩,
    (hp.mem_medialNearArc_iff_spokeComponent hx hy hproper hf).mp hw⟩

/-- A vertical segment in chart coordinates joins any point of the closed
positive cap (at positive height) to the free arc. The final point may
be on the cut; all earlier points are strictly outward. -/
theorem SignedGapChart₂.vertical_access {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {α : ℝ} {σ : Curve}
    (L : SignedGapChart₂ hp hproper hx hy α σ) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {w : Plane} (hw : w ∈ ball x (clearance P x))
    (hF : 0 ≤ orientedTopBarrier L.a L.b α (signedSupportChart x L.pole w)) :
    ∃ f : ℝ → Plane, ContinuousOn f (Icc 0 1) ∧ f 1 = w ∧
      f 0 ∈ medialNearArc hp hx hy hproper ∧
      MapsTo f (Ico 0 1) (actualSignedOutward P x y L.pole L.a L.b α) := by
  let s := L.pole
  let u := signedSupportChart x s w
  let q (t : ℝ) : ℂ := (u.re:ℂ) + ((t*u.im:ℝ):ℂ)*I
  let f (t : ℝ) := e₂ (bishopMobiusInverse (e₂.symm x) (e₂.symm s) (q t))
  have hr := clearance_pos hp.1 hproper hx.1
  have hsx := chart_pole_ne_center₂ hr L.pole_mem.1
  have hui : 0 < u.im := chart_ball_im₂ L.pole_mem.1 hw
  have huab := cap_real_between₂ L.ab hα hαπ hui hF
  have hqr (t : ℝ) : (q t).re = u.re := by
    simp only [q,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] <;> ring
  have hqi (t : ℝ) : (q t).im = t*u.im := by
    simp only [q,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] <;> ring
  have hq1 : q 1 = u := Complex.ext (hqr 1) (by rw [hqi,one_mul])
  have hq0 : q 0 = (u.re:ℂ) := Complex.ext (by rw [hqr,Complex.ofReal_re]) (by rw [hqi,zero_mul,Complex.ofReal_im])
  have hqn {t : ℝ} (ht : 0 ≤ t) : q t ≠ -I := by
    intro he
    have h := mul_nonneg ht hui.le
    rw [← hqi,he,Complex.neg_im,Complex.I_im] at h
    norm_num at h
  have hqc : Continuous q := by dsimp only [q]; fun_prop
  have hfc : ContinuousOn f (Icc 0 1) := by
    apply e₂.continuous.comp_continuousOn
    unfold bishopMobiusInverse
    apply continuousOn_const.sub
    apply continuousOn_const.div ((hqc.add continuous_const).continuousOn)
    intro t ht he
    exact hqn ht.1 (eq_neg_of_add_eq_zero_left he)
  have hJ {t : ℝ} (ht : 0 ≤ t) : signedSupportChart x s (f t) = q t := by
    unfold signedSupportChart f
    rw [e₂.symm_apply_apply,bishopMobius_bishopMobiusInverse hsx (hqn ht)]
  have hfs {t : ℝ} (ht : 0 ≤ t) : f t ≠ s := by
    intro he
    apply bishopMobiusInverse_ne_pole hsx (hqn ht)
    exact e₂.injective (he.trans (e₂.apply_symm_apply s).symm)
  have hfw : f 1 = w := by
    have hws : w ≠ s := by
      intro he
      exact (mem_ball.mp hw).ne (by rw [he]; exact mem_sphere.mp L.pole_mem.1)
    dsimp only [f]
    rw [hq1]
    exact chart_inverse₂ hr L.pole_mem.1 hws
  have h0N : f 0 ∈ medialNearArc hp hx hy hproper := by
    have hmem : q 0 ∈ signedSupportChart x s '' medialNearArc hp hx hy hproper := by
      rw [L.gap_image,hq0]
      exact ⟨u.re,huab,rfl⟩
    obtain ⟨v,hv,he⟩ := hmem
    have hvs : v ≠ s := fun he' => L.pole_off (by simpa only [he'] using hv)
    have hEq := chart_inj_off₂ hr L.pole_mem.1 hvs (hfs (le_refl 0)) (he.trans (hJ (le_refl 0)).symm)
    simpa only [hEq] using hv
  refine ⟨f,hfc,hfw,h0N,?_⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with he|htp
  · rw [← he]
    exact L.nearArc_subset_outward h0N
  have hti : 0 < (q t).im := by rw [hqi]; exact mul_pos htp hui
  have hb : f t ∈ ball x (clearance P x) := by
    have him : 0 < (signedSupportChart x s (f t)).im := by rw [hJ ht.1]; exact hti
    have h := (bishopMobius_im_pos_iff (fun he => hfs ht.1 (e₂.symm.injective he))).mp him
    rw [chart_norm_radius₂ L.pole_mem.1,← dist_eq_norm,e₂.symm.isometry.dist_eq] at h
    exact mem_ball.mpr h
  have hlt : t*u.im < u.im := by nlinarith only [mul_pos (sub_pos.mpr ht.2) hui]
  have hbar := vertical_barrier_decreases₂ (u := u.re) L.ab hα hαπ (mul_nonneg ht.1 hui.le) hlt
  have heU : (⟨u.re,u.im⟩ : ℂ) = u := Complex.ext rfl rfl
  have heQ : (⟨u.re,t*u.im⟩ : ℂ) = q t := Complex.ext (hqr t).symm (hqi t).symm
  rw [heU,heQ] at hbar
  exact Or.inl ⟨⟨ball_clearance_subset P x hb,hb⟩,by
    change 0 < signedSupportPolynomial x L.pole L.a L.b α (f t)
    rw [chart_ball_polynomial₂ L.pole_mem.1 hb,hJ ht.1]
    exact mul_pos (Complex.normSq_pos.mpr (sub_ne_zero.mpr (fun he => hfs ht.1 (e₂.symm.injective he)))) (hF.trans_lt hbar)⟩

/-- A chart with exact gap/contact/cut data supplies the complete outward
component; no extra connectedness or side-selection assumption remains. -/
noncomputable def SignedGapChart₂.toOpenCutSide {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {α : ℝ} {σ : Curve}
    (L : SignedGapChart₂ hp hproper hx hy α σ) (hα : 0 < α) (hαπ : α < Real.pi/2) :
    OpenCutSide₂ P σ := by
  let D := ball x (clearance P x)
  let W := actualSignedOutward P x y L.pole L.a L.b α
  let V := actualSignedOther P x y L.pole L.a L.b α
  let G := signedSupportPolynomial x L.pole L.a L.b α
  let N := medialNearArc hp hx hy hproper
  have hr := clearance_pos hp.1 hproper hx.1
  have hG : Continuous G := (continuous_physicalTopBarrier _ _ _ _ _).comp e₂.symm.continuous
  have hz := L.cut_zero hα hαπ
  have hfront : frontier D = sphere x (clearance P x) := by
    change frontier (ball x (clearance P x)) = _
    rw [frontier,isOpen_ball.interior_eq,closure_ball _ hr.ne']
    ext v
    simp only [mem_sdiff,mem_closedBall,mem_ball,mem_sphere]
    exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2),fun h => ⟨h.le,fun hl => hl.ne h⟩⟩
  have hpart : IsOpen W ∧ IsOpen V ∧ Disjoint W V ∧ W ∪ V = P \ cutInterior σ :=
    signedGlue_open_partition hp.1 isOpen_ball (slit_open₂ hp x)
      (fun _ h => outside_disk_mem_slit₂ hp hproper h) y hG
      (fun w hw => hz.2 w hw.2) hz.1
      (fun w hw => L.seam ⟨hfront ▸ hw.2,hw.1⟩)
  have hN := nearArc_component_data₂ hp hx hy hproper
  have hNW : N ⊆ W := L.nearArc_subset_outward
  have hconn : IsPreconnected W := by
    apply preconnected_of_accessible_anchor₂ hN.2.1 hN.1 hNW
    intro w hw
    rcases hw with hw'|hw'
    · have hF : 0 < orientedTopBarrier L.a L.b α (signedSupportChart x L.pole w) := by
        have h := hw'.2
        change 0 < G w at h
        rw [show G w = _ from chart_ball_polynomial₂ L.pole_mem.1 hw'.1.2] at h
        exact pos_of_mul_pos_right h (Complex.normSq_nonneg _)
      obtain ⟨f,hf,hf1,hf0,hmap⟩ := L.vertical_access hα hαπ hw'.1.2 hF.le
      refine ⟨f '' Icc 0 1,isPreconnected_Icc.image _ hf,?_,⟨1,by norm_num,hf1⟩,
        ⟨f 0,mem_image_of_mem _ (by norm_num),hf0⟩⟩
      rintro _ ⟨t,ht,rfl⟩
      rcases lt_or_eq_of_le ht.2 with ht'|rfl
      · exact hmap ⟨ht.1,ht'⟩
      · rw [hf1]; exact Or.inl hw'
    · obtain ⟨C,hC,hsub,hwC,hCN⟩ := hp.exterior_spoke_access₂ hx hy hproper hw'.1 hw'.2
      exact ⟨C,hC,fun _ h => Or.inr (hsub h),hwC,hCN⟩
  refine ⟨W,V,hpart.1,hpart.2.1,hpart.2.2.1,hpart.2.2.2,hconn,?_⟩
  intro w hw
  have hb := hz.1 hw
  have hF : orientedTopBarrier L.a L.b α (signedSupportChart x L.pole w) = 0 := by
    have h := (hz.2 w hb).mpr hw
    rw [chart_ball_polynomial₂ L.pole_mem.1 hb,mul_eq_zero] at h
    rcases h with h|h
    · have hs : w ≠ L.pole := by
        intro he
        exact (mem_ball.mp hb).ne (by rw [he]; exact mem_sphere.mp L.pole_mem.1)
      exact ((Complex.normSq_pos.mpr (sub_ne_zero.mpr (fun he => hs (e₂.symm.injective he)))).ne' h).elim
    · exact h
  obtain ⟨f,hf,hf1,_,hmap⟩ := L.vertical_access hα hαπ hb hF.ge
  have hfcl : ContinuousOn f (closure (Ioo (0:ℝ) 1)) := by rw [closure_Ioo zero_ne_one]; exact hf
  have hmem : w ∈ f '' closure (Ioo (0:ℝ) 1) := ⟨1,by rw [closure_Ioo zero_ne_one]; norm_num,hf1⟩
  have himg : f '' Ioo (0:ℝ) 1 ⊆ W := by
    rintro _ ⟨t,ht,rfl⟩
    exact hmap ⟨ht.1.le,ht.2⟩
  exact closure_mono himg (hfcl.image_closure hmem)

end
end Mo510489
