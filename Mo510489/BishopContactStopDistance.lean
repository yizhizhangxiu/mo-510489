import Mo510489.BishopAngleGrowth
import Mo510489.MedialContactTransitions

/-! # Euclidean distance from a Bishop normalization root to an angle stop -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 (Plane)

noncomputable section

/-- Every point of a closed circular gap is at least half its endpoint chord away
from the antipode of its midpoint, including for gaps longer than a semicircle. -/
theorem half_chord_le_dist_rotation_pole (x m : ℂ) {δ t : ℝ}
    (hδ : δ ≤ Real.pi) (ht : t ∈ Icc (-δ) δ) :
    dist (supportCircleRotation x m (-δ)) (supportCircleRotation x m δ) / 2 ≤
      dist (supportCircleRotation x m t) (x - (m - x)) := by
  let f := supportCircleRotation x m
  let q := x - (m - x)
  have hd (s : ℝ) : dist (f s) q =
      ‖m - x‖ * ‖Complex.exp ((s : ℂ) * Complex.I) + 1‖ := by
    rw [dist_eq_norm, ← norm_mul]
    congr 1
    dsimp only [f,q]
    rw [supportCircleRotation_apply]
    ring
  have hs (s : ℝ) : ‖Complex.exp ((s : ℂ) * Complex.I) + 1‖ ^ 2 =
      2 + 2 * Real.cos s := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.norm_exp]
    simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    norm_num
  have hcomp (s : ℝ) (he : Real.cos s = Real.cos δ) : dist (f s) q ≤ dist (f t) q := by
    rw [hd, hd]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hs, hs, he]
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) hδ (abs_le.mpr ht)
    rw [Real.cos_abs] at h
    linarith
  have h := dist_triangle_right (f (-δ)) (f δ) q
  change dist (f (-δ)) (f δ) / 2 ≤ dist (f t) q
  linarith [hcomp (-δ) (Real.cos_neg _), hcomp δ rfl]

/-- Match each moving far-arc sample to a point of the closed initial near arc
by following the segment to the moving center until it hits the root circle. -/
theorem rootFarArc_exists_nearArc_sample {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y : ↥(medialAxis P \ {x})) (hclose : dist x y.val < clearance P x)
    {z : Plane} (hz : z ∈ rootMedialFarArc hp hx hproper y) :
    ∃ w ∈ closure (medialNearArc hp hx y.property hproper),
      w ∈ sphere x (clearance P x) ∧ dist z w ≤ 2 * dist x y.val := by
  let R := clearance P x
  let r := clearance P y.val
  have hpos := clearance_pos hp.1 hproper hx.1
  have hr := clearance_pos hp.1 hproper y.property.1.1
  have hzS : z ∈ sphere y.val r := hz.1
  have hout : R ≤ dist z x := by
    by_contra! h
    have hin : z ∈ ball x R := mem_ball.mpr h
    exact hz.2 (mem_medialNearArc_of_mem_closedBall hp y.property.1
      ⟨hx, fun he => y.property.2 he.symm⟩ hproper (ball_clearance_subset P x hin) hzS
      (ball_subset_closedBall hin))
  obtain ⟨w, hw, he⟩ := (convex_segment y.val z).isPreconnected.intermediate_value
    (left_mem_segment ℝ y.val z) (right_mem_segment ℝ y.val z)
    (f := fun v => dist v x) (continuous_id.dist continuous_const).continuousOn
    (show R ∈ Icc (dist y.val x) (dist z x) from
      ⟨by simpa only [dist_comm y.val x] using hclose.le, hout⟩)
  have hwS : w ∈ sphere x R := mem_sphere.mpr he
  have hsum := dist_add_dist_of_mem_segment hw
  rw [dist_comm y.val z, mem_sphere.mp hzS] at hsum
  have hdist := dist_triangle w y.val x
  change dist w x = R at he
  rw [he, dist_comm w y.val, dist_comm y.val x] at hdist
  obtain ⟨hrlt, hRlt⟩ := medialDisk_strict_radius_bounds hp.1 hproper hx y.property.1
    (fun he => y.property.2 he.symm)
  have hcap : sphere x R ∩ ball y.val r ⊆ medialNearArc hp hx y.property hproper := by
    intro u hu
    exact mem_medialNearArc_of_mem_closedBall hp hx y.property hproper
      (ball_clearance_subset P y.val hu.2) hu.1 (ball_subset_closedBall hu.2)
  have hcl := closure_mono hcap
  rw [closure_sphere_inter_ball hpos hr (fun he => y.property.2 he.symm)
    (by linarith) hRlt hrlt] at hcl
  refine ⟨w, hcl ⟨hwS, mem_closedBall.mpr ?_⟩, hwS, ?_⟩
  · rw [dist_comm]
    linarith [show 0 ≤ dist w z from dist_nonneg]
  · rw [dist_comm]
    change r < R + dist x y.val at hrlt
    linarith

/-- Convert the root-circle comparison into a bound in units of the endpoint chord. -/
private theorem short_angle_bound {x y q z w : ℂ} {R r d h : ℝ}
    (hq : q ≠ x) (hz : z ≠ q) (hR : 0 < R) (hr : 0 < r) (hd : 0 < d)
    (hh : 0 ≤ h) (hshort : 4*h < d) (hdR : d ≤ 2*R) (hRr : R ≤ r+h)
    (hrz : ‖z-y‖ = r) (hRw : ‖w-x‖ = R) (hRq : ‖q-x‖ = R)
    (hxy : ‖y-x‖ = h) (hzw : ‖z-w‖ ≤ 2*h) (hgap : d/2 ≤ ‖w-q‖) :
    bishopTangentSine x q z (Complex.I*(z-y)) ≤ 72*h/d := by
  have hp : 0 < ‖w-q‖ := by linarith
  have hwn : w ≠ q := sub_ne_zero.mp (norm_pos_iff.mp hp)
  have hzn : z ≠ y := sub_ne_zero.mp (norm_pos_iff.mp (hrz ▸ hr))
  have hcn : w ≠ x := sub_ne_zero.mp (norm_pos_iff.mp (hRw ▸ hR))
  have hbound := circularTangentSine_le_of_short_displacement hq hz hwn hzn hcn
    (hzw.trans (by linarith))
  have hzero : bishopTangentSine x q w (Complex.I*(w-x)) = 0 := by
    rw [bishopTangentSine_eq_radialProjection hq hwn (hRw.trans hRq.symm)]
    simp [Complex.mul_re, Complex.mul_im]
    ring_nf
    simp
  rw [hzero, sub_zero, abs_of_nonneg (bishopTangentSine_mem_Icc ..).1,
    hrz, hRw, hxy] at hbound
  have hratio : ‖z-w‖ / ‖w-q‖ ≤ (2*h)/(d/2) :=
    div_le_div₀ (by positivity) hzw (by positivity) hgap
  apply hbound.trans
  apply (div_le_iff₀ hr).mpr
  calc
    2 * ((‖z-w‖ + h) + 3 * (‖z-w‖ / ‖w-q‖) * R)
        ≤ 2 * ((2*h+h) + 3*((2*h)/(d/2))*R) := by gcongr
    _ ≤ (72*h/d)*r := by
      field_simp [hd.ne']
      have h₁ : h*d ≤ h*(2*R) := mul_le_mul_of_nonneg_left hdR hh
      have h₂ : h*R ≤ h*(2*r) := mul_le_mul_of_nonneg_left (by linarith) hh
      nlinarith only [h₁,h₂]

/-- One scale controls the angle if it is at most a support diameter and its
half is a lower bound for the distance from the pole to the closed near arc. -/
private theorem rootFarArcSineMax_mul_scale_le {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y : ↥(medialAxis P \ {x})) {d : ℝ} (hd₀ : 0 ≤ d) (hdR : d ≤ 2*clearance P x) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∀ q ∈ sphere (e x) (clearance P x),
      (∀ w ∈ closure (medialNearArc hp hx y.property hproper), d/2 ≤ dist (e w) q) →
      rootFarArcSineMax hp hx hproper q y * d ≤ 72 * dist x y.val := by
  intro e q hqS hgap
  let h := dist x y.val
  let R := clearance P x
  let r := clearance P y.val
  have h₀ : 0 ≤ h := dist_nonneg
  have hsine := rootFarArcSineMax_mem_unit hp hx hproper q y
  by_cases hs : 4*h < d
  swap
  · exact (mul_le_mul_of_nonneg_right hsine.2 hd₀).trans (by change 1*d ≤ 72*h; linarith)
  have hd : 0 < d := by linarith
  have hr := clearance_pos hp.1 hproper y.property.1.1
  have hR := clearance_pos hp.1 hproper hx.1
  have hshort : h < R := by change d ≤ 2*R at hdR; linarith
  have hRq : ‖q-e x‖ = R := by rw [← dist_eq_norm]; exact mem_sphere.mp hqS
  have hq : q ≠ e x := sub_ne_zero.mp (norm_pos_iff.mp (hRq ▸ hR))
  have hRc : R ≤ r+h := by
    change clearance P x ≤ clearance P y.val + dist x y.val
    exact infDist_le_infDist_add_dist (s := Pᶜ) (x := x) (y := y.val)
  have hpoint (z : Plane) (hz : z ∈ rootMedialFarArc hp hx hproper y) :
      bishopTangentSine (e x) q (e z) (Complex.I*(e z-e y.val)) ≤ 72*h/d := by
    obtain ⟨w, hwN, hwS, hzw⟩ := rootFarArc_exists_nearArc_sample hp hx hproper y hshort hz
    have hg := hgap w hwN
    have hzq : e z ≠ q := by
      intro he
      have hv : dist (e w) q ≤ 2*h := by
        rw [← he, e.isometry.dist_eq, dist_comm]
        exact hzw
      linarith
    apply short_angle_bound hq hzq hR hr hd h₀ hs hdR hRc
    · rw [← dist_eq_norm, e.isometry.dist_eq]
      exact mem_sphere.mp hz.1
    · rw [← dist_eq_norm, e.isometry.dist_eq]
      exact mem_sphere.mp hwS
    · exact hRq
    · rw [← dist_eq_norm,e.isometry.dist_eq,dist_comm]
    · rw [← dist_eq_norm,e.isometry.dist_eq]
      exact hzw
    · rwa [← dist_eq_norm]
  change sSup (_ '' _) * d ≤ 72*h
  apply (le_div_iff₀ hd).mp
  apply csSup_le
  · exact (medialFarArc_compact_nonempty hp y.property.1
      ⟨hx, fun he => y.property.2 he.symm⟩ hproper).2.image _
  · rintro _ ⟨z,hz,rfl⟩
    exact hpoint z hz

private theorem rootFarArcSineMax_mul_shifted_scale_le {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (y : ↥(medialAxis P \ {x})) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∀ (m : ℂ) (δ : ℝ), m ∈ sphere (e x) (clearance P x) → δ ∈ Ioo 0 Real.pi →
      e '' medialNearArc hp hx y.property hproper =
        supportCircleRotation (e x) m '' Ioo (-δ) δ →
      let f := supportCircleRotation (e x) m
      let q₀ := e x - (m-e x)
      ∀ q ∈ sphere (e x) (clearance P x), ∀ d ≥ (0 : ℝ),
        d + 2 * dist q q₀ ≤ dist (f (-δ)) (f δ) →
        rootFarArcSineMax hp hx hproper q y * d ≤ 72 * dist x y.val := by
  intro e m δ hm hδ hN f q₀ q hq d hd hs
  let R := clearance P x
  have hnm : ‖m-e x‖ = R := by rw [← dist_eq_norm]; exact mem_sphere.mp hm
  have hRf (t : ℝ) : dist (f t) (e x) = R := by
    change dist (supportCircleRotation _ _ _) _ = _
    simp [dist_eq_norm, supportCircleRotation_apply, Complex.norm_exp, Complex.mul_re, hnm]
  have htri := dist_triangle_right (f (-δ)) (f δ) (e x)
  rw [hRf,hRf] at htri
  have hqn : 0 ≤ dist q q₀ := dist_nonneg
  apply rootFarArcSineMax_mul_scale_le hp hx hproper y hd (by change d ≤ 2*R; linarith) q hq
  have hfc : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hlim : e '' closure (medialNearArc hp hx y.property hproper) ⊆ f '' Icc (-δ) δ := by
    apply (image_closure_subset_closure_image e.continuous).trans
    rw [hN]
    exact closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image hfc).isClosed
  intro w hw
  obtain ⟨t,ht,het⟩ := hlim (mem_image_of_mem e hw)
  have hg := half_chord_le_dist_rotation_pole (e x) m hδ.2.le ht
  change dist (f (-δ)) (f δ) / 2 ≤ dist (f t) q₀ at hg
  rw [het] at hg
  linarith [dist_triangle (e w) q q₀]

/-- For the actual antipodal normalization at a root of a polygonal medial
branch, the moving-angle sine times the root contact chord is bounded by
72 times the Euclidean displacement between the centers. -/
theorem rootFarArcSineMax_mul_contact_chord_le {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y : ↥(medialAxis P \ {x})) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∀ (m : ℂ) (δ : ℝ), m ∈ sphere (e x) (clearance P x) → δ ∈ Ioo 0 Real.pi →
      e '' medialNearArc hp hx y.property hproper =
        supportCircleRotation (e x) m '' Ioo (-δ) δ →
      let f := supportCircleRotation (e x) m
      let q := e x - (m-e x)
      rootFarArcSineMax hp hx hproper q y * dist (f (-δ)) (f δ) ≤
        72 * dist x y.val := by
  intro e m δ hm hδ hN f q
  apply rootFarArcSineMax_mul_shifted_scale_le hp hx hproper y m δ hm hδ hN q
    (antipodal_mem_supportCircle hm) _ dist_nonneg
  change dist (f (-δ)) (f δ) + 2 * dist q q ≤ dist (f (-δ)) (f δ)
  simp

/-- Moving the normalization pole by at most one eighth of the root contact
chord preserves a uniform angle-displacement estimate with constant 96. -/
theorem rootFarArcSineMax_mul_contact_chord_le_perturbed {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y : ↥(medialAxis P \ {x})) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∀ (m : ℂ) (δ : ℝ), m ∈ sphere (e x) (clearance P x) → δ ∈ Ioo 0 Real.pi →
      e '' medialNearArc hp hx y.property hproper =
        supportCircleRotation (e x) m '' Ioo (-δ) δ →
      let f := supportCircleRotation (e x) m
      let q₀ := e x - (m-e x)
      ∀ q ∈ sphere (e x) (clearance P x), dist q q₀ ≤ dist (f (-δ)) (f δ)/8 →
        rootFarArcSineMax hp hx hproper q y * dist (f (-δ)) (f δ) ≤
          96 * dist x y.val := by
  intro e m δ hm hδ hN f q₀ q hq hclose
  let d := dist (f (-δ)) (f δ)
  have hd : 0 ≤ d := dist_nonneg
  have hbound := rootFarArcSineMax_mul_shifted_scale_le hp hx hproper y m δ hm hδ hN q hq
    (3*d/4) (by positivity) (by change 3*d/4 + 2*dist q q₀ ≤ d; linarith)
  change rootFarArcSineMax hp hx hproper q y * d ≤ 96 * dist x y.val
  linarith

/-- Choose one interior pole for an entire outgoing component. It straightens
the initial near arc into a bounded interval, avoids every descendant closed
disk, and gives the same contact-chord bound for every descendant. -/
theorem JordanPolygon.exists_branch_pole_with_contact_chord_bound {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y : ↥(medialAxis P \ {x})) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let N := medialNearArc hp hx y.property hproper
    ∃ m ∈ sphere (e x) (clearance P x), ∃ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let d := dist (f (-δ)) (f δ)
      e '' N = f '' Ioo (-δ) δ ∧ f (-δ) ∈ e '' medialContacts P x ∧
      f δ ∈ e '' medialContacts P x ∧ f (-δ) ≠ f δ ∧
      ∃ q ∈ sphere x (clearance P x) ∩ P,
        dist (e q) (e x - (m-e x)) < d/8 ∧ q ∉ closure N ∧
        (∃ l u : ℝ, l < u ∧ bishopMobius (e x) (e q) '' (e '' N) = Complex.ofReal '' Ioo l u) ∧
        ∀ z : ↥(medialAxis P \ {x}), z.val ∈ connectedComponentIn (medialAxis P \ {x}) y.val →
          q ∉ closedBall z.val (clearance P z.val) ∧
          rootFarArcSineMax hp hx hproper (e q) z * d ≤ 96 * dist x z.val := by
  intro e N
  obtain ⟨m,hm,δ,hδ,hN,hl,hu,hne,hanti⟩ := exists_medialNearArc_rotation hp hx y.property hproper
  let f := supportCircleRotation (e x) m
  let d := dist (f (-δ)) (f δ)
  let q₀ := e x - (m-e x)
  have hq₀S : e.symm q₀ ∈ sphere x (clearance P x) := by
    rw [mem_sphere, ← e.isometry.dist_eq, e.apply_symm_apply]
    exact mem_sphere.mp (antipodal_mem_supportCircle hm)
  have hc : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hcl : closure (e '' N) ⊆ f '' Icc (-δ) δ := by
    change closure (e '' medialNearArc hp hx y.property hproper) ⊆ _
    rw [hN]
    exact closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image hc).isClosed
  have hout : e.symm q₀ ∉ closure N := by
    intro h
    exact hanti (hcl (image_closure_subset_closure_image e.continuous
      ⟨e.symm q₀,h,e.apply_symm_apply q₀⟩))
  have hd : 0 < d := dist_pos.mpr hne
  obtain ⟨q,hq,hclose,hNq,hdis⟩ := hp.exists_nearby_pole_avoiding_medialComponent
    hx y.property hproper hq₀S hout (show 0 < d/8 by positivity)
  have hqS : e q ∈ sphere (e x) (clearance P x) := by
    rw [mem_sphere, e.isometry.dist_eq]
    exact mem_sphere.mp hq.1
  have hdist : dist (e q) q₀ < d/8 := by
    rw [← e.apply_symm_apply q₀, e.isometry.dist_eq]
    exact hclose
  have hav : e q ∉ closure (e '' N) := by
    intro h
    have hq' := image_closure_subset_closure_image e.symm.continuous (mem_image_of_mem e.symm h)
    rw [e.symm_apply_apply, ← image_comp, e.symm_comp_self, image_id] at hq'
    exact hNq hq'
  refine ⟨m,hm,δ,hδ,hN,hl,hu,hne,q,hq,hdist,hNq,
    bishopMobius_image_medialNearArc_of_pole_off_closure hp hx y.property hproper (e q) hqS hav,?_⟩
  intro z hz
  have heq := (medialNearArc_eq_iff_puncturedMedialComponent hp hx y.property z.property
    hproper).mpr hz
  exact ⟨hdis z.val hz,rootFarArcSineMax_mul_contact_chord_le_perturbed hp hx hproper z
    m δ hm hδ (heq ▸ hN) (e q) hqS hdist.le⟩

/-- Around every interior point of one polygon there is a common positive
Euclidean lower bound for a threshold hit from any nearby medial root.
A single antipodal pole is chosen for each entire outgoing component. -/
theorem JordanPolygon.exists_local_bishop_stop_distance {P : Set Plane}
    (hp : JordanPolygon P) {p : Plane} (hpP : p ∈ P) (hproper : P ≠ univ)
    {κ : ℝ} (hκ : 0 < κ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ ε > 0, ∀ᶠ x in nhds p, ∀ (hx : x ∈ medialAxis P)
      (y : ↥(medialAxis P \ {x})),
      ∃ m ∈ sphere (e x) (clearance P x), ∃ δ ∈ Ioo 0 Real.pi,
        e '' medialNearArc hp hx y.property hproper =
          supportCircleRotation (e x) m '' Ioo (-δ) δ ∧
        ∀ z : ↥(medialAxis P \ {x}), z.val ∈ connectedComponentIn (medialAxis P \ {x}) y.val →
          κ ≤ rootFarArcSineMax hp hx hproper (e x - (m-e x)) z → ε ≤ dist x z.val := by
  intro e
  obtain ⟨s,hs,hloc⟩ := hp.exists_local_medialContact_separation hpP
  refine ⟨κ*s/72, by positivity, ?_⟩
  filter_upwards [hloc] with x hsep
  intro hx y
  obtain ⟨m,hm,δ,hδ,hN,ha,hb,hab,_⟩ :=
    exists_medialNearArc_rotation hp hx y.property hproper
  refine ⟨m,hm,δ,hδ,hN,?_⟩
  obtain ⟨a,ha,hea⟩ := ha
  obtain ⟨b,hb,heb⟩ := hb
  have hne : a ≠ b := by
    intro he
    apply hab
    exact hea.symm.trans ((congrArg e he).trans heb)
  have hchord := hsep a ha b hb hne
  rw [← e.isometry.dist_eq a b, hea, heb] at hchord
  intro z hbranch hstop
  have heq := (medialNearArc_eq_iff_puncturedMedialComponent hp hx y.property z.property
    hproper).mpr hbranch
  have h := rootFarArcSineMax_mul_contact_chord_le hp hx hproper z m δ hm hδ
    (heq ▸ hN)
  have hmul := mul_le_mul hstop hchord hs.le (rootFarArcSineMax_mem_unit hp hx hproper (e x - (m-e x)) z).1
  linarith

/-- A threshold hit with its specified normalization parameters. Both end
contacts and the angle are taken from this one parametrization. -/
def BishopStopAtParameters {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (y : ↥(medialAxis P \ {x}))
    (m : ℂ) (δ κ : ℝ) : Prop :=
  let e := Complex.orthonormalBasisOneI.repr.symm
  let f := supportCircleRotation (e x) m
  m ∈ sphere (e x) (clearance P x) ∧ δ ∈ Ioo 0 Real.pi ∧
    e '' medialNearArc hp hx y.property hproper = f '' Ioo (-δ) δ ∧
    f (-δ) ∈ e '' medialContacts P x ∧ f δ ∈ e '' medialContacts P x ∧
    f (-δ) ≠ f δ ∧ κ ≤ rootFarArcSineMax hp hx hproper (e x - (m-e x)) y

/-- A positive angle threshold produces a lower displacement bound in terms
of two distinct, actual contacts at the starting center. -/
def ContactChordStep (P : Set Plane) (κ C : ℝ) (x y : Plane) : Prop :=
  ∃ a ∈ medialContacts P x, ∃ b ∈ medialContacts P x,
    a ≠ b ∧ κ * dist a b ≤ C * dist x y

/-- Apply the bound with the very same pole at which the threshold is hit.
This works for both the antipode and a perturbed pole avoiding the branch. -/
theorem contactChordStep_of_farArcSine_hit {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (y : ↥(medialAxis P \ {x}))
    {q a b : ℂ} {κ C : ℝ} :
    let e := Complex.orthonormalBasisOneI.repr.symm
    a ∈ e '' medialContacts P x → b ∈ e '' medialContacts P x → a ≠ b →
    κ ≤ rootFarArcSineMax hp hx hproper q y →
    rootFarArcSineMax hp hx hproper q y * dist a b ≤ C * dist x y.val →
    ContactChordStep P κ C x y.val := by
  intro e ⟨a',ha,hea⟩ ⟨b',hb,heb⟩ hab hhit hbound
  refine ⟨a',ha,b',hb,fun he => hab (hea.symm.trans ((congrArg e he).trans heb)),?_⟩
  rw [← e.isometry.dist_eq a' b',hea,heb]
  exact (mul_le_mul_of_nonneg_right hhit dist_nonneg).trans hbound

/-- Contact-controlled successive displacements prevent an infinite sequence
from converging inside one polygon, regardless of how its poles were chosen. -/
theorem notMem_of_tendsto_contact_chord_steps {P : Set Plane} (hp : JordanPolygon P)
    {x : ℕ → Plane} {κ C : ℝ} (hκ : 0 < κ)
    (hstep : ∀ n, ContactChordStep P κ C (x n) (x (n+1)))
    {p : Plane} (hlim : Filter.Tendsto x Filter.atTop (nhds p)) : p ∉ P := by
  intro hpP
  obtain ⟨s,hs,hloc⟩ := hp.exists_local_medialContact_separation hpP
  have hgap : ∀ᶠ n in Filter.atTop, κ*s ≤ C*dist (x n) (x (n+1)) := by
    filter_upwards [hlim.eventually hloc] with n hsep
    obtain ⟨a,ha,b,hb,hab,h⟩ := hstep n
    exact (mul_le_mul_of_nonneg_left (hsep a ha b hb hab) hκ.le).trans h
  have hnext : Filter.Tendsto (fun n => x (n+1)) Filter.atTop (nhds p) :=
    hlim.comp (Filter.tendsto_add_atTop_nat 1)
  have hd : Filter.Tendsto (fun n => C * dist (x n) (x (n+1))) Filter.atTop (nhds 0) := by
    simpa only [dist_self,mul_zero] using (hlim.dist hnext).const_mul C
  exact (mul_pos hκ hs).not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hd hgap)

/-- An infinite sequence of centers with actual positive angle hits between
successive centers cannot converge inside the polygon. The supplied poles
may vary with the step. -/
theorem notMem_of_tendsto_bishop_stops {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {x : ℕ → Plane} (hx : ∀ n, x n ∈ medialAxis P)
    (hne : ∀ n, x (n+1) ≠ x n) {m : ℕ → ℂ} {δ : ℕ → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hstop : ∀ n, BishopStopAtParameters hp (hx n) hproper
      ⟨x (n+1),hx (n+1),hne n⟩ (m n) (δ n) κ)
    {p : Plane} (hlim : Filter.Tendsto x Filter.atTop (nhds p)) : p ∉ P := by
  apply notMem_of_tendsto_contact_chord_steps hp hκ (C := 72) _ hlim
  intro n
  obtain ⟨hm,hδ,hN,ha,hb,hab,hκn⟩ := hstop n
  let y : ↥(medialAxis P \ {x n}) := ⟨x (n+1),hx (n+1),hne n⟩
  have h := rootFarArcSineMax_mul_contact_chord_le hp (hx n) hproper y
    (m n) (δ n) hm hδ hN
  exact contactChordStep_of_farArcSine_hit hp (hx n) hproper y ha hb hab hκn h

/-- On a continuous medial traversal, an infinite nondecreasing
sequence of parameters with successive threshold hits can accumulate only
at a parameter mapping outside the polygon. Continuity at the parameter
limit within the traversal set suffices. -/
theorem parameter_limit_notMem_of_bishop_stops {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {f : ℝ → Plane} {T : Set ℝ} {t : ℕ → ℝ}
    (hmono : Monotone t) (hbdd : BddAbove (range t)) (ht : ∀ n, t n ∈ T)
    (hf : ContinuousWithinAt f T (⨆ n, t n))
    (hx : ∀ n, f (t n) ∈ medialAxis P) (hne : ∀ n, f (t (n+1)) ≠ f (t n))
    {m : ℕ → ℂ} {δ : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hstop : ∀ n, BishopStopAtParameters hp (hx n) hproper
      ⟨f (t (n+1)),hx (n+1),hne n⟩ (m n) (δ n) κ) : f (⨆ n, t n) ∉ P := by
  apply notMem_of_tendsto_bishop_stops hp hproper hx hne hκ hstop
  exact hf.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_atTop_ciSup hmono hbdd, Filter.Eventually.of_forall ht⟩)

end

end Mo510489
