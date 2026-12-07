import Mo510489.BishopArcPole

/-! # Pole avoidance along a medial branch -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 (Plane)

noncomputable section

/-- On the support circle, points of the domain are dense. Thus a pole
at a contact can be approximated by poles inside the polygon. -/
theorem JordanPolygon.supportCircle_subset_closure_inter {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) :
    sphere x (clearance P x) ⊆ closure (sphere x (clearance P x) ∩ P) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let C := medialContacts P x
  let r := clearance P x
  obtain ⟨k, v, _, _, hF, _, _⟩ := hp.exists_indexed_frontier
  have hfin := (medialContacts_finite_of_indexed_frontier hp.1 hF x).1.image e
  have hr := clearance_pos hp.1 hproper hx.1
  intro q hq
  have hEq : e q ∈ sphere (e x) r := by
    rw [mem_sphere, e.isometry.dist_eq]
    exact mem_sphere.mp hq
  have hc := sphere_subset_closure_sdiff_finite hr hfin hEq
  have hT : sphere (e x) r \ e '' C = e '' (sphere x r \ C) := by
    rw [image_sdiff e.injective, e.image_sphere]
  have hInv : e.symm '' (sphere (e x) r \ e '' C) = sphere x r ∩ P := by
    rw [hT, ← image_comp]
    simpa only [LinearIsometryEquiv.symm_comp_self, image_id] using
      (sphere_inter_eq_sdiff_medialContacts hp.1 hr).symm
  rw [← hInv]
  exact image_closure_subset_closure_image e.symm.continuous
    ⟨e q, hc, e.symm_apply_apply q⟩

/-- A pole in the polygon outside the near arc misses the closed disk
of every center in the selected punctured medial component. -/
theorem JordanPolygon.pole_avoids_closedDisks_in_medialComponent {P : Set Plane}
    (hp : JordanPolygon P) {x y q : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hqS : q ∈ sphere x (clearance P x)) (hqP : q ∈ P)
    (hqN : q ∉ medialNearArc hp hx hy hproper)
    {z : Plane} (hz : z ∈ connectedComponentIn (medialAxis P \ {x}) y) :
    q ∉ closedBall z (clearance P z) := by
  let hzM := connectedComponentIn_subset _ _ hz
  have he := (medialNearArc_eq_iff_puncturedMedialComponent hp hx hy hzM hproper).mpr hz
  exact fun h => hqN (he.symm ▸ mem_medialNearArc_of_mem_closedBall hp hx hzM hproper hqP hqS h)

/-- Any pole outside the closed near arc can be approximated on the same
support circle by poles that avoid every disk in the selected branch. -/
theorem JordanPolygon.exists_nearby_pole_avoiding_medialComponent {P : Set Plane}
    (hp : JordanPolygon P) {x y q₀ : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hq₀ : q₀ ∈ sphere x (clearance P x))
    (havoid : q₀ ∉ closure (medialNearArc hp hx hy hproper)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ sphere x (clearance P x) ∩ P, dist q q₀ < ε ∧
      q ∉ closure (medialNearArc hp hx hy hproper) ∧
      ∀ z ∈ connectedComponentIn (medialAxis P \ {x}) y,
        q ∉ closedBall z (clearance P z) := by
  let V := (closure (medialNearArc hp hx hy hproper))ᶜ ∩ ball q₀ ε
  have hV : IsOpen V := isClosed_closure.isOpen_compl.inter isOpen_ball
  have hqV : q₀ ∈ V := ⟨havoid, mem_ball_self hε⟩
  have hcl := hp.supportCircle_subset_closure_inter hx hproper hq₀
  obtain ⟨q, hqV', hqS⟩ := mem_closure_iff.mp hcl V hV hqV
  exact ⟨q, hqS, mem_ball.mp hqV'.2, hqV'.1,
    fun z hz => hp.pole_avoids_closedDisks_in_medialComponent hx hy hproper
      hqS.1 hqS.2 (fun h => hqV'.1 (subset_closure h)) hz⟩

/-- Over a compact part of an active medial component the distance from
an interior pole to all closed disks is bounded below by a positive
constant. -/
theorem JordanPolygon.exists_uniform_pole_clearance_of_isCompact {P : Set Plane}
    (hp : JordanPolygon P) {x y q : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hqS : q ∈ sphere x (clearance P x)) (hqP : q ∈ P)
    (hqN : q ∉ medialNearArc hp hx hy hproper)
    {K : Set Plane} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKbranch : K ⊆ connectedComponentIn (medialAxis P \ {x}) y) :
    ∃ ε > 0, ∀ z ∈ K, ∀ w ∈ closedBall z (clearance P z), ε ≤ dist q w := by
  let g (z : Plane) := dist q z - clearance P z
  have hg : Continuous g := continuous_const.dist continuous_id |>.sub (continuous_infDist_pt _)
  obtain ⟨z₀, hz₀, hzmin⟩ := hK.exists_isMinOn hKne hg.continuousOn
  have hpos : 0 < g z₀ := by
    apply sub_pos.mpr
    exact lt_of_not_ge (fun h => hp.pole_avoids_closedDisks_in_medialComponent hx hy
      hproper hqS hqP hqN (hKbranch hz₀) (mem_closedBall.mpr h))
  refine ⟨g z₀, hpos, fun z hz w hw => (hzmin hz).trans ?_⟩
  have hd := dist_triangle q w z
  have hwr := mem_closedBall.mp hw
  change dist q z - clearance P z ≤ dist q w
  linarith


/-- If the moving far arcs admit jointly continuous point and tangent
parameters on a fixed compact parameter set, and the points avoid the
pole, their maximum angle sine varies continuously. -/
theorem continuousOn_bishopFarArcSine_sSup {x q : ℂ} (hq : q ≠ x)
    {I K : Set ℝ} (hK : IsCompact K) {z v : ℝ × ℝ → ℂ}
    (hz : ContinuousOn z (I ×ˢ K)) (hv : ContinuousOn v (I ×ˢ K))
    (hne : ∀ w ∈ I ×ˢ K, z w ≠ q ∧ v w ≠ 0) :
    ContinuousOn (fun t => sSup ((fun s => bishopTangentSine x q (z (t, s)) (v (t, s))) '' K)) I := by
  let f (t : I) (s : K) := bishopTangentSine x q (z (t.val, s.val)) (v (t.val, s.val))
  have hdata : ContinuousOn (fun w => (x, q, z w, v w)) (I ×ˢ K) :=
    continuousOn_const.prodMk (continuousOn_const.prodMk (hz.prodMk hv))
  have hraw := continuousOn_bishopTangentSine.comp hdata (fun w hw => ⟨hq, hne w hw⟩)
  have hf : Continuous (Function.uncurry f) := by
    apply continuousOn_univ.mp
    exact hraw.comp (continuous_subtype_val.prodMap continuous_subtype_val).continuousOn
      (fun w _ => ⟨w.1.property, w.2.property⟩)
  let := isCompact_iff_compactSpace.mp hK
  have hc := (isCompact_univ : IsCompact (univ : Set K)).continuous_sSup (f := f) hf
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert hc using 1
  funext t
  have he : (fun s => bishopTangentSine x q (z (t.val, s)) (v (t.val, s))) '' K =
      f t '' univ := by
    ext w
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, trivial, rfl⟩
    · rintro ⟨s, _, rfl⟩
      exact ⟨s.val, s.property, rfl⟩
  exact congrArg sSup he


private theorem bishopMobius_image_rotated_arc_of_pole_off_closed_arc {x m q : ℂ}
    {r δ : ℝ} (hr : 0 < r) (hm : m ∈ sphere x r) (hq : q ∈ sphere x r)
    (hδ : δ ∈ Ioo 0 Real.pi)
    (havoid : q ∉ supportCircleRotation x m '' Icc (-δ) δ) :
    ∃ l u : ℝ, l < u ∧ bishopMobius x q '' (supportCircleRotation x m '' Ioo (-δ) δ) =
      Complex.ofReal '' Ioo l u := by
  let a := supportCircleRotation x m
  let g (t : ℝ) := (bishopMobius x q (a t)).re
  let J := Icc (-δ) δ
  have ha : Continuous a := by
    change Continuous (fun t => supportCircleRotation x m t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hqne : q ≠ x := by
    intro he
    have hd := mem_sphere.mp hq
    rw [he, dist_self] at hd
    exact hr.ne' hd.symm
  have hmne : m ≠ x := by
    intro he
    have hd := mem_sphere.mp hm
    rw [he, dist_self] at hd
    exact hr.ne' hd.symm
  have hs (t : ℝ) : a t ∈ sphere x r := by
    change supportCircleRotation x m t ∈ sphere x r
    rw [mem_sphere, dist_eq_norm, supportCircleRotation_apply, add_sub_cancel_left,
      norm_mul, Complex.norm_exp, show (((t : ℂ) * Complex.I)).re = 0 by simp [Complex.mul_re],
      Real.exp_zero, mul_one, ← dist_eq_norm]
    exact mem_sphere.mp hm
  have hpole {t : ℝ} (ht : t ∈ J) : a t ≠ q := fun h => havoid ⟨t, ht, h⟩
  have hreal {t : ℝ} (ht : t ∈ J) : ((g t : ℝ) : ℂ) = bishopMobius x q (a t) := by
    have he : ‖a t - x‖ = ‖q - x‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, mem_sphere.mp (hs t), mem_sphere.mp hq]
    exact Complex.ext rfl ((bishopMobius_im_eq_zero_iff (hpole ht)).mpr he).symm
  have hg : ContinuousOn g J := by
    intro t ht
    exact (Complex.continuous_re.continuousAt.comp
      ((hasDerivAt_bishopMobius (hpole ht)).continuousAt.comp ha.continuousAt)).continuousWithinAt
  have hJπ : J ⊆ Ioo (-Real.pi) Real.pi :=
    fun _ ht => ⟨(neg_lt_neg hδ.2).trans_le ht.1, ht.2.trans_lt hδ.2⟩
  have hginj : InjOn g J := by
    intro t ht v hv he
    have heq := (hreal ht).symm.trans ((congrArg Complex.ofReal he).trans (hreal hv))
    have hav := congrArg (bishopMobiusInverse x q) heq
    rw [bishopMobiusInverse_bishopMobius hqne (hpole ht),
      bishopMobiusInverse_bishopMobius hqne (hpole hv)] at hav
    change supportCircleRotation x m t = supportCircleRotation x m v at hav
    have htan := congrArg (bishopMobius x (x - (m - x))) hav
    rw [bishopMobius_supportCircleRotation hmne (hJπ ht),
      bishopMobius_supportCircleRotation hmne (hJπ hv)] at htan
    have hhalf (s : ℝ) (hs : s ∈ J) : s / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [(hJπ hs).1], by linarith [(hJπ hs).2]⟩
    have h := Real.strictMonoOn_tan.injOn (hhalf t ht) (hhalf v hv) (Complex.ofReal_injective htan)
    linarith
  have hspan : -δ < δ := by linarith [hδ.1]
  have himg : bishopMobius x q '' (a '' Ioo (-δ) δ) = Complex.ofReal '' (g '' Ioo (-δ) δ) := by
    ext w
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨g t, mem_image_of_mem g ht, hreal (Ioo_subset_Icc_self ht)⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨a t, mem_image_of_mem a ht, (hreal (Ioo_subset_Icc_self ht)).symm⟩
  rw [himg]
  rcases hg.strictMonoOn_of_injOn_Icc' hspan.le hginj with hm' | ha'
  · exact ⟨g (-δ), g δ, hm' (left_mem_Icc.mpr hspan.le) (right_mem_Icc.mpr hspan.le) hspan,
      congrArg (fun S => Complex.ofReal '' S) (hg.image_Ioo_of_strictMonoOn hspan.le hm')⟩
  · exact ⟨g δ, g (-δ), ha' (left_mem_Icc.mpr hspan.le) (right_mem_Icc.mpr hspan.le) hspan,
      congrArg (fun S => Complex.ofReal '' S) (hg.image_Ioo_of_strictAntiOn hspan.le ha')⟩

/-- Moving the pole within the complement of the closed near arc keeps a
finite real interval as its image. The interval can be translated and
positively rescaled to (-1,1). -/
theorem bishopMobius_image_medialNearArc_of_pole_off_closure {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let N := e '' medialNearArc hp hx hy hproper
    ∀ q ∈ sphere (e x) (clearance P x), q ∉ closure N →
      ∃ l u : ℝ, l < u ∧ bishopMobius (e x) q '' N = Complex.ofReal '' Ioo l u := by
  dsimp only
  intro q hq havoid
  obtain ⟨m, hm, δ, hδ, hN, _, _, _, _⟩ := exists_medialNearArc_rotation hp hx hy hproper
  change _ at hN
  rw [hN] at havoid ⊢
  have hcont : Continuous (fun t : ℝ =>
      supportCircleRotation (Complex.orthonormalBasisOneI.repr.symm x) m t) := by
    simp only [supportCircleRotation_apply]
    fun_prop
  have hspan : -δ < δ := by linarith [hδ.1]
  apply bishopMobius_image_rotated_arc_of_pole_off_closed_arc
    (clearance_pos hp.1 hproper hx.1) hm hq hδ
  rw [← closure_Ioo hspan.ne]
  exact fun h => havoid (image_closure_subset_closure_image hcont h)


/-- Starting with the midpoint's antipodal pole, one can choose an
arbitrarily close interior pole whose map sends the near arc to a
bounded real interval and avoids all closed disks in the active branch. -/
theorem exists_perturbed_medialNearArc_pole {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let N := e '' medialNearArc hp hx hy hproper
    ∃ q₀ ∈ sphere (e x) (clearance P x), ∀ ε > 0,
      ∃ q ∈ sphere (e x) (clearance P x) ∩ e '' P, dist q q₀ < ε ∧
        (∀ z ∈ connectedComponentIn (medialAxis P \ {x}) y,
          q ∉ e '' closedBall z (clearance P z)) ∧
        ∃ l u : ℝ, l < u ∧ bishopMobius (e x) q '' N = Complex.ofReal '' Ioo l u := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let A := medialNearArc hp hx hy hproper
  let N := e '' A
  obtain ⟨q₀, hq₀, _, _, hq₀N, _⟩ := exists_medialNearArc_mobius_normalization hp hx hy hproper
  have hq₀S : e.symm q₀ ∈ sphere x (clearance P x) := by
    rw [mem_sphere, ← e.isometry.dist_eq, e.apply_symm_apply]
    exact mem_sphere.mp hq₀
  have hq₀A : e.symm q₀ ∉ closure A := by
    intro h
    exact hq₀N (image_closure_subset_closure_image e.continuous
      ⟨e.symm q₀, h, e.apply_symm_apply q₀⟩)
  refine ⟨q₀, hq₀, fun ε hε => ?_⟩
  obtain ⟨q, hqS, hqclose, hqA, hqDis⟩ := hp.exists_nearby_pole_avoiding_medialComponent
    hx hy hproper hq₀S hq₀A hε
  have hqS' : e q ∈ sphere (e x) (clearance P x) := by
    rw [mem_sphere, e.isometry.dist_eq]
    exact mem_sphere.mp hqS.1
  have hqN : e q ∉ closure N := by
    intro h
    have himg : e.symm '' N = A := by
      change e.symm '' (e '' A) = A
      rw [← image_comp, e.symm_comp_self, image_id]
    apply hqA
    change q ∈ closure A
    rw [← himg]
    exact image_closure_subset_closure_image e.symm.continuous ⟨e q, h, e.symm_apply_apply q⟩
  have hdist : dist (e q) q₀ < ε := by
    rw [← e.apply_symm_apply q₀, e.isometry.dist_eq]
    exact hqclose
  refine ⟨e q, ⟨hqS', mem_image_of_mem e hqS.2⟩, hdist, ?_,
    bishopMobius_image_medialNearArc_of_pole_off_closure hp hx hy hproper (e q) hqS' hqN⟩
  rintro z hz ⟨w, hw, he⟩
  exact hqDis z hz (e.injective he ▸ hw)

end

end Mo510489
