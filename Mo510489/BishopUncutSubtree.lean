import Mo510489.BishopPathChainFiniteness
import Mo510489.BishopNormalizedDisks

/-! # Angular control on the subtree before the next selected cut -/

namespace Mo510489

open Set Metric Filter Complex
open scoped Topology NNReal
open OMA.S_mo_510489 (Plane Curve)

noncomputable section

/-- A simple continuous medial path realizes the unique tree arc between its
endpoints. This also applies to paths produced before the tree was subdivided. -/
theorem JordanPolygon.medial_path_image_eq_walkImage {P : Set Plane} (hp : JordanPolygon P)
    {E : EmbeddedArcGraph (closure (medialAxis P))} (htree : E.graph.IsTree)
    {r z : E.Vertex} (hr : r.val ∈ medialAxis P) {p : E.graph.Walk r z} (hpw : p.IsPath)
    {a b : ℝ} (hab : a ≤ b) {g : Curve} (hc : ContinuousOn g (Icc a b)) (hi : InjOn g (Icc a b))
    (hM : MapsTo g (Icc a b) (medialAxis P)) (h₀ : g a = r.val) (h₁ : g b = z.val) :
    g '' Icc a b = E.walkImage p := by
  let T := E.walkImage p
  have hsub : T ⊆ g '' Icc a b := by
    intro w hw
    by_cases he : r.val = w
    · exact ⟨a,⟨le_rfl,hab⟩,h₀.trans he⟩
    by_contra hn
    have hs : g '' Icc a b ⊆ medialAxis P \ {w} := fun v hv =>
      ⟨hM.image_subset hv,fun (h : v = w) => hn (h ▸ hv)⟩
    apply E.walkImage_point_separates subset_closure htree
      (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) hr hpw hw he
    exact (isPreconnected_Icc.image g hc).subset_connectedComponentIn
      ⟨a,⟨le_rfl,hab⟩,h₀⟩ hs ⟨b,⟨hab,le_rfl⟩,h₁⟩
  refine subset_antisymm ?_ hsub
  rintro _ ⟨t,ht,rfl⟩
  let L := g '' Icc a t
  let R := g '' Icc t b
  have hl : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hu : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
  have hcL : IsClosed L := (isCompact_Icc.image_of_continuousOn (hc.mono hl)).isClosed
  have hcR : IsClosed R := (isCompact_Icc.image_of_continuousOn (hc.mono hu)).isClosed
  have hcov : T ⊆ L ∪ R := by
    intro w hw
    obtain ⟨u,hu',rfl⟩ := hsub hw
    rcases le_total u t with h | h
    · exact Or.inl ⟨u,⟨hu'.1,h⟩,rfl⟩
    · exact Or.inr ⟨u,⟨h,hu'.2⟩,rfl⟩
  have hconn := (E.isPathConnected_walkImage p).isConnected.isPreconnected
  obtain ⟨w,hw,⟨u,hu',he⟩,⟨v,hv',he'⟩⟩ := isPreconnected_closed_iff.mp hconn L R hcL hcR hcov
    ⟨r.val,E.vertex_mem_walkImage p.start_mem_support,a,⟨le_rfl,ht.1⟩,h₀⟩
    ⟨z.val,E.vertex_mem_walkImage p.end_mem_support,b,⟨ht.2,le_rfl⟩,h₁⟩
  have huv : u = v := hi (hl hu') (hu hv') (he.trans he'.symm)
  have hut : u = t := le_antisymm hu'.2 (huv ▸ hv'.1)
  exact hut ▸ he.symm ▸ hw

/-- An existential first-hit path in the recursion certifies that the selected
center is unavoidable on every connected medial route to that superlevel. -/
theorem MedialFirstHitPath.separates {P : Set Plane} {hp : JordanPolygon P}
    {x z c : Plane} {hx : x ∈ medialAxis P} {hproper : P ≠ univ} {q : ℂ} {κ : ℝ}
    (hh : MedialFirstHitPath hp hx hproper q κ z c) :
    z ∉ connectedComponentIn (medialAxis P \ {c}) x := by
  classical
  obtain ⟨n,g,t,hn,ht,h₀,h₁,hc,hcont,hm,hi,_⟩ := hh
  have hN : 0 ≤ (n:ℝ) := by positivity
  have hz : z ∈ medialAxis P := h₁ ▸ hm ⟨hN,le_rfl⟩
  obtain ⟨E,hE,_,hV,_⟩ := hp.exists_medialAxis_tree {x,z}
  let r : E.Vertex := ⟨x,hV _ (by simp) hx⟩
  let v : E.Vertex := ⟨z,hV _ (by simp) hz⟩
  obtain ⟨p,hp'⟩ := hE.connected.exists_isPath r v
  have himg := hp.medial_path_image_eq_walkImage hE (r := r) (z := v) hx hp' hN hcont hi hm h₀ h₁
  have hcW : c ∈ E.walkImage p := himg ▸ mem_image_of_mem g (mem_Icc_of_Ioc ht) |> fun h => hc ▸ h
  have hne : x ≠ c := fun he => ht.1.ne (hi ⟨le_rfl,hN⟩ (mem_Icc_of_Ioc ht) (h₀.trans (he.trans hc.symm)))
  exact E.walkImage_point_separates subset_closure hE
    (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) hx hp' hcW hne

/-- The rooted uncut subtree excludes the child centers themselves. -/
def uncutMedialSubtree (P : Set Plane) (x : Plane) (children : Set Plane) : Set Plane :=
  connectedComponentIn (medialAxis P \ children) x

/-- The whole outward part of the uncut subtree is below threshold. -/
theorem below_threshold_on_uncut_subtree {P : Set Plane} (hp : JordanPolygon P)
    {x r : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (Q : ↥(medialBranches P x) → Plane) (children : Set Plane) {κ : ℝ}
    (hhit : ∀ z : ↥(medialAxis P \ {x}), OutwardMedialStep P r x z.val →
      let q := Complex.orthonormalBasisOneI.repr.symm (Q (medialBranchOf z))
      κ ≤ rootFarArcSineMax hp hx hproper q z → ∃ c ∈ children, MedialFirstHitPath hp hx hproper q κ z.val c)
    {z : ↥(medialAxis P \ {x})} (hz : OutwardMedialStep P r x z.val)
    (huncut : z.val ∈ uncutMedialSubtree P x children) :
    rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm (Q (medialBranchOf z))) z < κ := by
  by_contra! h
  obtain ⟨c,hc,hpath⟩ := hhit z hz h
  exact hpath.separates (connectedComponentIn_mono x
    (sdiff_subset_sdiff_right (singleton_subset_iff.mpr hc)) huncut)

/-- The pointwise direction at every far-arc point is bounded by the same maximum. -/
theorem farArc_tangent_le_max {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ)
    (z : ↥(medialAxis P \ {x})) {w : Plane} (hw : w ∈ rootMedialFarArc hp hx hproper z) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    bishopTangentSine (e x) q (e w) (Complex.I * (e w - e z.val)) ≤ rootFarArcSineMax hp hx hproper q z := by
  intro e
  let f w := bishopTangentSine (e x) q (e w) (Complex.I * (e w - e z.val))
  exact le_csSup (show BddAbove (f '' rootMedialFarArc hp hx hproper z) from
    ⟨1,by rintro _ ⟨w,_,rfl⟩; exact (bishopTangentSine_mem_Icc ..).2⟩) (mem_image_of_mem f hw)

theorem contact_mem_rootMedialFarArc {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (z : ↥(medialAxis P \ {x}))
    {w : Plane} (hw : w ∈ medialContacts P z.val) : w ∈ rootMedialFarArc hp hx hproper z := by
  refine ⟨hw.2,?_⟩
  intro hn
  obtain ⟨v,_,hv⟩ := medialNearArc_spec hp z.property.1
    (show x ∈ medialAxis P \ {z.val} from ⟨hx,Ne.symm z.property.2⟩) hproper
  obtain ⟨⟨a,_,hN⟩,_⟩ := overlapNearArc_spec hp.1 hproper z.property.1 v
  rw [← hv,hN] at hn
  exact (connectedComponentIn_subset _ _ hn).2 hw

/-- With the same pole throughout a branch, every child-free medial disk becomes
an actual Euclidean disk and its far boundary stays in the central vertical strip.
All contacts belong to this far boundary. -/
theorem normalized_closed_disk_bound {P : Set Plane} (hp : JordanPolygon P) {x q : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hq : q ∈ sphere x (clearance P x))
    (z : ↥(medialAxis P \ {x})) (hsafe : q ∉ closedBall z.val (clearance P z.val))
    {κ : ℝ} (hbelow : rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z ≤ κ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F := bishopMobius (e x) (e q)
    let c := bishopDiskCenter (e x) (e q) (e z.val) (clearance P z.val)
    let R := bishopDiskRadius (e x) (e q) (e z.val) (clearance P z.val)
    0 < R ∧ F '' (e '' ball z.val (clearance P z.val)) = ball c R ∧
      ∀ w ∈ rootMedialFarArc hp hx hproper z, F (e w) ∈ sphere c R ∧ |(F (e w) - c).re| ≤ κ * R := by
  intro e F c R
  have hqx : e q ≠ e x := fun he => (clearance_pos hp.1 hproper hx.1).ne'
    ((mem_sphere.mp hq).symm.trans (dist_eq_zero.mpr (e.injective he)))
  have hr := clearance_pos hp.1 hproper z.property.1.1
  have hdist : clearance P z.val < ‖e z.val - e q‖ := by
    rw [← dist_eq_norm,e.isometry.dist_eq,dist_comm]
    exact lt_of_not_ge fun h => hsafe (mem_closedBall.mpr h)
  have hΔ : 0 < diskPolePower (e q) (e z.val) (clearance P z.val) :=
    sub_pos.mpr ((sq_lt_sq₀ hr.le (norm_nonneg _)).mpr hdist)
  have hR : 0 < R := div_pos (mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hqx))) hr) hΔ
  refine ⟨hR, ?_, ?_⟩
  · rw [e.image_ball]
    exact bishopMobius_image_disk hqx hr hΔ
  · intro w hw
    have hwS : e w ∈ sphere (e z.val) (clearance P z.val) := by
      rw [mem_sphere,e.isometry.dist_eq]
      exact mem_sphere.mp hw.1
    have h := (farArc_tangent_le_max hp hx hproper (e q) z hw).trans hbelow
    rw [bishopTangentSine_of_transformed_circle hr hΔ hwS] at h
    exact ⟨bishopMobius_mem_transformed_sphere hr.le hΔ hwS,(div_le_iff₀ hR).mp h⟩

theorem normalized_uncut_disk {P : Set Plane} (hp : JordanPolygon P) {x q : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hq : q ∈ sphere x (clearance P x))
    (z : ↥(medialAxis P \ {x})) (hsafe : q ∉ closedBall z.val (clearance P z.val))
    {κ : ℝ} (hbelow : rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z < κ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F := bishopMobius (e x) (e q)
    let c := bishopDiskCenter (e x) (e q) (e z.val) (clearance P z.val)
    let R := bishopDiskRadius (e x) (e q) (e z.val) (clearance P z.val)
    0 < R ∧ F '' (e '' ball z.val (clearance P z.val)) = ball c R ∧
      ∀ w ∈ rootMedialFarArc hp hx hproper z, F (e w) ∈ sphere c R ∧ |(F (e w) - c).re| < κ * R := by
  obtain ⟨hR,hD,hb⟩ := normalized_closed_disk_bound hp hx hproper hq z hsafe le_rfl
  exact ⟨hR,hD,fun w hw => ⟨(hb w hw).1,(hb w hw).2.trans_lt (mul_lt_mul_of_pos_right hbelow hR)⟩⟩

/-- The far arc, including both contact endpoints, is connected. Its two closed
angular halves meet at the point antipodal to the near-arc midpoint. -/
theorem isPreconnected_rootMedialFarArc {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (z : ↥(medialAxis P \ {x})) :
    IsPreconnected (rootMedialFarArc hp hx hproper z) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let y := e z.val
  let r := clearance P z.val
  have hr : 0 < r := clearance_pos hp.1 hproper z.property.1.1
  have hx' : x ∈ medialAxis P \ {z.val} := ⟨hx,Ne.symm z.property.2⟩
  obtain ⟨m,hm,δ,hδ,hnear,_,_,_,_⟩ := exists_medialNearArc_rotation hp z.property.1 hx' hproper
  let f := supportCircleRotation y m
  let A := Icc (-Real.pi) (-δ)
  let B := Icc δ Real.pi
  have hfc : Continuous f := by
    change Continuous (fun t : ℝ => supportCircleRotation y m t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hrad : ‖m - y‖ = r := (dist_eq_norm m y).symm.trans (mem_sphere.mp hm)
  have hne : m - y ≠ 0 := norm_ne_zero_iff.mp (hrad ▸ hr.ne')
  have hfs (t : ℝ) : f t ∈ sphere y r := by
    rw [mem_sphere,dist_eq_norm]
    change ‖supportCircleRotation y m t - y‖ = r
    simp [supportCircleRotation_apply,Complex.norm_exp,hrad]
  have hcos {s t : ℝ} (h : f s = f t) : Real.cos s = Real.cos t := by
    change supportCircleRotation y m s = supportCircleRotation y m t at h
    simp only [supportCircleRotation_apply,add_right_inj] at h
    have he := mul_left_cancel₀ hne h
    simpa using congrArg Complex.re he
  have hfar (t : ℝ) (ht : t ∈ A ∪ B) : f t ∉ f '' Ioo (-δ) δ := by
    rintro ⟨s,hs,he⟩
    have hs' : |s| < δ := abs_lt.mpr hs
    have ht' : δ ≤ |t| ∧ |t| ≤ Real.pi := by
      rcases ht with ht | ht
      · rw [abs_of_nonpos (ht.2.trans (neg_nonpos.mpr hδ.1.le))]
        exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
      · rw [abs_of_nonneg (hδ.1.le.trans ht.1)]
        exact ht
    have hlt := Real.strictAntiOn_cos
      ⟨abs_nonneg s,hs'.le.trans hδ.2.le⟩ ⟨abs_nonneg t,ht'.2⟩ (hs'.trans_le ht'.1)
    rw [Real.cos_abs,Real.cos_abs,hcos he] at hlt
    exact hlt.false
  have hF : e '' rootMedialFarArc hp hx hproper z = f '' A ∪ f '' B := by
    change e '' (sphere z.val r \ medialNearArc hp z.property.1 hx' hproper) = _
    rw [image_sdiff e.injective,e.image_sphere,hnear,← image_union]
    apply subset_antisymm
    · rintro w ⟨hw,hn⟩
      let a := y - (m-y)
      have ha : a ∈ sphere y r := antipodal_mem_supportCircle hm
      let t := contactAngle y a w
      have ht : t ∈ Icc (-Real.pi) Real.pi := ⟨(neg_pi_lt_arg _).le,arg_le_pi _⟩
      have he : f t = w := anglePoint_contactAngle hr ha hw
      by_cases htlo : t ≤ -δ
      · exact ⟨t,Or.inl ⟨ht.1,htlo⟩,he⟩
      by_cases hthi : δ ≤ t
      · exact ⟨t,Or.inr ⟨hthi,ht.2⟩,he⟩
      exact (hn ⟨t,⟨lt_of_not_ge htlo,lt_of_not_ge hthi⟩,he⟩).elim
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨hfs t,hfar t ht⟩
  have hend : f (-Real.pi) = f Real.pi := by
    simp [f,supportCircleRotation_apply,Complex.exp_neg,Complex.exp_pi_mul_I]
  have hpF : IsPreconnected (e '' rootMedialFarArc hp hx hproper z) := by
    rw [hF]
    exact (isPreconnected_Icc.image f hfc.continuousOn).union (f Real.pi)
      ⟨-Real.pi,⟨le_rfl,neg_le_neg hδ.2.le⟩,hend⟩ ⟨Real.pi,⟨hδ.2.le,le_rfl⟩,rfl⟩
      (isPreconnected_Icc.image f hfc.continuousOn)
  simpa only [← image_comp,e.symm_comp_self,image_id] using hpF.image e.symm e.symm.continuous.continuousOn

/-- A connected part of a circle confined to its central vertical strip is a
Lipschitz graph over the real coordinate. The estimate also controls chords
joining contacts at opposite ends of a single far arc. -/
theorem circle_strip_chord_slope {A : Set ℂ} {c : ℂ} {R κ : ℝ}
    (hR : 0 < R) (hκ : κ ≤ 1/2) (hA : IsPreconnected A)
    (hbound : ∀ w ∈ A, w ∈ sphere c R ∧ |(w-c).re| ≤ κ*R) :
    ∀ u ∈ A, ∀ v ∈ A, |(u-v).im| ≤ 2*κ*|(u-v).re| := by
  let X (w : ℂ) := (w-c).re
  let Y (w : ℂ) := (w-c).im
  have hcircle {w : ℂ} (hw : w ∈ A) : X w ^ 2 + Y w ^ 2 = R ^ 2 := by
    have hn := congrArg (fun s : ℝ => s ^ 2) (mem_sphere.mp (hbound w hw).1)
    rw [dist_eq_norm] at hn
    change ‖w-c‖ ^ 2 = R ^ 2 at hn
    rw [Complex.sq_norm,Complex.normSq_apply] at hn
    simpa only [pow_two,X,Y] using hn
  have hmag {w : ℂ} (hw : w ∈ A) : R / 2 ≤ |Y w| := by
    have hx : |X w| ≤ R/2 := ((hbound w hw).2).trans
      (by linarith only [mul_le_mul_of_nonneg_right hκ hR.le])
    by_contra! hy
    have Hx := (sq_le_sq₀ (abs_nonneg (X w)) (half_pos hR).le).mpr hx
    have Hy := (sq_lt_sq₀ (abs_nonneg (Y w)) (half_pos hR).le).mpr hy
    rw [sq_abs] at Hx Hy
    nlinarith only [Hx,Hy,hcircle hw,sq_nonneg R]
  have hY : IsPreconnected (Y '' A) := hA.image _ (Complex.continuous_im.comp
    (continuous_id.sub continuous_const)).continuousOn
  have hno : (0 : ℝ) ∉ Y '' A := by
    rintro ⟨w,hw,he⟩
    have h := hmag hw
    rw [he,abs_zero] at h
    linarith
  have hsame {u v : ℂ} (hu : u ∈ A) (hv : v ∈ A) (h : 0 ≤ Y u) : 0 ≤ Y v := by
    by_contra! hn
    exact hno (hY.ordConnected.out (mem_image_of_mem _ hv) (mem_image_of_mem _ hu) ⟨hn.le,h⟩)
  intro u hu v hv
  have hys : R ≤ |Y u+Y v| := by
    have ha := hmag hu
    have hb := hmag hv
    by_cases h : 0 ≤ Y u
    · have h' := hsame hu hv h
      rw [abs_of_nonneg h] at ha
      rw [abs_of_nonneg h'] at hb
      rw [abs_of_nonneg (add_nonneg h h')]
      linarith
    · have h' : Y v ≤ 0 := le_of_not_ge fun hv' => h (hsame hv hu hv')
      have h'' := le_of_not_ge h
      rw [abs_of_nonpos h''] at ha
      rw [abs_of_nonpos h'] at hb
      rw [abs_of_nonpos (add_nonpos h'' h')]
      linarith
  have hxs : |X u + X v| ≤ 2*κ*R := (abs_add_le _ _).trans
    (by linarith only [(hbound u hu).2,(hbound v hv).2])
  have he : (Y u-Y v)*(Y u+Y v) = -((X u-X v)*(X u+X v)) := by
    nlinarith only [hcircle hu,hcircle hv]
  have ha := congrArg abs he
  simp only [abs_neg,abs_mul] at ha
  have hle : |Y u-Y v| * R ≤ (2*κ*|X u-X v|)*R := calc
    _ ≤ |Y u-Y v| * |Y u+Y v| := mul_le_mul_of_nonneg_left hys (abs_nonneg _)
    _ = _ := ha
    _ ≤ |X u-X v| * (2*κ*R) := mul_le_mul_of_nonneg_left hxs (abs_nonneg _)
    _ = _ := by ring
  simpa [X,Y,Complex.sub_re,Complex.sub_im] using le_of_mul_le_mul_right hle hR

/-- Under a safe branch pole, the whole normalized far arc is a graph of
slope at most twice the threshold (for thresholds at most one half). -/
theorem normalized_farArc_chord_slope {P : Set Plane} (hp : JordanPolygon P) {x q : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hq : q ∈ sphere x (clearance P x))
    (z : ↥(medialAxis P \ {x})) (hsafe : q ∉ closedBall z.val (clearance P z.val))
    {κ : ℝ} (hκ : κ ≤ 1/2)
    (hbelow : rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z ≤ κ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let F w := bishopMobius (e x) (e q) (e w)
    ∀ u ∈ rootMedialFarArc hp hx hproper z, ∀ v ∈ rootMedialFarArc hp hx hproper z,
      |(F u - F v).im| ≤ 2*κ*|(F u - F v).re| := by
  intro e F
  obtain ⟨hR,_,hbound⟩ := normalized_closed_disk_bound hp hx hproper hq z hsafe hbelow
  have hc : ContinuousOn F (rootMedialFarArc hp hx hproper z) := by
    intro w hw
    have hne : e w ≠ e q := fun h => hsafe (e.injective h ▸ sphere_subset_closedBall hw.1)
    exact ((hasDerivAt_bishopMobius hne).continuousAt.comp e.continuous.continuousAt).continuousWithinAt
  have hpre := (isPreconnected_rootMedialFarArc hp hx hproper z).image F hc
  intro u hu v hv
  exact circle_strip_chord_slope hR hκ hpre
    (by rintro _ ⟨w,hw,rfl⟩; exact hbound w hw)
    _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hv)

/-- A compact connected planar arc satisfying the chord slope bound is exactly
the graph of one Lipschitz function over its full projected interval. -/
theorem exists_graph_of_chord_slope {A : Set ℂ} (hc : IsCompact A) (hn : A.Nonempty)
    (hp : IsPreconnected A) {L : ℝ≥0}
    (hslope : ∀ u ∈ A, ∀ v ∈ A, |(u-v).im| ≤ L*|(u-v).re|) :
    ∃ l u : ℝ, l ≤ u ∧ ∃ h : ℝ → ℝ, LipschitzOnWith L h (Icc l u) ∧
      A = (fun t => (⟨t,h t⟩ : ℂ)) '' Icc l u := by
  classical
  let B := Complex.re '' A
  have hB : IsCompact B := hc.image Complex.continuous_re
  have hpre : IsPreconnected B := hp.image _ Complex.continuous_re.continuousOn
  obtain ⟨l,hl⟩ := hB.exists_isLeast (hn.image _)
  obtain ⟨u,hu⟩ := hB.exists_isGreatest (hn.image _)
  have hI : B = Icc l u := subset_antisymm (fun _ h => ⟨hl.2 h,hu.2 h⟩) (hpre.ordConnected.out hl.1 hu.1)
  let w (t : ℝ) := if ht : t ∈ B then Classical.choose ht else (0 : ℂ)
  have hval {t : ℝ} (ht : t ∈ B) : w t ∈ A ∧ (w t).re = t := by
    dsimp only [w]
    rw [dif_pos ht]
    exact Classical.choose_spec ht
  let h (t : ℝ) := (w t).im
  refine ⟨l,u,hl.2 hu.1,h, LipschitzOnWith.of_dist_le_mul ?_, ?_⟩
  · intro s hs t ht
    obtain ⟨hsA,hsr⟩ := hval (hI.symm ▸ hs)
    obtain ⟨htA,htr⟩ := hval (hI.symm ▸ ht)
    simpa only [h,Real.dist_eq,Complex.sub_im,Complex.sub_re,hsr,htr] using hslope _ hsA _ htA
  · apply subset_antisymm
    · intro z hz
      have hzr : z.re ∈ B := ⟨z,hz,rfl⟩
      obtain ⟨hw,hr⟩ := hval hzr
      have hh := hslope _ hw z hz
      simp only [Complex.sub_im,Complex.sub_re,hr,sub_self,abs_zero,mul_zero,abs_nonpos_iff,
        sub_eq_zero] at hh
      exact ⟨z.re,hI ▸ hzr,Complex.ext rfl hh⟩
    · rintro _ ⟨t,ht,rfl⟩
      obtain ⟨hw,hr⟩ := hval (hI.symm ▸ ht)
      change (⟨t,h t⟩ : ℂ) ∈ A
      rwa [← (show (w t) = (⟨t,h t⟩ : ℂ) from Complex.ext hr rfl)]

/-- The full normalized far edge is a Lipschitz graph including every contact. -/
def MedialFarArcGraph {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : Plane) (κ : ℝ≥0)
    (z : ↥(medialAxis P \ {x})) : Prop :=
  let e := Complex.orthonormalBasisOneI.repr.symm
  let F w := bishopMobius (e x) (e q) (e w)
  ∃ l u : ℝ, l ≤ u ∧ ∃ h : ℝ → ℝ, LipschitzOnWith (2*κ) h (Icc l u) ∧
    F '' rootMedialFarArc hp hx hproper z = (fun t => (⟨t,h t⟩ : ℂ)) '' Icc l u ∧
    ∀ w ∈ medialContacts P z.val, (F w).re ∈ Icc l u ∧ (F w).im = h (F w).re

/-- Quantitative description of the disk and of its whole far edge in the
single half-plane chart of the outgoing branch. -/
def ControlledMedialDisk {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : Plane) (κ : ℝ≥0)
    (z : ↥(medialAxis P \ {x})) : Prop :=
  let e := Complex.orthonormalBasisOneI.repr.symm
  let F w := bishopMobius (e x) (e q) (e w)
  let c := bishopDiskCenter (e x) (e q) (e z.val) (clearance P z.val)
  let R := bishopDiskRadius (e x) (e q) (e z.val) (clearance P z.val)
  0 < R ∧ F '' ball z.val (clearance P z.val) = ball c R ∧
    (∀ w ∈ rootMedialFarArc hp hx hproper z, F w ∈ sphere c R ∧ |(F w-c).re| < κ*R) ∧
    MedialFarArcGraph hp hx hproper q κ z

theorem medialFarArcGraph_of_le {P : Set Plane} (hp : JordanPolygon P) {x q : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hq : q ∈ sphere x (clearance P x))
    (z : ↥(medialAxis P \ {x})) (hsafe : q ∉ closedBall z.val (clearance P z.val))
    (κ : ℝ≥0) (hκ : (κ:ℝ) ≤ 1/2)
    (hbelow : rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z ≤ κ) :
    MedialFarArcGraph hp hx hproper q κ z := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let F w := bishopMobius (e x) (e q) (e w)
  let A := rootMedialFarArc hp hx hproper z
  obtain ⟨hc,hn⟩ := medialFarArc_compact_nonempty hp z.property.1
    (show x ∈ medialAxis P \ {z.val} from ⟨hx,Ne.symm z.property.2⟩) hproper
  have hcF : ContinuousOn F A := by
    intro w hw
    have hne : e w ≠ e q := fun h => hsafe (e.injective h ▸ sphere_subset_closedBall hw.1)
    exact ((hasDerivAt_bishopMobius hne).continuousAt.comp e.continuous.continuousAt).continuousWithinAt
  have hslope := normalized_farArc_chord_slope hp hx hproper hq z hsafe hκ hbelow
  have hgraph := exists_graph_of_chord_slope (hc.image_of_continuousOn hcF) (hn.image F)
    ((isPreconnected_rootMedialFarArc hp hx hproper z).image F hcF) (L := 2*κ)
    (by rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩; exact hslope s hs t ht)
  obtain ⟨l,u,hlu,h,hh,he⟩ := hgraph
  refine ⟨l,u,hlu,h,hh,he,?_⟩
  intro w hw
  have hwA : F w ∈ F '' A := mem_image_of_mem _ (contact_mem_rootMedialFarArc hp hx hproper z hw)
  change F '' A = _ at he
  rw [he] at hwA
  obtain ⟨t,ht,he'⟩ := hwA
  have hr := congrArg Complex.re he'
  change t = (F w).re at hr
  exact ⟨hr ▸ ht,hr ▸ (congrArg Complex.im he').symm⟩

theorem controlledMedialDisk_of_below {P : Set Plane} (hp : JordanPolygon P) {x q : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hq : q ∈ sphere x (clearance P x))
    (z : ↥(medialAxis P \ {x})) (hsafe : q ∉ closedBall z.val (clearance P z.val))
    (κ : ℝ≥0) (hκ : (κ:ℝ) ≤ 1/2)
    (hbelow : rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z < κ) :
    ControlledMedialDisk hp hx hproper q κ z := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨hR,hD,hbound⟩ := normalized_uncut_disk hp hx hproper hq z hsafe hbelow
  exact ⟨hR,(image_comp (bishopMobius (e x) (e q)) e _).trans hD,hbound,
    medialFarArcGraph_of_le hp hx hproper hq z hsafe κ hκ hbelow.le⟩

/-- At a selected endpoint the strip closes and a far point attains its edge.
The whole far arc is still one Lipschitz graph in the parent's chart. -/
def ThresholdMedialDisk {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : Plane) (κ : ℝ≥0)
    (z : ↥(medialAxis P \ {x})) : Prop :=
  let e := Complex.orthonormalBasisOneI.repr.symm
  let F w := bishopMobius (e x) (e q) (e w)
  let c := bishopDiskCenter (e x) (e q) (e z.val) (clearance P z.val)
  let R := bishopDiskRadius (e x) (e q) (e z.val) (clearance P z.val)
  0 < R ∧ F '' ball z.val (clearance P z.val) = ball c R ∧
    (∀ w ∈ rootMedialFarArc hp hx hproper z, F w ∈ sphere c R ∧ |(F w-c).re| ≤ κ*R) ∧
    (∃ w ∈ rootMedialFarArc hp hx hproper z, |(F w-c).re| = κ*R) ∧
    MedialFarArcGraph hp hx hproper q κ z

theorem thresholdMedialDisk_of_eq {P : Set Plane} (hp : JordanPolygon P) {x q : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (hq : q ∈ sphere x (clearance P x))
    (z : ↥(medialAxis P \ {x})) (hsafe : q ∉ closedBall z.val (clearance P z.val))
    (κ : ℝ≥0) (hκ : (κ:ℝ) ≤ 1/2)
    (heq : rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z = κ) :
    ThresholdMedialDisk hp hx hproper q κ z := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let f w := bishopTangentSine (e x) (e q) (e w) (Complex.I * (e w - e z.val))
  let A := rootMedialFarArc hp hx hproper z
  obtain ⟨hR,hD,hbound⟩ := normalized_closed_disk_bound hp hx hproper hq z hsafe heq.le
  refine ⟨hR,(image_comp (bishopMobius (e x) (e q)) e _).trans hD,hbound,?_,
    medialFarArcGraph_of_le hp hx hproper hq z hsafe κ hκ heq.le⟩
  have hqx : e q ≠ e x := fun he => (clearance_pos hp.1 hproper hx.1).ne'
    ((mem_sphere.mp hq).symm.trans (dist_eq_zero.mpr (e.injective he)))
  have havoid : e q ∉ e '' A := by
    rintro ⟨w,hw,he⟩
    exact hsafe (e.injective he ▸ sphere_subset_closedBall hw.1)
  obtain ⟨w,hw,hwmax⟩ := exists_isMaxOn_bishopFarArcSine hp z.property.1
    (show x ∈ medialAxis P \ {z.val} from ⟨hx,Ne.symm z.property.2⟩) hproper hqx havoid
  have hsup : sSup (f '' A) = f w := by
    apply le_antisymm
    · apply csSup_le ⟨_,mem_image_of_mem f hw⟩
      rintro _ ⟨v,hv,rfl⟩
      exact hwmax hv
    · exact farArc_tangent_le_max hp hx hproper (e q) z hw
  have hfw : f w = κ := hsup.symm.trans heq
  have hr := clearance_pos hp.1 hproper z.property.1.1
  have hdist : clearance P z.val < ‖e z.val - e q‖ := by
    rw [← dist_eq_norm,e.isometry.dist_eq,dist_comm]
    exact lt_of_not_ge fun h => hsafe (mem_closedBall.mpr h)
  have hΔ : 0 < diskPolePower (e q) (e z.val) (clearance P z.val) :=
    sub_pos.mpr ((sq_lt_sq₀ hr.le (norm_nonneg _)).mpr hdist)
  have hwS : e w ∈ sphere (e z.val) (clearance P z.val) := by
    rw [mem_sphere,e.isometry.dist_eq]
    exact mem_sphere.mp hw.1
  dsimp only [f] at hfw
  rw [bishopTangentSine_of_transformed_circle hr hΔ hwS] at hfw
  exact ⟨w,hw,(div_eq_iff hR.ne').mp hfw⟩

theorem thresholdMedialDisk_of_stopGeneration {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (Q : ↥(medialBranches P x) → Plane) (hsafe : ∀ B, IsBranchStopPole P x B.val (Q B))
    (κ : ℝ≥0) (hκ : (κ:ℝ) ≤ 1/2) {c : ↥(medialAxis P \ {x})}
    (hc : c ∈ rootStopGeneration hp hx hproper Q κ) :
    let q := Q (medialBranchOf c)
    rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) c = κ ∧
      ThresholdMedialDisk hp hx hproper q κ c :=
  ⟨hc.1,thresholdMedialDisk_of_eq hp hx hproper (hsafe _).1.1 c
    ((hsafe _).2 c (mem_connectedComponentIn c.property)) κ hκ hc.1⟩

/-- Every point of a child-free outward subtree in a fixed branch obeys the
disk and graph bounds in the very same chart. In particular this holds right
up to a boundary leaf for every interior point of its uncut terminal branch. -/
theorem controlled_disks_on_uncut_branch {P : Set Plane} (hp : JordanPolygon P)
    {x r : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (Q : ↥(medialBranches P x) → Plane) (hsafe : ∀ B, IsBranchStopPole P x B.val (Q B))
    (children : Set Plane) (κ : ℝ≥0) (hκ : (κ:ℝ) ≤ 1/2)
    (hhit : ∀ z : ↥(medialAxis P \ {x}), OutwardMedialStep P r x z.val →
      let q := Complex.orthonormalBasisOneI.repr.symm (Q (medialBranchOf z))
      κ ≤ rootFarArcSineMax hp hx hproper q z → ∃ c ∈ children, MedialFirstHitPath hp hx hproper q κ z.val c)
    (B : ↥(medialBranches P x)) (z : ↥(medialAxis P \ {x})) (hzB : z.val ∈ B.val)
    (hz : OutwardMedialStep P r x z.val) (huncut : z.val ∈ uncutMedialSubtree P x children) :
    rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm (Q B)) z < κ ∧
      ControlledMedialDisk hp hx hproper (Q B) κ z := by
  obtain ⟨w,hw⟩ := B.property
  change connectedComponentIn (medialAxis P \ {x}) w.val = B.val at hw
  have hwz : z.val ∈ connectedComponentIn (medialAxis P \ {x}) w.val := by rwa [hw]
  have heq : medialBranchOf z = B := Subtype.ext ((connectedComponentIn_eq hwz).symm.trans hw)
  have hl := below_threshold_on_uncut_subtree hp hx hproper Q children hhit hz huncut
  rw [heq] at hl
  exact ⟨hl,controlledMedialDisk_of_below hp hx hproper (hsafe B).1.1 z ((hsafe B).2 z hzB) κ hκ hl⟩

/-- Every strict interior prefix point on *any* simple medial path to an actual
selected child has a controlled disk, with the child's branch pole fixed. -/
theorem controlled_disks_on_path_to_child {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (Q : ↥(medialBranches P x) → Plane) (hsafe : ∀ B, IsBranchStopPole P x B.val (Q B))
    (κ : ℝ≥0) (hκ : (κ:ℝ) ≤ 1/2) (c : ↥(medialAxis P \ {x}))
    (hc : c ∈ rootStopGeneration hp hx hproper Q κ)
    {a b : ℝ} {g : Curve} (hab : a ≤ b) (h₀ : g a = x) (h₁ : g b = c.val)
    (hg : ContinuousOn g (Icc a b)) (hi : InjOn g (Icc a b))
    (hM : MapsTo g (Icc a b) (medialAxis P)) {s : ℝ} (hs : s ∈ Ioo a b) :
    let q := Q (medialBranchOf c)
    ∃ z : ↥(medialAxis P \ {x}), z.val = g s ∧ medialBranchOf z = medialBranchOf c ∧
      rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) z < κ ∧
      ControlledMedialDisk hp hx hproper q κ z := by
  classical
  intro q
  obtain ⟨E,hE,hmed,hV,hleaf⟩ := hp.exists_medialAxis_tree {x,c.val}
  let r : E.Vertex := ⟨x,hV _ (by simp) hx⟩
  let v : E.Vertex := ⟨c.val,hV _ (by simp) c.property.1⟩
  obtain ⟨p,hp'⟩ := hE.connected.exists_isPath r v
  have he := hp.medial_path_image_eq_walkImage hE (r := r) (z := v) hx hp' hab hg hi hM h₀ h₁
  have hfirst := (hp.firstAngleOnTrace_iff_mem_centers hE hmed hleaf (r := r) (z := v)
    hx c.property hproper (Complex.orthonormalBasisOneI.repr.symm q) κ hp').mpr hc
  let z : ↥(medialAxis P \ {x}) := ⟨g s,hM (mem_Icc_of_Ioo hs),
    fun hh => hs.1.ne (hi ⟨le_rfl,hab⟩ (mem_Icc_of_Ioo hs) (h₀.trans hh.symm))⟩
  have hzc : z ≠ c := fun h => hs.2.ne (hi (mem_Icc_of_Ioo hs) ⟨hab,le_rfl⟩
    ((congrArg Subtype.val h).trans h₁.symm))
  have hl := hfirst.2.2 z (he ▸ (mem_image_of_mem g (mem_Icc_of_Ioo hs))) hzc
  have hsB : z.val ∈ (medialBranchOf c).val := by
    apply (isPreconnected_Icc.image g (hg.mono (Icc_subset_Icc_left hs.1.le))).subset_connectedComponentIn
      ⟨b,⟨hs.2.le,le_rfl⟩,h₁⟩ _ ⟨s,⟨le_rfl,hs.2.le⟩,rfl⟩
    rintro _ ⟨t,ht,rfl⟩
    have ht' : t ∈ Icc a b := ⟨hs.1.le.trans ht.1,ht.2⟩
    exact ⟨hM ht',fun hh => (hs.1.trans_le ht.1).ne (hi ⟨le_rfl,hab⟩ ht' (h₀.trans hh.symm))⟩
  have heB : medialBranchOf z = medialBranchOf c := Subtype.ext (connectedComponentIn_eq hsB).symm
  exact ⟨z,rfl,heB,hl,controlledMedialDisk_of_below hp hx hproper (hsafe _).1.1 z
    ((hsafe _).2 z hsB) κ hκ hl⟩

/-- A walk is allowed to end at a boundary leaf. Every positive parameter
strictly before that endpoint has the branch estimates as long as the traversed
closed prefix has not met a child. -/
theorem controlled_disk_before_leaf {P : Set Plane} (hp : JordanPolygon P)
    {E : EmbeddedArcGraph (closure (medialAxis P))}
    (hmed : medialAxis P = ((E.vertices : Set Plane) ∩ P) ∪ ⋃ j, E.openArc j)
    (hleaf : ∀ v : E.Vertex, v.val ∉ P → ∃! w : E.Vertex, E.graph.Adj v w)
    (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)
    {x v : E.Vertex} (hx : x.val ∈ medialAxis P) {p : E.graph.Walk x v} (hi : p.IsPath)
    {r : Plane} (hproper : P ≠ univ) (Q : ↥(medialBranches P x.val) → Plane)
    (hsafe : ∀ B, IsBranchStopPole P x.val B.val (Q B))
    (children : Set Plane) (κ : ℝ≥0) (hκ : (κ:ℝ) ≤ 1/2)
    (hhit : ∀ z : ↥(medialAxis P \ {x.val}), OutwardMedialStep P r x.val z.val →
      let q := Complex.orthonormalBasisOneI.repr.symm (Q (medialBranchOf z))
      κ ≤ rootFarArcSineMax hp hx hproper q z → ∃ c ∈ children, MedialFirstHitPath hp hx hproper q κ z.val c)
    {t : ℝ} (ht : t ∈ Ioo 0 (p.length : ℝ))
    (hactive : EmbeddedArcGraph.walkParameter H p t ∉ connectedComponentIn (medialAxis P \ {x.val}) r)
    (havoid : MapsTo (EmbeddedArcGraph.walkParameter H p) (Icc 0 t) childrenᶜ) :
    ∃ z : ↥(medialAxis P \ {x.val}), z.val = EmbeddedArcGraph.walkParameter H p t ∧
      rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm (Q (medialBranchOf z))) z < κ ∧
      ControlledMedialDisk hp hx hproper (Q (medialBranchOf z)) κ z := by
  let g := EmbeddedArcGraph.walkParameter H p
  have htI := mem_Icc_of_Ioo ht
  have hinj := EmbeddedArcGraph.walkParameter_injective H hi
  have hM : g t ∈ medialAxis P := by
    rcases walkImage_subset_medialAxis_insert_end hmed hleaf hx.1 hi
      (EmbeddedArcGraph.walkParameter_mem_walkImage H p htI) with h | h
    · exact (ht.2.ne (hinj htI ⟨by positivity,le_rfl⟩
        (h.trans (EmbeddedArcGraph.walkParameter_end H p).symm))).elim
    · exact h
  let z : ↥(medialAxis P \ {x.val}) := ⟨g t,hM,fun h =>
    ht.1.ne (hinj ⟨le_rfl,by positivity⟩ htI ((EmbeddedArcGraph.walkParameter_zero H p).trans h.symm))⟩
  obtain ⟨_,hl⟩ := EmbeddedArcGraph.walkParameter_lipschitz H p
  have hMpre := walkParameter_prefix_medial hmed hleaf H hx.1 hi htI hM
  have hu : z.val ∈ uncutMedialSubtree P x.val children :=
    (isPreconnected_Icc.image g (hl.continuousOn.mono (Icc_subset_Icc_right ht.2.le))).subset_connectedComponentIn
      ⟨0,⟨le_rfl,ht.1.le⟩,EmbeddedArcGraph.walkParameter_zero H p⟩
      (by rintro _ ⟨s,hs,rfl⟩; exact ⟨hMpre hs,havoid hs⟩) ⟨t,⟨ht.1.le,le_rfl⟩,rfl⟩
  exact ⟨z,rfl,controlled_disks_on_uncut_branch hp hx hproper Q hsafe children κ hκ hhit
    (medialBranchOf z) z (mem_connectedComponentIn z.property) ⟨z.property,hactive⟩ hu⟩

/-- The locally finite recursion and all child-free subtree graph estimates use
one and the same system of poles, children and clearance disks. -/
theorem JordanPolygon.exists_locallyFinite_controlled_subtrees {P : Set Plane} (hp : JordanPolygon P)
    {r : Plane} (hr : r ∈ medialAxis P) (hproper : P ≠ univ) (κ : ℝ≥0) (hpos : 0 < (κ:ℝ)) (hsmall : (κ:ℝ) ≤ 1/2) :
    ∃ (Q : (x : medialAxis P) → ↥(medialBranches P x.val) → Plane) (child : Plane → Set Plane),
      (∀ (x : medialAxis P) (B), IsBranchStopPole P x.val B.val (Q x B)) ∧
      (∀ x : medialAxis P, (child x.val).Finite ∧ RootFacingMedialAntichain P x.val (child x.val) ∧
        (∀ c ∈ child x.val, OutwardMedialStep P r x.val c ∧ ContactChordStep P κ 96 x.val c ∧
          c ∈ Subtype.val '' rootStopGeneration hp x.property hproper (Q x) κ) ∧
        ∀ z : ↥(medialAxis P \ {x.val}), OutwardMedialStep P r x.val z.val →
          let q := Complex.orthonormalBasisOneI.repr.symm (Q x (medialBranchOf z))
          κ ≤ rootFarArcSineMax hp x.property hproper q z →
          ∃ c ∈ child x.val, MedialFirstHitPath hp x.property hproper q κ z.val c) ∧
      (∀ n, (medialStopLevel child r n).Finite ∧ medialStopLevel child r n ⊆ medialAxis P ∧
        RootFacingMedialAntichain P r (medialStopLevel child r n)) ∧
      (∀ d > 0, ((⋃ n, medialStopLevel child r n) ∩ {z | d ≤ clearance P z}).Finite) ∧
      LocallyFinite (fun c : {x : medialAxis P | x.val ∈ ⋃ n, medialStopLevel child r n} =>
        ({c.val} : Set (medialAxis P))) ∧
      ∀ (x : medialAxis P) (B : ↥(medialBranches P x.val)) (z : ↥(medialAxis P \ {x.val})),
        z.val ∈ B.val → OutwardMedialStep P r x.val z.val →
        z.val ∈ uncutMedialSubtree P x.val (child x.val) →
          rootFarArcSineMax hp x.property hproper (Complex.orthonormalBasisOneI.repr.symm (Q x B)) z < κ ∧
          ControlledMedialDisk hp x.property hproper (Q x B) κ z := by
  obtain ⟨Q,child,hQ,hchild,hlevels,hfloor,hloc⟩ := hp.exists_locallyFinite_outward_stop_recursion hr hproper hpos
  refine ⟨Q,child,hQ,hchild,hlevels,hfloor,hloc,?_⟩
  intro x B z hB hout hu
  exact controlled_disks_on_uncut_branch hp x.property hproper (Q x) (hQ x) (child x.val)
    κ hsmall (hchild x).2.2.2 B z hB hout hu

end

end Mo510489
