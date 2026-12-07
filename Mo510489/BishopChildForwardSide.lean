import Mo510489.BishopForwardGraphCriterion

/-! Round 9 candidate. Identify the upper side of the actual child cut.
All chart transports use the actual parent pole, not a new arbitrary pole. -/
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₉ := Complex.orthonormalBasisOneI.repr

/-- The vertical ray from an interior disk point reaches the upper circle. -/
theorem upper_circle_vertical_point₉ {C w : ℂ} {R : ℝ}
    (hR : 0 < R) (hw : w ∈ ball C R) :
    ∃ v ∈ sphere C R, v.re = w.re ∧ w.im < v.im ∧ 0 < (v-C).im := by
  let x := (w-C).re
  let y := (w-C).im
  have hnorm : x^2+y^2 < R^2 := by
    have hh := (sq_lt_sq₀ (norm_nonneg (w-C)) hR.le).mpr (show ‖w-C‖ < R from by
      rw [← dist_eq_norm]; exact mem_ball.mp hw)
    rw [Complex.sq_norm,Complex.normSq_apply] at hh
    simpa only [x,y,pow_two] using hh
  have hrad : 0 < R^2-x^2 := by nlinarith [sq_nonneg y]
  let z := Real.sqrt (R^2-x^2)
  have hz : 0 < z := Real.sqrt_pos.2 hrad
  have hzsq : z^2 = R^2-x^2 := Real.sq_sqrt hrad.le
  have hy : y < z := by
    by_contra! hn
    have hh := (sq_le_sq₀ hz.le (hz.le.trans hn)).mpr hn
    nlinarith only [hh,hzsq,hnorm]
  let v : ℂ := ⟨w.re,C.im+z⟩
  refine ⟨v,?_,rfl,?_,?_⟩
  · rw [mem_sphere,dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) hR.le).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [v,Complex.sub_re,Complex.sub_im]
    have hx : (w.re - C.re) = x := by simp [x,Complex.sub_re]
    rw [hx]
    nlinarith only [hzsq]
  · change w.im < C.im+z
    change w.im-C.im < z at hy
    linarith
  · change 0 < C.im+z-C.im
    linarith

/-- Steep differences are preserved by convex interpolation. -/
theorem steep_lineMap₉ {K : ℝ≥0} {w u v : ℂ}
    (hu : SteepUp₇ K (u-w)) (hv : SteepUp₇ K (v-w))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    SteepUp₇ K (AffineMap.lineMap (k := ℝ) u v t-w) := by
  have he : AffineMap.lineMap (k := ℝ) u v t-w =
      ((1-t:ℝ):ℂ)*(u-w)+(t:ℂ)*(v-w) := by
    rw [AffineMap.lineMap_apply_module,Complex.real_smul,Complex.real_smul]
    push_cast; ring
  rw [he]
  unfold SteepUp₇ at hu hv ⊢
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  have ha := sub_nonneg.mpr ht.2
  have hb := ht.1
  have h1 : (K:ℝ)*|((1-t)*(u-w).re)+t*(v-w).re| ≤
      (1-t)*((K:ℝ)*|(u-w).re|)+t*((K:ℝ)*|(v-w).re|) := by
    calc
      _ ≤ (K:ℝ)*(|((1-t)*(u-w).re)|+|t*(v-w).re|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) K.coe_nonneg
      _ = _ := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]; ring
  apply h1.trans_lt
  by_cases h : t = 0
  · subst t; simpa using hu
  · have hh := mul_lt_mul_of_pos_left hv (lt_of_le_of_ne hb (Ne.symm h))
    have hh' := mul_le_mul_of_nonneg_left hu.le ha
    linarith only [hh,hh']

/-- Interpolating an interior point with a closed-disk point remains
strictly inside until the latter endpoint. -/
theorem disk_lineMap_interior₉ {C u v : ℂ} {R : ℝ}
    (hu : u ∈ ball C R) (hv : v ∈ closedBall C R)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    AffineMap.lineMap (k := ℝ) u v t ∈ ball C R := by
  rw [mem_ball,dist_eq_norm]
  have he : AffineMap.lineMap (k := ℝ) u v t-C =
      ((1-t:ℝ):ℂ)*(u-C)+(t:ℂ)*(v-C) := by
    rw [AffineMap.lineMap_apply_module,Complex.real_smul,Complex.real_smul]
    push_cast; ring
  rw [he]
  have h1 : ‖u-C‖ < R := by rw [← dist_eq_norm]; exact mem_ball.mp hu
  have h2 : ‖v-C‖ ≤ R := by rw [← dist_eq_norm]; exact mem_closedBall.mp hv
  calc
    _ ≤ ‖((1-t:ℝ):ℂ)*(u-C)‖+‖(t:ℂ)*(v-C)‖ := norm_add_le _ _
    _ = (1-t)*‖u-C‖+t*‖v-C‖ := by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2.le),abs_of_nonneg ht.1]
    _ < R := by
      have hlt := mul_lt_mul_of_pos_left h1 (sub_pos.mpr ht.2)
      have hle := mul_le_mul_of_nonneg_left h2 ht.1
      linarith only [hlt,hle]

/-- Transport all three child-disk sets through one safe parent chart. -/
theorem signed_chart_child_disk₉ {P : Set Plane} {x s y : Plane}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x))
    (hy : 0 < clearance P y) (hsafe : s ∉ closedBall y (clearance P y)) :
    let J := signedSupportChart x s
    let C := bishopDiskCenter (e₉.symm x) (e₉.symm s) (e₉.symm y) (clearance P y)
    let R := bishopDiskRadius (e₉.symm x) (e₉.symm s) (e₉.symm y) (clearance P y)
    0 < R ∧ J '' ball y (clearance P y) = ball C R ∧
      J '' closedBall y (clearance P y) = closedBall C R ∧
      J '' sphere y (clearance P y) = sphere C R := by
  intro J C R
  have hne := chart_pole_ne_center₂ hr hs
  have hD : 0 < diskPolePower (e₉.symm s) (e₉.symm y) (clearance P y) := by
    have h := lt_of_not_ge (fun h => hsafe (mem_closedBall.mpr h))
    rw [← e₉.symm.isometry.dist_eq,dist_comm (e₉.symm s),dist_eq_norm] at h
    exact sub_pos.mpr ((sq_lt_sq₀ hy.le (norm_nonneg _)).mpr h)
  have hR : 0 < R := by
    change 0 < (2*‖e₉.symm s-e₉.symm x‖)*clearance P y / diskPolePower (e₉.symm s) (e₉.symm y) (clearance P y)
    exact div_pos (mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))) hy) hD
  have hb : e₉.symm '' ball y (clearance P y) = ball (e₉.symm y) (clearance P y) := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩; rw [mem_ball,e₉.symm.isometry.dist_eq]; exact hv
    · intro hw
      refine ⟨e₉ w,?_,e₉.symm_apply_apply w⟩
      rw [mem_ball,← e₉.symm.isometry.dist_eq,e₉.symm_apply_apply]; exact hw
  have hc : e₉.symm '' closedBall y (clearance P y) = closedBall (e₉.symm y) (clearance P y) := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩; rw [mem_closedBall,e₉.symm.isometry.dist_eq]; exact hv
    · intro hw
      refine ⟨e₉ w,?_,e₉.symm_apply_apply w⟩
      rw [mem_closedBall,← e₉.symm.isometry.dist_eq,e₉.symm_apply_apply]; exact hw
  have hf : e₉.symm '' sphere y (clearance P y) = sphere (e₉.symm y) (clearance P y) := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩; rw [mem_sphere,e₉.symm.isometry.dist_eq]; exact hv
    · intro hw
      refine ⟨e₉ w,?_,e₉.symm_apply_apply w⟩
      rw [mem_sphere,← e₉.symm.isometry.dist_eq,e₉.symm_apply_apply]; exact hw
  refine ⟨hR,?_,?_,?_⟩
  · change (bishopMobius (e₉.symm x) (e₉.symm s) ∘ e₉.symm) '' _ = _
    rw [image_comp,hb]; exact bishopMobius_image_disk hne hy hD
  · change (bishopMobius (e₉.symm x) (e₉.symm s) ∘ e₉.symm) '' _ = _
    rw [image_comp,hc]; exact bishopMobius_image_closedBall hne hy hD
  · change (bishopMobius (e₉.symm x) (e₉.symm s) ∘ e₉.symm) '' _ = _
    rw [image_comp,hf]; exact bishopMobius_image_child_sphere hne hy hD

/-- Abstract upper-side selection. The upper endpoint is a physical
point in the other side. Every interior point above the chord cone
connects to it inside the safe disk without crossing the cut. -/
theorem chart_child_upper_side₉ {P : Set Plane} {τ : Curve} (B : OpenCutSide₂ P τ)
    {x s y w p : Plane} {C : ℂ} {R : ℝ} {K : ℝ≥0}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x))
    (hsafe : s ∉ closedBall y (clearance P y))
    (hD : ball y (clearance P y) ⊆ P)
    (hb : signedSupportChart x s '' ball y (clearance P y) = ball C R)
    (hc : signedSupportChart x s '' closedBall y (clearance P y) = closedBall C R)
    (hw : w ∈ cutInterior τ) (hp : p ∈ B.other)
    (hpc : p ∈ closedBall y (clearance P y))
    (hup : SteepUp₇ K (signedSupportChart x s p-signedSupportChart x s w))
    (hslope : ∀ z ∈ cutInterior τ,
      |(signedSupportChart x s z-signedSupportChart x s w).im| ≤
        (K:ℝ)*|(signedSupportChart x s z-signedSupportChart x s w).re|)
    {v : ℂ} (hv : v ∈ ball C R)
    (hd : SteepUp₇ K (v-signedSupportChart x s w)) :
    v ∈ signedSupportChart x s '' (B.other ∩ ball y (clearance P y)) := by
  let J := signedSupportChart x s
  let F (z : ℂ) := e₉ (bishopMobiusInverse (e₉.symm x) (e₉.symm s) z)
  have hnon {z : Plane} (hz : z ∈ closedBall y (clearance P y)) : z ≠ s := fun h => hsafe (h ▸ hz)
  have hF {z : ℂ} (hz : z ∈ closedBall C R) : F z ∈ closedBall y (clearance P y) ∧ J (F z) = z := by
    obtain ⟨q,hq,rfl⟩ := hc.symm ▸ hz
    have he : F (J q) = q := chart_inverse₂ hr hs (hnon hq)
    rw [he]; exact ⟨hq,rfl⟩
  have hFball {z : ℂ} (hz : z ∈ ball C R) : F z ∈ ball y (clearance P y) := by
    obtain ⟨q,hq,rfl⟩ := hb.symm ▸ hz
    have he : F (J q) = q := chart_inverse₂ hr hs (hnon (ball_subset_closedBall hq))
    rwa [he]
  have hcont : ContinuousOn F (closedBall C R) := by
    intro z hz
    have hn : z ≠ -I := by
      obtain ⟨q,hq,rfl⟩ := hc.symm ▸ hz
      exact signedSupportChart_ne_inversePole₈ hr hs (hnon hq)
    apply ContinuousAt.continuousWithinAt
    apply e₉.continuous.continuousAt.comp
    unfold bishopMobiusInverse
    exact continuousAt_const.sub (continuousAt_const.div ((continuous_id.add continuous_const).continuousAt)
      (fun h => hn (eq_neg_of_add_eq_zero_left h)))
  let L := segment ℝ v (J p)
  have hpR : J p ∈ closedBall C R := hc ▸ mem_image_of_mem J hpc
  have hLc : L ⊆ closedBall C R := (convex_closedBall _ _).segment_subset (ball_subset_closedBall hv) hpR
  have hpre : IsPreconnected (F '' L) := (convex_segment (𝕜 := ℝ) v (J p)).isPreconnected.image _ (hcont.mono hLc)
  have hpF : F (J p) = p := chart_inverse₂ hr hs (hnon hpc)
  have hLpart : F '' L ⊆ P \ cutInterior τ := by
    rintro q ⟨z,hz,rfl⟩
    have hzC := hLc hz
    have hP : F z ∈ P := by
      simp only [L] at hz
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨t,ht,rfl⟩ := hz
      by_cases he : t = 1
      · subst t
        have hpP : p ∈ P \ cutInterior τ := B.partition ▸ Or.inr hp
        simpa [hpF] using hpP.1
      · exact hD (hFball (disk_lineMap_interior₉ hv hpR ⟨ht.1,lt_of_le_of_ne ht.2 he⟩))
    have hsteep : SteepUp₇ K (z-J w) := by
      simp only [L] at hz
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨t,ht,rfl⟩ := hz
      exact steep_lineMap₉ hd hup ht
    refine ⟨hP,fun h => ?_⟩
    have hh := hslope (F z) h
    have hJF : signedSupportChart x s (F z) = z := by simpa only [J] using (hF hzC).2
    rw [hJF] at hh
    exact (not_lt_of_ge ((le_abs_self _).trans hh)) hsteep
  have hmeet : (F '' L ∩ B.other).Nonempty := by
    refine ⟨p,?_,hp⟩
    exact ⟨J p,right_mem_segment ℝ v (J p),hpF⟩
  have hsub := preconnected_subset_of_open_partition₂ hpre B.other_open B.outward_open
    B.separated.symm ((union_comm _ _).trans B.partition) hLpart hmeet
  have hvF := hsub (mem_image_of_mem F (left_mem_segment ℝ v (J p)))
  exact ⟨F v,⟨hvF,hFball hv⟩,(hF (ball_subset_closedBall hv)).2⟩

variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- Actual immediate child: every sufficiently short steep forward step
lands in the child's root-facing side, in the unchanged parent chart. -/
theorem ActiveSignedNode₃.child_other_forward₉ {T : RegularMedialStoppingTree hp hproper lo hi α}
    {x y : T.StopNode} (A : ActiveSignedNode₃ T x) (B : ActiveSignedNode₃ T y)
    (hx : x ∈ activeStopCenters P T.child T.root.val) (hxy : y.val ∈ T.child x.val)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    (K : ℝ≥0) (hK : 1/Real.cos (2*α) ≤ (K:ℝ))
    {w : Plane} (hw : w ∈ cutInterior B.σ) (d : ℂ) (hd : SteepUp₇ K d) :
    let J := signedSupportChart x.val A.chart.pole
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ,
      J w+(t:ℂ)*d ∈ J '' ((B.chart.toOpenCutSide hα hαπ).other ∩ ball y.val (clearance P y.val)) := by
  intro J
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  have hout := ((T.child_spec X).2.1 y.val hxy).1
  let Y : ↥(medialAxis P \ {x.val}) := ⟨y.val,hout.1⟩
  obtain ⟨a,b,_,hab⟩ := T.active_pair₃ hx
  have hbranch := hp.outward_branch_unique₃ hproper x.property.1
    ⟨T.root.property,Ne.symm x.property.2⟩ A.outward hout ⟨a,b,hab⟩
  have hBeq : medialBranchOf A.z = medialBranchOf Y := by
    apply Subtype.ext
    change connectedComponentIn (medialAxis P \ {x.val}) A.z.val =
      connectedComponentIn (medialAxis P \ {x.val}) y.val
    first | exact connectedComponentIn_eq hbranch | exact (connectedComponentIn_eq hbranch).symm
  have hsEq : A.chart.pole = T.pole X (medialBranchOf Y) := by rw [A.pole_eq,hBeq]
  have hsafe := (A.edge_geometry hx hxy hlo hhi hα hαπ hgap).1
  have hr := clearance_pos hp.1 hproper x.property.1.1
  have hy := clearance_pos hp.1 hproper y.property.1.1
  let C := bishopDiskCenter (e₉.symm x.val) (e₉.symm A.chart.pole) (e₉.symm y.val) (clearance P y.val)
  let R := bishopDiskRadius (e₉.symm x.val) (e₉.symm A.chart.pole) (e₉.symm y.val) (clearance P y.val)
  obtain ⟨hR,hb,hc,hf⟩ := signed_chart_child_disk₉ hr A.chart.pole_mem.1 hy hsafe
  have hwB := (B.chart.cut_zero hα hαπ).1 hw
  have hwJ : J w ∈ ball C R := hb ▸ mem_image_of_mem J hwB
  obtain ⟨v,hv,hvre,hvim,hvup⟩ := upper_circle_vertical_point₉ hR hwJ
  obtain ⟨p,hps,hpv⟩ := hf.symm ▸ hv
  have hlow := T.child_farArc_lower₆ hhi X Y hxy
  have hlow' : ∀ z ∈ rootMedialFarArc hp x.property.1 hproper Y, (J z-C).im < 0 := by
    intro z hz
    have h := hlow z hz
    change (signedSupportChart x.val (T.pole X (medialBranchOf Y)) z -
      bishopDiskCenter (e₉.symm x.val) (e₉.symm (T.pole X (medialBranchOf Y))) (e₉.symm y.val) (clearance P y.val)).im < 0 at h
    rw [← hsEq] at h; exact h
  have hpfar : p ∉ rootMedialFarArc hp x.property.1 hproper Y := by
    intro h
    have hh := hlow' p h
    rw [show J p = v from by simpa only [J] using hpv] at hh
    exact hh.not_gt hvup
  have hfree : p ∉ medialContacts P y.val := fun h => hpfar (contact_mem_rootMedialFarArc hp x.property.1 hproper Y h)
  have hpP : p ∈ P := ((sphere_inter_eq_sdiff_medialContacts hp.1 hy).symm ▸
    (show p ∈ sphere y.val (clearance P y.val) \ medialContacts P y.val from ⟨hps,hfree⟩)).2
  have hdiff : B.z.val ∉ connectedComponentIn (medialAxis P \ {y.val}) x.val := by
    rw [← connectedComponentIn_eq (hout.parent_on_root_side hp T.root.property x.property.1)]
    exact B.outward.2
  have hnear : p ∉ medialNearArc hp y.property.1 B.z.property hproper := fun h =>
    hpfar (hp.closed_outgoing_gap_subset_farArc x.property.1 hproper Y.property B.z.property hdiff (subset_closure h))
  have hpB : p ∈ (B.chart.toOpenCutSide hα hαπ).other := by
    have houtside : p ∈ P \ ball y.val (clearance P y.val) := ⟨hpP,fun h => (mem_ball.mp h).ne (mem_sphere.mp hps)⟩
    have hns : p ∉ connectedComponentIn (P \ medialSpokes P y.val) B.z.val := fun h =>
      hnear ((hp.mem_medialNearArc_iff_spokeComponent y.property.1 B.z.property hproper ⟨hps,hfree⟩).mpr h)
    exact Or.inr ⟨houtside,outside_disk_mem_slit₂ hp hproper houtside,hns⟩
  have hup : SteepUp₇ K (J p-J w) := by
    rw [show J p = v from by simpa only [J] using hpv]
    unfold SteepUp₇
    rw [Complex.sub_re,hvre,sub_self,abs_zero,mul_zero,Complex.sub_im]
    exact sub_pos.mpr hvim
  have hslope : ∀ z ∈ cutInterior B.σ, |(J z-J w).im| ≤ (K:ℝ)*|(J z-J w).re| := by
    intro z hz
    exact (A.child_cut_chord_bound₈ hx hxy hlo hhi hα hαπ hgap hsmall B.σmem hz hw).trans
      (mul_le_mul_of_nonneg_right hK (abs_nonneg _))
  let g (t : ℝ) := J w+(t:ℂ)*d
  have hg : Continuous g := by dsimp [g]; fun_prop
  have h0 : g 0 ∈ ball C R := by simpa [g] using hwJ
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (isOpen_ball.preimage hg) 0 h0
  refine ⟨δ,hδ,fun t ht => ?_⟩
  have htB : g t ∈ ball C R := hball (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]; exact ht.2)
  have htup : SteepUp₇ K (g t-J w) := by
    have he : g t-J w = (t:ℂ)*d := by dsimp [g]; ring
    rw [he]
    unfold SteepUp₇ at hd ⊢
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    rw [abs_mul,abs_of_pos ht.1]
    calc
      _ = t*((K:ℝ)*|d.re|) := by ring
      _ < t*d.im := mul_lt_mul_of_pos_left hd ht.1
  exact chart_child_upper_side₉ (B.chart.toOpenCutSide hα hαπ) hr A.chart.pole_mem.1 hsafe
    (ball_clearance_subset P y.val) hb hc hw hpB (sphere_subset_closedBall hps) hup hslope htB htup

end
end Mo510489
