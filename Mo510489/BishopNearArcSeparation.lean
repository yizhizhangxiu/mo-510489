import Mo510489.SpokeSeparation
import Mo510489.BishopMobius

/-! # The near arc of a separated medial disk -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 (Plane)

noncomputable section

/-- Every punctured medial component contains an overlapping disk. The near
arc is thus defined for every other medial center, including distant ones. -/
theorem JordanPolygon.existsUnique_nearArc_of_medialCenter {P : Set Plane}
    (hp : JordanPolygon P) {x y : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) :
    ∃! C : Set Plane, ∃ z : overlappingMedialCenters P x,
      z.val ∈ connectedComponentIn (medialAxis P \ {x}) y ∧
      overlapNearArc hp.1 hproper hx z = C := by
  let := hp.isSimplyConnected_medialAxis.simplyConnectedSpace
  let a : medialAxis P := ⟨x, hx⟩
  let b : medialAxis P := ⟨y, hy.1⟩
  let γ : Path a b := PathConnectedSpace.somePath a b
  let η (t : ℝ) : Plane := (γ (projIcc 0 1 zero_le_one t)).val
  have hη : Continuous η := continuous_subtype_val.comp (γ.continuous.comp continuous_projIcc)
  have hη₀ : η 0 = x := by
    dsimp only [η]
    rw [show projIcc (0 : ℝ) 1 zero_le_one 0 = 0 from projIcc_left _, γ.source]
  have hη₁ : η 1 = y := by
    dsimp only [η]
    rw [show projIcc (0 : ℝ) 1 zero_le_one 1 = 1 from projIcc_right _, γ.target]
  let T : Set ℝ := Icc 0 1 ∩ η ⁻¹' {x}
  have hc : IsCompact T := isCompact_Icc.inter_right (isClosed_singleton.preimage hη)
  obtain ⟨s, hs⟩ := hc.exists_isGreatest ⟨0, ⟨left_mem_Icc.mpr zero_le_one, hη₀⟩⟩
  have hs1 : s < 1 := lt_of_le_of_ne hs.1.1.2 (fun he => hy.2 (hη₁ ▸ (he ▸ hs.1.2)))
  let f (t : ℝ) := η (s + (1 - s) * t)
  have hf : Continuous f := by unfold f; fun_prop
  have hf₀ : f 0 = x := by simpa [f] using hs.1.2
  have hf₁ : f 1 = y := by
    change η (s + (1 - s) * 1) = y
    rw [show s + (1 - s) * 1 = 1 by ring, hη₁]
  have hpath : MapsTo f (Ioc 0 1) (medialAxis P \ {x}) := by
    intro t ht
    have hst : s < s + (1 - s) * t := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hs1) ht.1)
    have ht1 : s + (1 - s) * t ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs1.le) (sub_nonneg.mpr ht.2)]
    refine ⟨(γ (projIcc 0 1 zero_le_one _)).property, fun he => hst.not_ge (hs.2 ?_)⟩
    exact ⟨⟨hs.1.1.1.trans hst.le, ht1⟩, he⟩
  simpa only [hf₁] using hp.existsUnique_nearArc_of_puncturedMedialPath hx hproper hf hf₀ hpath

/-- The contact segments lie in the closed support disk. -/
theorem medialSpokes_subset_closedBall (P : Set Plane) (x : Plane) :
    medialSpokes P x ⊆ closedBall x (clearance P x) := by
  intro z hz
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp hz
  exact (convex_closedBall _ _).segment_subset
    (mem_closedBall_self infDist_nonneg) (sphere_subset_closedBall ha.2) hza

/-- A domain point outside the open support disk avoids the spokes. -/
private theorem mem_spokeComplement_of_clearance_le_dist {P : Set Plane} (ho : IsOpen P)
    {x z : Plane} (hz : z ∈ P) (hd : clearance P x ≤ dist z x) :
    z ∈ P \ medialSpokes P x := by
  refine ⟨hz, fun hs => ?_⟩
  have hball := ball_clearance_subset_of_mem_medialSpokes ho hs
  have hproper : P ≠ univ := by
    obtain ⟨a, ha, _⟩ := mem_iUnion₂.mp hs
    intro h
    have hfront : a ∈ frontier P := ha.1
    simp [h] at hfront
  exact (mem_ball.mp (hball (mem_ball_self (clearance_pos ho hproper hz)))).not_ge hd

/-- First entry to a support circle from outside the disk occurs in the
component of the initial point in the slit domain. -/
theorem first_supportCircle_hit_in_spokeComponent {P : Set Plane} (ho : IsOpen P)
    {x : Plane} (hr : 0 < clearance P x) {f : ℝ → Plane} (hf : Continuous f)
    (hP : MapsTo f (Icc 0 1) P) (h₀ : clearance P x ≤ dist (f 0) x) (h₁ : f 1 = x) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      f t ∈ sphere x (clearance P x) \ medialContacts P x ∧
      f t ∈ connectedComponentIn (P \ medialSpokes P x) (f 0) ∧
      ∀ s ∈ Ico 0 t, clearance P x < dist (f s) x := by
  let r := clearance P x
  let d (t : ℝ) := dist (f t) x
  have hd : Continuous d := hf.dist continuous_const
  have hd₁ : d 1 = 0 := by simp [d, h₁]
  let T : Set ℝ := Icc 0 1 ∩ d ⁻¹' {r}
  have hT : IsCompact T := isCompact_Icc.inter_right (isClosed_singleton.preimage hd)
  have hne : T.Nonempty := by
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one hd.continuousOn
      (show r ∈ Icc (d 1) (d 0) from ⟨by rw [hd₁]; exact hr.le, h₀⟩)
    exact ⟨t, ht, he⟩
  obtain ⟨t, ht⟩ := hT.exists_isLeast hne
  have hbefore : ∀ s ∈ Ico 0 t, r < d s := by
    intro s hs
    by_contra! hle
    obtain ⟨v, hv, he⟩ := intermediate_value_Icc' hs.1 hd.continuousOn
      (show r ∈ Icc (d s) (d 0) from ⟨hle, h₀⟩)
    exact (hv.2.trans_lt hs.2).not_ge
      (ht.2 ⟨⟨hv.1, hv.2.trans (hs.2.le.trans ht.1.1.2)⟩, he⟩)
  have hsegment : f '' Icc 0 t ⊆ P \ medialSpokes P x := by
    rintro _ ⟨s, hs, rfl⟩
    apply mem_spokeComplement_of_clearance_le_dist ho (hP ⟨hs.1, hs.2.trans ht.1.1.2⟩)
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact (hbefore s ⟨hs.1, hlt⟩).le
    · exact heq.symm ▸ (show d t = r from ht.1.2).ge
  have htP := hP ht.1.1
  refine ⟨t, ht.1.1, ⟨mem_sphere.mpr ht.1.2, ?_⟩, ?_, hbefore⟩
  · intro h
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) h.1 htP
  · exact (isPreconnected_Icc.image f hf.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f (left_mem_Icc.mpr ht.1.1.1)) hsegment
      (mem_image_of_mem f (right_mem_Icc.mpr ht.1.1.1))


/-- For disjoint inscribed disks, every path in the polygon from the target
disk to the support center meets the selected near arc. The first hit on
the support circle already belongs to that arc. -/
theorem JordanPolygon.nearArc_separates_disjointMedialDisk {P : Set Plane}
    (hp : JordanPolygon P) {x y : Plane} (hx : x ∈ medialAxis P)
    (hproper : P ≠ univ) (hy : y ∈ medialAxis P \ {x})
    (hdis : Disjoint (ball x (clearance P x)) (ball y (clearance P y)))
    (z : overlappingMedialCenters P x)
    (hz : z.val ∈ connectedComponentIn (medialAxis P \ {x}) y)
    {f : ℝ → Plane} (hf : Continuous f) (hP : MapsTo f (Icc 0 1) P)
    (h₀ : f 0 ∈ ball y (clearance P y)) (h₁ : f 1 = x) :
    ∃ t ∈ Icc (0 : ℝ) 1, f t ∈ overlapNearArc hp.1 hproper hx z ∧
      ∀ s ∈ Ico 0 t, clearance P x < dist (f s) x := by
  let W := P \ medialSpokes P x
  let M := medialAxis P \ {x}
  have hMW : M ⊆ W := by
    intro w hw
    refine ⟨hw.1.1, fun h => hw.2 ?_⟩
    exact (medialAxis_ball_maximal hp.1 hproper hw.1
      (ball_clearance_subset_of_mem_medialSpokes hp.1 h) (ball_clearance_subset P x)).1.symm
  obtain ⟨p, hpS, he, hpW⟩ := hp.overlapNearArc_realized_in_spokeComponent hx hproper z
  have hdist {w : Plane} (hw : w ∈ ball y (clearance P y)) : clearance P x ≤ dist w x :=
    le_of_not_gt fun h => disjoint_left.mp hdis (mem_ball.mpr h) hw
  have hball : ball y (clearance P y) ⊆ W := fun _ hw =>
    mem_spokeComplement_of_clearance_le_dist hp.1 (ball_clearance_subset P y hw) (hdist hw)
  have hstart : f 0 ∈ connectedComponentIn W y :=
    (convex_ball _ _).isPreconnected.subset_connectedComponentIn
      (mem_ball_self (clearance_pos hp.1 hproper hy.1.1)) hball h₀
  obtain ⟨t, ht, htS, htW, hbefore⟩ := first_supportCircle_hit_in_spokeComponent hp.1
    (clearance_pos hp.1 hproper hx.1) hf hP (hdist h₀) h₁
  have hzW := connectedComponentIn_mono y hMW hz
  have htcomp : f t ∈ connectedComponentIn W p := by
    rw [← connectedComponentIn_eq hpW, ← connectedComponentIn_eq hzW,
      connectedComponentIn_eq hstart]
    exact htW
  exact ⟨t, ht, he.symm ▸ (hp.supportCircle_component_iff_spokeComplement hx hpS htS).mpr htcomp,
    hbefore⟩


/-- Bishop's near arc on the support circle at x in the direction of y. -/
def medialNearArc {P : Set Plane} (hp : JordanPolygon P) {x y : Plane}
    (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) : Set Plane :=
  Classical.choose (hp.existsUnique_nearArc_of_medialCenter hx hy hproper).exists

theorem medialNearArc_spec {P : Set Plane} (hp : JordanPolygon P) {x y : Plane}
    (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) :
    ∃ z : overlappingMedialCenters P x,
      z.val ∈ connectedComponentIn (medialAxis P \ {x}) y ∧
      overlapNearArc hp.1 hproper hx z = medialNearArc hp hx hy hproper :=
  Classical.choose_spec (hp.existsUnique_nearArc_of_medialCenter hx hy hproper).exists

theorem medialNearArc_eq_overlapNearArc {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (z : overlappingMedialCenters P x)
    (hz : z.val ∈ medialAxis P \ {x}) :
    medialNearArc hp hx hz hproper = overlapNearArc hp.1 hproper hx z :=
  (hp.existsUnique_nearArc_of_medialCenter hx hz hproper).unique
    (medialNearArc_spec hp hx hz hproper) ⟨z, mem_connectedComponentIn hz, rfl⟩

/-- Bishop's near arc is a gap of the support circle through which every
path from a disjoint target disk first enters the support disk. -/
theorem medialNearArc_first_hit_of_disjoint {P : Set Plane}
    (hp : JordanPolygon P) {x y : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdis : Disjoint (ball x (clearance P x)) (ball y (clearance P y)))
    {f : ℝ → Plane} (hf : Continuous f) (hP : MapsTo f (Icc 0 1) P)
    (h₀ : f 0 ∈ ball y (clearance P y)) (h₁ : f 1 = x) :
    ∃ t ∈ Icc (0 : ℝ) 1, f t ∈ medialNearArc hp hx hy hproper ∧
      ∀ s ∈ Ico 0 t, clearance P x < dist (f s) x := by
  obtain ⟨z, hz, he⟩ := medialNearArc_spec hp hx hy hproper
  rw [← he]
  exact hp.nearArc_separates_disjointMedialDisk hx hproper hy hdis z hz hf hP h₀ h₁


/-- Arbitrary target centers choose the same near arc exactly when they
belong to the same punctured medial component. -/
theorem medialNearArc_eq_iff_puncturedMedialComponent {P : Set Plane}
    (hp : JordanPolygon P) {x y₁ y₂ : Plane} (hx : x ∈ medialAxis P)
    (hy₁ : y₁ ∈ medialAxis P \ {x}) (hy₂ : y₂ ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) :
    medialNearArc hp hx hy₁ hproper = medialNearArc hp hx hy₂ hproper ↔
      y₂ ∈ connectedComponentIn (medialAxis P \ {x}) y₁ := by
  obtain ⟨z₁, hz₁, he₁⟩ := medialNearArc_spec hp hx hy₁ hproper
  obtain ⟨z₂, hz₂, he₂⟩ := medialNearArc_spec hp hx hy₂ hproper
  rw [← he₁, ← he₂, hp.overlapNearArc_eq_iff_puncturedMedialComponent hx hproper]
  constructor
  · intro h
    rw [connectedComponentIn_eq hz₁, connectedComponentIn_eq h, ← connectedComponentIn_eq hz₂]
    exact mem_connectedComponentIn hy₂
  · intro h
    rw [← connectedComponentIn_eq hz₁, connectedComponentIn_eq h]
    exact hz₂


/-- The far arc is the complement of the near arc on the support circle,
including the contacts that bound the near arc. -/
def medialFarArc {P : Set Plane} (hp : JordanPolygon P) {x y : Plane}
    (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) : Set Plane :=
  sphere x (clearance P x) \ medialNearArc hp hx hy hproper

theorem medialFarArc_compact_nonempty {P : Set Plane} (hp : JordanPolygon P) {x y : Plane}
    (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) :
    IsCompact (medialFarArc hp hx hy hproper) ∧ (medialFarArc hp hx hy hproper).Nonempty := by
  obtain ⟨z, _, he⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨p, hpS, hpC⟩, _⟩ := overlapNearArc_spec hp.1 hproper hx z
  unfold medialFarArc
  rw [← he, hpC]
  refine ⟨hp.isCompact_supportCircle_sdiff_component hx hproper hpS, ?_⟩
  obtain ⟨a, ha⟩ := medialContacts_nonempty hproper hx.1
  exact ⟨a, ha.2, fun h => (connectedComponentIn_subset _ _ h).2 ha⟩

/-- In fixed Möbius coordinates whose pole avoids the far arc, the angle
sine of the circle tangents attains its maximum on the far arc. -/
theorem exists_isMaxOn_bishopFarArcSine {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) {u q : ℂ} (hq : q ≠ u)
    (havoid : q ∉ Complex.orthonormalBasisOneI.repr.symm '' medialFarArc hp hx hy hproper) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ z ∈ medialFarArc hp hx hy hproper,
      IsMaxOn (fun w => bishopTangentSine u q (e w) (Complex.I * (e w - e x)))
        (medialFarArc hp hx hy hproper) z := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let F := medialFarArc hp hx hy hproper
  obtain ⟨hc, hne⟩ := medialFarArc_compact_nonempty hp hx hy hproper
  refine hc.exists_isMaxOn hne ?_
  have hdata : Continuous (fun w : Plane => (u, q, e w, Complex.I * (e w - e x))) :=
    continuous_const.prodMk (continuous_const.prodMk
      (e.continuous.prodMk (continuous_const.mul (e.continuous.sub continuous_const))))
  apply continuousOn_bishopTangentSine.comp hdata.continuousOn
  intro z hz
  refine ⟨hq, fun he => havoid ⟨z, hz, he⟩, mul_ne_zero Complex.I_ne_zero ?_⟩
  intro he
  have he' := e.injective (sub_eq_zero.mp he)
  have hd := mem_sphere.mp hz.1
  rw [he', dist_self] at hd
  exact (clearance_pos hp.1 hproper hx.1).ne' hd.symm


/-- If disjoint medial disks touch at a domain point, the common point
lies on the near arc of the support circle. -/
theorem mem_medialNearArc_of_disjoint_of_mem_closedBall {P : Set Plane}
    (hp : JordanPolygon P) {x y q : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdis : Disjoint (ball x (clearance P x)) (ball y (clearance P y)))
    (hqP : q ∈ P) (hqS : q ∈ sphere x (clearance P x))
    (hqD : q ∈ closedBall y (clearance P y)) : q ∈ medialNearArc hp hx hy hproper := by
  let W := P \ medialSpokes P x
  have hrad := clearance_pos hp.1 hproper hy.1.1
  have hseg : segment ℝ y q ⊆ W := by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hw : AffineMap.lineMap y q t ∈ ball y (clearance P y) := by
        rw [mem_ball, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1, dist_comm]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall.mp hqD) ht.1).trans_lt
          (mul_lt_of_lt_one_left hrad hlt)
      exact mem_spokeComplement_of_clearance_le_dist hp.1 (ball_clearance_subset P y hw)
        (le_of_not_gt (fun h => disjoint_left.mp hdis (mem_ball.mpr h) hw))
    · rw [AffineMap.lineMap_apply_one]
      exact mem_spokeComplement_of_clearance_le_dist hp.1 hqP (mem_sphere.mp hqS).ge
  have hqW : q ∈ connectedComponentIn W y :=
    (convex_segment _ _).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ _ _) hseg (right_mem_segment ℝ _ _)
  obtain ⟨z, hz, he⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨p, hpS, hpA, hpW⟩ := hp.overlapNearArc_realized_in_spokeComponent hx hproper z
  have hMW : medialAxis P \ {x} ⊆ W := by
    intro w hw
    refine ⟨hw.1.1, fun h => hw.2 ?_⟩
    exact (medialAxis_ball_maximal hp.1 hproper hw.1
      (ball_clearance_subset_of_mem_medialSpokes hp.1 h) (ball_clearance_subset P x)).1.symm
  have hzW := connectedComponentIn_mono y hMW hz
  have hqp : q ∈ connectedComponentIn W p := by
    rw [← connectedComponentIn_eq hpW, ← connectedComponentIn_eq hzW]
    exact hqW
  have hqS' : q ∈ sphere x (clearance P x) \ medialContacts P x :=
    ⟨hqS, fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) h.1 hqP⟩
  rw [← he, hpA]
  exact (hp.supportCircle_component_iff_spokeComplement hx hpS hqS').mpr hqp


/-- Any point of the support circle that is in the domain and in the
closed target disk belongs to the near arc, whether the open disks
overlap or are disjoint. -/
theorem mem_medialNearArc_of_mem_closedBall {P : Set Plane}
    (hp : JordanPolygon P) {x y q : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hqP : q ∈ P) (hqS : q ∈ sphere x (clearance P x))
    (hqD : q ∈ closedBall y (clearance P y)) : q ∈ medialNearArc hp hx hy hproper := by
  have hr := clearance_pos hp.1 hproper hx.1
  have hs := clearance_pos hp.1 hproper hy.1.1
  rcases lt_or_ge (dist x y) (clearance P x + clearance P y) with hxy | hxy
  · have hne : x ≠ y := fun h => hy.2 h.symm
    let z : overlappingMedialCenters P x := ⟨y, hy.1, hne, hxy⟩
    rw [medialNearArc_eq_overlapNearArc hp hx hproper z hy]
    obtain ⟨⟨p, hpS, he⟩, w, hwN, hwD⟩ := overlapNearArc_spec hp.1 hproper hx z
    rw [he] at hwN ⊢
    let A := sphere x (clearance P x) ∩ ball y (clearance P y)
    let S := sphere x (clearance P x) \ medialContacts P x
    obtain ⟨h₃, h₂⟩ := medialDisk_strict_radius_bounds hp.1 hproper hx hy.1 hne
    have hA : IsPreconnected A :=
      (isPathConnected_sphere_inter_ball hr hs hne hxy h₂ h₃).isConnected.isPreconnected
    have hcl : q ∈ closure A := by
      change q ∈ closure (sphere x (clearance P x) ∩ ball y (clearance P y))
      rw [closure_sphere_inter_ball hr hs hne hxy h₂ h₃]
      exact ⟨hqS, hqD⟩
    have hAS : A ⊆ S := by
      change A ⊆ sphere x (clearance P x) \ medialContacts P x
      rw [← sphere_inter_eq_sdiff_medialContacts hp.1 hr]
      exact inter_subset_inter_right _ (ball_clearance_subset P y)
    have hqS' : q ∈ S := by
      change q ∈ sphere x (clearance P x) \ medialContacts P x
      rw [← sphere_inter_eq_sdiff_medialContacts hp.1 hr]
      exact ⟨hqS, hqP⟩
    have hwA : w ∈ A := ⟨(connectedComponentIn_subset _ _ hwN).1, hwD⟩
    have hQA : IsPreconnected (insert q A) :=
      hA.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
    rw [connectedComponentIn_eq hwN]
    exact hQA.subset_connectedComponentIn (mem_insert_of_mem _ hwA)
      (insert_subset hqS' hAS) (mem_insert _ _)
  · exact mem_medialNearArc_of_disjoint_of_mem_closedBall hp hx hy hproper
      (ball_disjoint_ball hxy) hqP hqS hqD

end

end Mo510489

