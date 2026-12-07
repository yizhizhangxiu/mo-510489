import Mo510489.BishopActivePole
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Maps.Proper.Basic

/-! # Stability of the root-facing near arc as a support center moves -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 (Plane)

noncomputable section


/-- Contacts on the same fixed edge move by at most the displacement of
the medial centers. This also applies at the clamping transition. -/
theorem dist_medialContacts_le_of_same_edge {P : Set Plane} (ho : IsOpen P)
    {x y a b p q : Plane} (hp : p ∈ medialContacts P x) (hq : q ∈ medialContacts P y)
    (hedge : segment ℝ a b ⊆ frontier P)
    (hpe : p ∈ segment ℝ a b) (hqe : q ∈ segment ℝ a b) :
    dist p q ≤ dist x y := by
  rw [medialContact_eq_closestOnEdge ho hp hedge hpe,
    medialContact_eq_closestOnEdge ho hq hedge hqe]
  simpa using (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_closestOnEdge a b) x y)

private theorem JordanPolygon.puncturedMedial_subset_spokeComplement {P : Set Plane}
    (hp : JordanPolygon P) (hproper : P ≠ univ) (x : Plane) :
    medialAxis P \ {x} ⊆ P \ medialSpokes P x := by
  intro w hw
  refine ⟨hw.1.1, fun h => hw.2 ?_⟩
  exact (medialAxis_ball_maximal hp.1 hproper hw.1
    (ball_clearance_subset_of_mem_medialSpokes hp.1 h) (ball_clearance_subset P x)).1.symm

/-- A point on the contact-free support circle is on the root-facing near
arc exactly when it is connected to the root in the slit polygon. -/
theorem JordanPolygon.mem_medialNearArc_iff_spokeComponent {P : Set Plane}
    (hp : JordanPolygon P) {x y q : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hq : q ∈ sphere x (clearance P x) \ medialContacts P x) :
    q ∈ medialNearArc hp hx hy hproper ↔
      q ∈ connectedComponentIn (P \ medialSpokes P x) y := by
  obtain ⟨z, hz, he⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨p, hpS, hep, hpW⟩ := hp.overlapNearArc_realized_in_spokeComponent hx hproper z
  have hzW := connectedComponentIn_mono y (hp.puncturedMedial_subset_spokeComplement hproper x) hz
  rw [← he, hep, hp.supportCircle_component_iff_spokeComplement hx hpS hq,
    ← connectedComponentIn_eq hpW, ← connectedComponentIn_eq hzW]

/-- Nearby medial contacts stay close to some contact of the original
disk. This does not require the number of contacts to stay constant. -/
theorem JordanPolygon.exists_medialContacts_subset_neighborhood {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃y a : Plane⦄, dist y x < δ → a ∈ medialContacts P y →
      ∃ b ∈ medialContacts P x, dist a b < ε := by
  let V := ⋃ b ∈ medialContacts P x, ball b ε
  have hV : IsOpen V := isOpen_biUnion (fun _ _ => isOpen_ball)
  let F := frontier P \ V
  have hF : IsCompact F := hp.2.1.isCompact_closure.of_isClosed_subset
    (isClosed_frontier.sdiff hV) (sdiff_subset.trans frontier_subset_closure)
  have hgap {a : Plane} (ha : a ∈ F) : clearance P x < dist a x := by
    have hna : a ∉ P := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) ha.1 h
    have hle : clearance P x ≤ dist a x := by rw [dist_comm]; exact infDist_le_dist_of_mem hna
    refine lt_of_le_of_ne hle fun he => ha.2 ?_
    exact mem_iUnion₂.mpr ⟨a, ⟨ha.1, mem_sphere.mpr he.symm⟩, mem_ball_self hε⟩
  rcases eq_empty_or_nonempty F with hzero | hne
  · refine ⟨1, zero_lt_one, fun y a _ ha => ?_⟩
    have haV : a ∈ V := by
      by_contra h
      have hf : a ∈ F := ⟨ha.1, h⟩
      simp [hzero] at hf
    obtain ⟨b, hb, hab⟩ := mem_iUnion₂.mp haV
    exact ⟨b, hb, mem_ball.mp hab⟩
  · obtain ⟨a₀, ha₀, hmin⟩ := hF.exists_isMinOn hne
      (continuous_id.dist continuous_const).continuousOn
    let δ := (dist a₀ x - clearance P x) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr (hgap ha₀))
    refine ⟨δ, hδ, fun y a hdist ha => ?_⟩
    have haV : a ∈ V := by
      by_contra h
      have hlow : dist a₀ x ≤ dist a x := hmin ⟨ha.1, h⟩
      have htri := dist_triangle a y x
      rw [mem_sphere.mp ha.2] at htri
      have hclear : clearance P y ≤ clearance P x + dist y x := infDist_le_infDist_add_dist
      dsimp [δ] at hdist
      linarith
    obtain ⟨b, hb, hab⟩ := mem_iUnion₂.mp haV
    exact ⟨b, hb, mem_ball.mp hab⟩

private theorem JordanPolygon.isClosed_medialSpokes {P : Set Plane} (hp : JordanPolygon P)
    (x : Plane) : IsClosed (medialSpokes P x) := by
  obtain ⟨k, v, _, _, hF, _, _⟩ := hp.exists_indexed_frontier
  have hfin := (medialContacts_finite_of_indexed_frontier hp.1 hF x).1
  apply (hfin.isCompact_biUnion fun b _ => ?_).isClosed
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image (lipschitzWith_lineMap (𝕜 := ℝ) x b).continuous

private theorem dist_edge_lineMap_le {a b c d : Plane} {t ε : ℝ} (ht : t ∈ Icc 0 1)
    (hac : dist a c ≤ ε) (hbd : dist b d ≤ ε) :
    dist (AffineMap.lineMap a b t) (AffineMap.lineMap c d t) ≤ ε := by
  rw [dist_eq_norm] at hac hbd ⊢
  simp only [AffineMap.lineMap_apply_module]
  rw [show (1 - t) • a + t • b - ((1 - t) • c + t • d) =
      (1 - t) • (a - c) + t • (b - d) by simp [smul_sub]; abel]
  calc
    _ ≤ ‖(1 - t) • (a - c)‖ + ‖t • (b - d)‖ := norm_add_le _ _
    _ ≤ (1 - t) * ε + t * ε := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
      exact add_le_add (mul_le_mul_of_nonneg_left hac (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hbd ht.1)
    _ = _ := by ring

/-- Membership in the root-facing near arc persists under small changes
of both the support center and the observed point of its circle. -/
theorem JordanPolygon.exists_neighborhood_mem_medialNearArc {P : Set Plane}
    (hp : JordanPolygon P) {x y q : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hq : q ∈ medialNearArc hp hx hy hproper) :
    ∃ δ > 0, ∀ ⦃x' q' : Plane⦄ (hx' : x' ∈ medialAxis P)
      (hy' : y ∈ medialAxis P \ {x'}), dist x' x < δ → dist q' q < δ →
      q' ∈ sphere x' (clearance P x') → q' ∈ medialNearArc hp hx' hy' hproper := by
  let W := P \ medialSpokes P x
  let C := connectedComponentIn W y
  have hWo : IsOpen W := hp.1.sdiff (hp.isClosed_medialSpokes x)
  obtain ⟨z, _, he⟩ := medialNearArc_spec hp hx hy hproper
  have hqS : q ∈ sphere x (clearance P x) \ medialContacts P x := by
    obtain ⟨⟨p, _, hpN⟩, _⟩ := overlapNearArc_spec hp.1 hproper hx z
    exact connectedComponentIn_subset _ _ (hpN ▸ he.symm ▸ hq)
  have hqC : q ∈ C := (hp.mem_medialNearArc_iff_spokeComponent hx hy hproper hqS).mp hq
  have hyC : y ∈ C := mem_connectedComponentIn
    (hp.puncturedMedial_subset_spokeComplement hproper x hy)
  have hCc : IsConnected C := isConnected_connectedComponentIn_iff.mpr
    (hp.puncturedMedial_subset_spokeComplement hproper x hy)
  have hCp := (hWo.connectedComponentIn.isConnected_iff_isPathConnected).mp hCc
  have hpath := hCp.joinedIn y hyC q hqC
  let γ : Path y q := hpath.somePath
  let K := range (fun t : unitInterval => γ t)
  have hK : IsCompact K := isCompact_range γ.continuous
  have hKW : K ⊆ W := by
    rintro v ⟨t, ht⟩
    change γ t = v at ht
    rw [← ht]
    exact connectedComponentIn_subset _ _ (hpath.somePath_mem t)
  have hqK : q ∈ K := ⟨1, γ.target⟩
  have hyK : y ∈ K := ⟨0, γ.source⟩
  have hWproper : W ≠ univ := fun he => hproper (univ_subset_iff.mp (he ▸ sdiff_subset))
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn ⟨q, hqK⟩
    (continuous_infDist_pt Wᶜ).continuousOn
  let ε := clearance W w / 3
  have hε : 0 < ε := div_pos (clearance_pos hWo hWproper (hKW hw)) (by norm_num)
  have hsafe {v k : Plane} (hk : k ∈ K) (hv : dist v k ≤ 2 * ε) : v ∈ W := by
    apply ball_clearance_subset W k
    have hlo : clearance W w ≤ clearance W k := hmin hk
    exact mem_ball.mpr (hv.trans_lt (by dsimp [ε] at *; linarith))
  obtain ⟨η, hη, hcontacts⟩ := hp.exists_medialContacts_subset_neighborhood (x := x) hε
  let δ := min ε η
  refine ⟨δ, lt_min hε hη, fun x' q' hx' hy' hx'd hq'd hq'S => ?_⟩
  let W' := P \ medialSpokes P x'
  let B := segment ℝ q q'
  have hB : B ⊆ closedBall q ε := (convex_closedBall _ _).segment_subset
    (mem_closedBall_self hε.le) (mem_closedBall.mpr (hq'd.le.trans (min_le_left _ _)))
  have hnew : K ∪ B ⊆ W' := by
    intro v hv
    have hclose : ∃ k ∈ K, dist v k ≤ ε := by
      rcases hv with hv | hv
      · exact ⟨v, hv, by simpa using hε.le⟩
      · exact ⟨q, hqK, mem_closedBall.mp (hB hv)⟩
    obtain ⟨k, hk, hvk⟩ := hclose
    refine ⟨(hsafe hk (by linarith)).1, fun hs => ?_⟩
    obtain ⟨a', ha', hseg⟩ := mem_iUnion₂.mp hs
    obtain ⟨a, ha, haa⟩ := hcontacts (hx'd.trans_le (min_le_right _ _)) ha'
    rw [segment_eq_image_lineMap] at hseg
    obtain ⟨t, ht, rfl⟩ := hseg
    have hd := dist_edge_lineMap_le ht (hx'd.le.trans (min_le_left _ _)) haa.le
    have hold : AffineMap.lineMap x a t ∈ W := hsafe hk (by
      have := (dist_triangle (AffineMap.lineMap x a t) (AffineMap.lineMap x' a' t) k)
      rw [dist_comm (AffineMap.lineMap x a t) (AffineMap.lineMap x' a' t)] at this
      linarith)
    exact hold.2 (mem_iUnion₂.mpr ⟨a, ha, lineMap_mem_segment ℝ x a ht⟩)
  have hKpre : IsPreconnected K := isPreconnected_range γ.continuous
  have hpre : IsPreconnected (K ∪ B) := hKpre.union q hqK
    (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected
  have hcomp := hpre.subset_connectedComponentIn (Or.inl hyK) hnew
    (Or.inr (right_mem_segment ℝ q q'))
  have hq'P : q' ∈ P := (hnew (Or.inr (right_mem_segment ℝ q q'))).1
  have hq'C : q' ∈ sphere x' (clearance P x') \ medialContacts P x' :=
    ⟨hq'S, fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) h.1 hq'P⟩
  exact (hp.mem_medialNearArc_iff_spokeComponent hx' hy' hproper hq'C).mpr hcomp


/-- The far arc at a moving center, with the root held fixed. -/
def rootMedialFarArc {P : Set Plane} (hp : JordanPolygon P) {y : Plane}
    (hy : y ∈ medialAxis P) (hproper : P ≠ univ) (x : ↥(medialAxis P \ {y})) : Set Plane :=
  medialFarArc hp x.property.1 ⟨hy, fun h => x.property.2 h.symm⟩ hproper

/-- A limit of points of moving far arcs belongs to the limiting far
arc, even across a change in the active contact set. -/
theorem isClosed_graph_rootMedialFarArc {P : Set Plane} (hp : JordanPolygon P)
    {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ) :
    IsClosed {p : ↥(medialAxis P \ {y}) × Plane |
      p.2 ∈ rootMedialFarArc hp hy hproper p.1} := by
  let X := medialAxis P \ {y}
  let G : Set (X × Plane) := {p | p.2 ∈ rootMedialFarArc hp hy hproper p.1}
  change IsClosed G
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro p hpG
  by_cases hs : p.2 ∈ sphere p.1.val (clearance P p.1.val)
  · have hr : y ∈ medialAxis P \ {p.1.val} := ⟨hy, fun h => p.1.property.2 h.symm⟩
    have hN : p.2 ∈ medialNearArc hp p.1.property.1 hr hproper := by
      by_contra h
      exact hpG ⟨hs, h⟩
    obtain ⟨δ, hδ, hstable⟩ := hp.exists_neighborhood_mem_medialNearArc
      p.1.property.1 hr hproper hN
    apply Metric.mem_nhds_iff.mpr
    refine ⟨δ, hδ, fun w hw hwG => ?_⟩
    have hd : max (dist w.1 p.1) (dist w.2 p.2) < δ := mem_ball.mp hw
    have hw1 : dist w.1.val p.1.val < δ := (le_max_left _ _).trans_lt hd
    have hw2 : dist w.2 p.2 < δ := (le_max_right _ _).trans_lt hd
    exact hwG.2 (hstable w.1.property.1 ⟨hy, fun h => w.1.property.2 h.symm⟩
      hw1 hw2 hwG.1)
  · let V : Set (X × Plane) := {w | dist w.2 w.1.val ≠ clearance P w.1.val}
    have hV : IsOpen V := (isClosed_eq
      (continuous_snd.dist (continuous_subtype_val.comp continuous_fst))
      ((continuous_infDist_pt Pᶜ).comp (continuous_subtype_val.comp continuous_fst))).isOpen_compl
    exact Filter.mem_of_superset (hV.mem_nhds hs) fun w hw hwG => hw (mem_sphere.mp hwG.1)


/-- For a fixed root and a pole avoiding the active far arcs, the
maximum angle sine is upper semicontinuous in the center. In particular,
a change of contacts cannot create an upward jump after a branch point. -/
theorem isClosed_superlevel_rootFarArcSineMax {P : Set Plane} (hp : JordanPolygon P)
    {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ) {q : ℂ}
    (hq : q ≠ Complex.orthonormalBasisOneI.repr.symm y)
    (T : Set ↥(medialAxis P \ {y}))
    (havoid : ∀ t : T, q ∉ Complex.orthonormalBasisOneI.repr.symm ''
      rootMedialFarArc hp hy hproper t.val) (κ : ℝ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let g (t : T) (w : Plane) := bishopTangentSine (e y) q (e w)
      (Complex.I * (e w - e t.val.val))
    IsClosed {t : T | κ ≤ sSup (g t '' rootMedialFarArc hp hy hproper t.val)} := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let Z := closure P
  let X := ↥(medialAxis P \ {y})
  let g (t : T) (w : Plane) := bishopTangentSine (e y) q (e w)
    (Complex.I * (e w - e t.val.val))
  let G : Set (T × Z) := {p | p.2.val ∈ rootMedialFarArc hp hy hproper p.1.val}
  let H : Set (T × Z) := G ∩ (fun p => g p.1 p.2.val) ⁻¹' Ici κ
  have hG : IsClosed G := by
    change IsClosed ((fun p : T × Z => (p.1.val, p.2.val)) ⁻¹'
      {p : X × Plane | p.2 ∈ rootMedialFarArc hp hy hproper p.1})
    exact (isClosed_graph_rootMedialFarArc hp hy hproper).preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hGsub (t : T) {w : Plane} (hw : w ∈ rootMedialFarArc hp hy hproper t.val) : w ∈ Z := by
    have hr := clearance_pos hp.1 hproper t.val.property.1.1
    apply closure_mono (ball_clearance_subset P t.val.val)
    rw [closure_ball _ hr.ne']
    exact sphere_subset_closedBall hw.1
  have hz : Continuous (fun p : T × Z => e p.2.val) :=
    e.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous (fun p : T × Z => e p.1.val.val) :=
    e.continuous.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
  have hdata : Continuous (fun p : T × Z => (e y, q, e p.2.val,
      Complex.I * (e p.2.val - e p.1.val.val))) :=
    continuous_const.prodMk (continuous_const.prodMk
      (hz.prodMk (continuous_const.mul (hz.sub ht))))
  have hg : ContinuousOn (fun p : T × Z => g p.1 p.2.val) G := by
    apply continuousOn_bishopTangentSine.comp hdata.continuousOn
    intro p hpG
    refine ⟨hq, fun h => havoid p.1 ⟨p.2.val, hpG, h⟩, mul_ne_zero Complex.I_ne_zero ?_⟩
    intro h
    have he := e.injective (sub_eq_zero.mp h)
    have hd := mem_sphere.mp hpG.1
    rw [he, dist_self] at hd
    exact (clearance_pos hp.1 hproper p.1.val.property.1.1).ne' hd.symm
  have hH : IsClosed H := hg.preimage_isClosed_of_isClosed hG isClosed_Ici
  let := isCompact_iff_compactSpace.mp hp.2.1.isCompact_closure
  have hclosed : IsClosed (Prod.fst '' H) := isClosedMap_fst_of_compactSpace H hH
  change IsClosed {t : T | κ ≤ sSup (g t '' rootMedialFarArc hp hy hproper t.val)}
  convert hclosed using 1
  ext t
  let ht := t.val.property.1
  have hy' : y ∈ medialAxis P \ {t.val.val} := ⟨hy, fun h => t.val.property.2 h.symm⟩
  obtain ⟨w, hw, hmax⟩ := exists_isMaxOn_bishopFarArcSine hp ht hy' hproper hq (havoid t)
  have hwF : w ∈ rootMedialFarArc hp hy hproper t.val := hw
  have hgreat : IsGreatest (g t '' rootMedialFarArc hp hy hproper t.val) (g t w) := by
    refine ⟨mem_image_of_mem _ hwF, ?_⟩
    rintro _ ⟨w', hw', rfl⟩
    exact hmax hw'
  change κ ≤ sSup (g t '' rootMedialFarArc hp hy hproper t.val) ↔ t ∈ Prod.fst '' H
  rw [hgreat.csSup_eq]
  constructor
  · intro h
    exact ⟨(t, ⟨w, hGsub t hwF⟩), ⟨hwF, h⟩, rfl⟩
  · rintro ⟨⟨_, w'⟩, ⟨hw', hk⟩, rfl⟩
    exact hk.trans (hmax hw')


/-- The upper-semicontinuity statement applies to the full active branch
with any interior pole outside the near arc of that branch. -/
theorem JordanPolygon.isClosed_superlevel_bishopAngle_on_medialComponent {P : Set Plane}
    (hp : JordanPolygon P) {y x q : Plane} (hy : y ∈ medialAxis P)
    (hx : x ∈ medialAxis P \ {y}) (hproper : P ≠ univ)
    (hqS : q ∈ sphere y (clearance P y)) (hqP : q ∈ P)
    (hqN : q ∉ medialNearArc hp hy hx hproper) (κ : ℝ) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let T : Set ↥(medialAxis P \ {y}) :=
      {t | t.val ∈ connectedComponentIn (medialAxis P \ {y}) x}
    let g (t : T) (w : Plane) := bishopTangentSine (e y) (e q) (e w)
      (Complex.I * (e w - e t.val.val))
    IsClosed {t : T | κ ≤ sSup (g t '' rootMedialFarArc hp hy hproper t.val)} := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let T : Set ↥(medialAxis P \ {y}) :=
    {t | t.val ∈ connectedComponentIn (medialAxis P \ {y}) x}
  have hqne : e q ≠ e y := by
    intro h
    have hd := mem_sphere.mp hqS
    rw [e.injective h, dist_self] at hd
    exact (clearance_pos hp.1 hproper hy.1).ne' hd.symm
  apply isClosed_superlevel_rootFarArcSineMax hp hy hproper hqne T _ κ
  rintro t ⟨w, hw, he⟩
  have h := hp.pole_avoids_closedDisks_in_medialComponent hy hx hproper hqS hqP hqN
    t.property
  exact h (e.injective he ▸ sphere_subset_closedBall hw.1)

end

end Mo510489
