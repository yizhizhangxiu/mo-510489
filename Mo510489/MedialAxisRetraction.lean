import Mo510489.MedialAxisClosed
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The canonical maximal extension of an inscribed disk

Disks extending the same centered disk have centers on the inward
ray determined by any contact. Along that ray they are nested.
-/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489

noncomputable section

private theorem containing_ball_radial_form {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {x c a : Plane} (hx : x ∈ P) (ha : a ∈ medialContacts P x)
    {R : ℝ} (hsub : ball x (clearance P x) ⊆ ball c R) (hP : ball c R ⊆ P) :
    ∃ t : ℝ, 0 ≤ t ∧ c = x + t • (x - a) ∧ R = (1 + t) * clearance P x := by
  let r := clearance P x
  have hr : 0 < r := clearance_pos ho hproper hx
  obtain ⟨hR, hvec⟩ := containing_ball_center_ray ho hproper hx ha hsub hP
  let t := ‖c - x‖ / r
  have hs : c - x = t • (x - a) := by
    apply smul_right_injective Plane hr.ne'
    change r • (c - x) = r • (t • (x - a))
    rw [smul_smul, mul_comm r t, show t * r = ‖c - x‖ from div_mul_cancel₀ _ hr.ne']
    exact hvec
  refine ⟨t, div_nonneg (norm_nonneg _) hr.le, ?_, ?_⟩
  · rw [← hs]; abel
  · change R = (1 + t) * r
    rw [hR, dist_eq_norm, add_mul, one_mul, show t * r = ‖c - x‖ from div_mul_cancel₀ _ hr.ne']
    ring

private theorem radial_ball_subset {x a : Plane} {r s t : ℝ}
    (har : ‖x - a‖ = r) (hst : s ≤ t) :
    ball (x + s • (x - a)) ((1 + s) * r) ⊆ ball (x + t • (x - a)) ((1 + t) * r) := by
  apply ball_subset_ball'
  rw [dist_comm, dist_eq_norm,
    show (x + t • (x - a)) - (x + s • (x - a)) = (t - s) • (x - a) by rw [sub_smul]; abel,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst), har]
  ring_nf
  exact le_rfl

/-- The maximal medial disk containing a given centered inscribed disk
has a unique center. -/
theorem existsUnique_medialDisk_extension_of_indexed_frontier {P : Set Plane}
    (ho : IsOpen P) (hproper : P ≠ univ) (hb : Bornology.IsBounded P)
    {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {x : Plane} (hx : x ∈ P) :
    ∃! c, c ∈ medialAxis P ∧ ball x (clearance P x) ⊆ ball c (clearance P c) := by
  obtain ⟨c, hc, hcx⟩ := exists_medialDisk_extension_of_indexed_frontier ho hproper hb hF hx
  obtain ⟨a, ha⟩ := medialContacts_nonempty hproper hx
  have har : ‖x - a‖ = clearance P x :=
    (dist_eq_norm x a).symm.trans ((dist_comm x a).trans (mem_sphere.mp ha.2))
  refine ⟨c, ⟨hc, hcx⟩, ?_⟩
  intro d hd
  obtain ⟨s, _, hcs, hrs⟩ := containing_ball_radial_form ho hproper hx ha hcx (ball_clearance_subset P c)
  obtain ⟨t, _, hdt, hrt⟩ := containing_ball_radial_form ho hproper hx ha hd.2 (ball_clearance_subset P d)
  rcases le_total s t with h | h
  · have hsub : ball c (clearance P c) ⊆ ball d (clearance P d) := by
      rw [hrs, hrt, hcs, hdt]
      exact radial_ball_subset har h
    exact (medialAxis_ball_maximal ho hproper hc hsub (ball_clearance_subset P d)).1
  · have hsub : ball d (clearance P d) ⊆ ball c (clearance P c) := by
      rw [hrs, hrt, hcs, hdt]
      exact radial_ball_subset har h
    exact (medialAxis_ball_maximal ho hproper hd.1 hsub (ball_clearance_subset P c)).1.symm

private theorem polygon_ne_univ {P : Set Plane} (hp : JordanPolygon P) : P ≠ univ := by
  obtain ⟨m, v, hm, _, hF, _, _⟩ := hp.exists_indexed_frontier
  intro h
  let i : Fin m := ⟨0, by omega⟩
  have hpt : v i.castSucc ∈ frontier P :=
    hF.symm ▸ mem_iUnion.mpr ⟨i, left_mem_segment ℝ (v i.castSucc) (v i.succ)⟩
  rw [h, frontier_univ] at hpt
  exact hpt

/-- The unique medial center containing the centered disk depends
continuously on the original point. -/
theorem JordanPolygon.exists_continuous_medialProjection {P : Set Plane} (hp : JordanPolygon P) :
    ∃ f : P → medialAxis P, Continuous f ∧
      ∀ x : P, ball x.val (clearance P x.val) ⊆ ball (f x).val (clearance P (f x).val) := by
  obtain ⟨_, _, _, _, hF, hne, _⟩ := hp.exists_indexed_frontier
  have hproper := polygon_ne_univ hp
  have huniq (x : P) :=
    existsUnique_medialDisk_extension_of_indexed_frontier hp.1 hproper hp.2.1 hF x.property
  let f (x : P) : medialAxis P :=
    ⟨(huniq x).exists.choose, (huniq x).exists.choose_spec.1⟩
  have hsub (x : P) : ball x.val (clearance P x.val) ⊆
      ball (f x).val (clearance P (f x).val) := (huniq x).exists.choose_spec.2
  let A := closure P
  let g (x : P) : A := ⟨(f x).val, subset_closure (f x).property.1⟩
  let G : Set (P × A) := {z | z.2 = g z.1}
  have hGc : IsClosed G := by
    let T : Set (P × A) := {z | z.2.val ∈ closure (medialAxis P)} ∩
      {z | dist z.1.val z.2.val + clearance P z.1.val ≤ clearance P z.2.val}
    have hT : IsClosed T := by
      apply IsClosed.inter
      · exact isClosed_closure.preimage (continuous_subtype_val.comp continuous_snd)
      · have h₁ : Continuous (fun z : P × A => z.1.val) := continuous_subtype_val.comp continuous_fst
        have h₂ : Continuous (fun z : P × A => z.2.val) := continuous_subtype_val.comp continuous_snd
        have hclear : Continuous (clearance P) := continuous_infDist_pt Pᶜ
        exact isClosed_le ((h₁.dist h₂).add (hclear.comp h₁)) (hclear.comp h₂)
    have heq : G = T := by
      ext z
      change z.2 = g z.1 ↔ z.2.val ∈ closure (medialAxis P) ∧
        dist z.1.val z.2.val + clearance P z.1.val ≤ clearance P z.2.val
      have hr : 0 < clearance P z.1.val := clearance_pos hp.1 hproper z.1.property
      constructor
      · intro he
        rw [he]
        exact ⟨subset_closure (f z.1).property, dist_add_le_of_ball_subset hr (hsub z.1)⟩
      · rintro ⟨hzcl, hzle⟩
        have hzpos : 0 < clearance P z.2.val :=
          hr.trans_le ((le_add_of_nonneg_left dist_nonneg).trans hzle)
        have hzP : z.2.val ∈ P := ball_clearance_subset P _ (mem_ball_self hzpos)
        have hzaxis := medialAxis_mem_of_mem_closure_of_indexed_frontier hp.1 hproper hF hne hzP hzcl
        apply Subtype.ext
        exact (huniq z.1).unique
          ⟨hzaxis, ball_subset_ball' (by simpa only [add_comm] using hzle)⟩
          (huniq z.1).exists.choose_spec
    exact heq ▸ hT
  have : CompactSpace A := isCompact_iff_compactSpace.mp hp.2.1.isCompact_closure
  have hg : Continuous g := by
    rw [continuous_iff_isClosed]
    intro S hS
    have hpre : g ⁻¹' S = Prod.fst '' (G ∩ Prod.snd ⁻¹' S) := by
      ext x
      constructor
      · intro hx
        exact ⟨(x, g x), ⟨rfl, hx⟩, rfl⟩
      · rintro ⟨⟨y, z⟩, ⟨hz, hzs⟩, rfl⟩
        change z = g y at hz
        exact hz ▸ hzs
    rw [hpre]
    exact isClosedMap_fst_of_compactSpace _ (hGc.inter (hS.preimage continuous_snd))
  exact ⟨f, (continuous_subtype_val.comp hg).subtype_mk (fun x => (f x).property), hsub⟩

/-- Straight interpolation inside the containing disk realizes a homotopy
equivalence from a Jordan polygon to its medial axis. It fixes medial
centers throughout the homotopy. -/
noncomputable def JordanPolygon.medialAxisHomotopyEquiv {P : Set Plane} (hp : JordanPolygon P) :
    ContinuousMap.HomotopyEquiv P (medialAxis P) := by
  let f := hp.exists_continuous_medialProjection.choose
  have hf := hp.exists_continuous_medialProjection.choose_spec
  let g (x : medialAxis P) : P := ⟨x.val, x.property.1⟩
  have hproper := polygon_ne_univ hp
  have hfix (x : medialAxis P) : f (g x) = x := by
    apply Subtype.ext
    exact (medialAxis_ball_maximal hp.1 hproper x.property (hf.2 (g x))
      (ball_clearance_subset P (f (g x)).val)).1
  let H (z : unitInterval × P) : Plane := AffineMap.lineMap (f z.2).val z.2.val z.1.val
  have hH : Continuous H := by
    have hc : Continuous fun z : unitInterval × P => (f z.2).val :=
      continuous_subtype_val.comp (hf.1.comp continuous_snd)
    unfold H
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hHP (z : unitInterval × P) : H z ∈ P := by
    have hr : 0 < clearance P z.2.val := clearance_pos hp.1 hproper z.2.property
    have hbig := dist_add_le_of_ball_subset hr (hf.2 z.2)
    have hpos : 0 < clearance P (f z.2).val := hr.trans_le
      ((le_add_of_nonneg_left dist_nonneg).trans hbig)
    apply ball_clearance_subset P (f z.2).val
    apply (convex_ball _ _).segment_subset (mem_ball_self hpos) (hf.2 z.2 (mem_ball_self hr))
    exact lineMap_mem_segment ℝ _ _ z.1.property
  refine {
    toFun := ⟨f, hf.1⟩
    invFun := ⟨g, continuous_subtype_val.subtype_mk _⟩
    left_inv := ⟨{
      toFun := fun z => ⟨H z, hHP z⟩
      continuous_toFun := hH.subtype_mk hHP
      map_zero_left := fun x => Subtype.ext (AffineMap.lineMap_apply_zero _ _)
      map_one_left := fun x => Subtype.ext (AffineMap.lineMap_apply_one _ _) }⟩
    right_inv := ?_ }
  have heq : (⟨f, hf.1⟩ : C(P, medialAxis P)).comp ⟨g, continuous_subtype_val.subtype_mk _⟩ =
      ContinuousMap.id (medialAxis P) := ContinuousMap.ext hfix
  exact heq.symm ▸ ContinuousMap.Homotopic.refl _

/-- The medial axis inherits simple connectedness from the original
polygon. -/
theorem JordanPolygon.isSimplyConnected_medialAxis {P : Set Plane} (hp : JordanPolygon P) :
    _root_.IsSimplyConnected (medialAxis P) :=
  hp.medialAxisHomotopyEquiv.simplyConnectedSpace_iff.mp (simplyConnected_of_registered hp.2.2.1)

end

end Mo510489
