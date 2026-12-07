import Mo510489.MedialAxisNearArc
import Mo510489.MedialAxisRetraction
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! # Projecting the gaps of a support circle to the medial axis -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489

noncomputable section

/-- The medial projection of an interior point on the support circle
belongs to an overlapping disk, and the near arc is precisely the
component containing that point. -/
theorem JordanPolygon.exists_nearArc_projection {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) :
    let S := sphere x (clearance P x) \ medialContacts P x
    ∃ (hproper : P ≠ univ) (f : S → overlappingMedialCenters P x),
      Continuous f ∧ (∀ z : S,
        z.val ∈ ball (f z).val (clearance P (f z).val) ∧
        overlapNearArc hp.1 hproper hx (f z) = connectedComponentIn S z.val) ∧
      ∀ (y : overlappingMedialCenters P x) (z : S), z.val ∈ ball y.val (clearance P y.val) →
        Joined y (f z) := by
  dsimp only
  let S := sphere x (clearance P x) \ medialContacts P x
  have hproper : P ≠ univ := fun h => hp.2.1.isCompact_closure.ne_univ (by rw [h, closure_univ])
  have hr := clearance_pos hp.1 hproper hx.1
  have hSP : S ⊆ P := by
    intro z hz
    change z ∈ sphere x (clearance P x) \ medialContacts P x at hz
    rw [← sphere_inter_eq_sdiff_medialContacts hp.1 hr] at hz
    exact hz.2
  obtain ⟨g, hg, hcontain⟩ := hp.exists_continuous_medialProjection
  let f (z : S) : medialAxis P := g ⟨z.val, hSP z.property⟩
  have hf : Continuous f :=
    hg.comp (continuous_subtype_val.subtype_mk (fun z : S => hSP z.property))
  have hball (z : S) : z.val ∈ ball (f z).val (clearance P (f z).val) :=
    hcontain ⟨z.val, hSP z.property⟩ (mem_ball_self (clearance_pos hp.1 hproper (hSP z.property)))
  have hmem {y : Plane} (hy : y ∈ medialAxis P) (z : S)
      (hz : z.val ∈ ball y (clearance P y)) : y ∈ overlappingMedialCenters P x := by
    have hzx : dist x z.val = clearance P x :=
      (dist_comm _ _).trans (mem_sphere.mp z.property.1)
    refine ⟨hy, ?_, ?_⟩
    · intro he
      have h := mem_ball.mp (he.symm ▸ hz)
      exact h.not_ge (mem_sphere.mp z.property.1).ge
    · have h := dist_triangle x z.val y
      rw [hzx] at h
      exact h.trans_lt (add_lt_add_right (mem_ball.mp hz) _)
  let F (z : S) : overlappingMedialCenters P x := ⟨(f z).val, hmem (f z).property z (hball z)⟩
  refine ⟨hproper, F, (continuous_subtype_val.comp hf).subtype_mk _, ?_, ?_⟩
  · intro z
    refine ⟨hball z, ?_⟩
    have hy := (F z).property
    have huniq := existsUnique_nearArc_of_medialDisks_overlap hp.1 hproper hx hy.1 hy.2.1 hy.2.2
    exact huniq.unique (overlapNearArc_spec hp.1 hproper hx (F z))
      ⟨⟨z.val, z.property, rfl⟩, ⟨z.val, mem_connectedComponentIn z.property, hball z⟩⟩
  · intro y z hz
    let l : ℝ → Plane := AffineMap.lineMap y.val z.val
    have hd₀ (t : unitInterval) : dist (l t) y.val = t.val * dist y.val z.val := by
      change dist (AffineMap.lineMap y.val z.val (t.val : ℝ)) y.val = _
      rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    have hd₁ (t : unitInterval) : dist (l t) z.val = (1 - t.val) * dist y.val z.val := by
      change dist (AffineMap.lineMap y.val z.val (t.val : ℝ)) z.val = _
      rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    have hdist : dist y.val z.val < clearance P y.val := by rw [dist_comm]; exact mem_ball.mp hz
    have hin (t : unitInterval) : l t ∈ P := by
      apply ball_clearance_subset P y.val
      rw [mem_ball, hd₀]
      exact (mul_le_of_le_one_left dist_nonneg t.property.2).trans_lt hdist
    let p (t : unitInterval) : P := ⟨l t, hin t⟩
    have hc : Continuous p := ((lipschitzWith_lineMap (𝕜 := ℝ) y.val z.val).continuous.comp
      continuous_subtype_val).subtype_mk hin
    have hreach (t : unitInterval) : z.val ∈ ball (g (p t)).val (clearance P (g (p t)).val) := by
      apply hcontain (p t)
      have hd : clearance P y.val ≤ clearance P (l t) + dist y.val (l t) := infDist_le_infDist_add_dist
      rw [dist_comm y.val (l t), hd₀] at hd
      change dist z.val (l t) < clearance P (l t)
      rw [dist_comm, hd₁]
      linarith
    let path (t : unitInterval) : overlappingMedialCenters P x :=
      ⟨(g (p t)).val, hmem (g (p t)).property z (hreach t)⟩
    have hpath : Continuous path := (continuous_subtype_val.comp (hg.comp hc)).subtype_mk _
    refine ⟨⟨⟨path, hpath⟩, ?_, ?_⟩⟩
    · have hp₀ : p 0 = ⟨y.val, y.property.1.1⟩ := by apply Subtype.ext; simp [p, l]
      apply Subtype.ext
      change (g (p 0)).val = y.val
      have hg₀ := hcontain (p 0)
      rw [hp₀] at hg₀
      exact (medialAxis_ball_maximal hp.1 hproper y.property.1 hg₀ (ball_clearance_subset P _)).1
        |> (hp₀.symm ▸ ·)
    · have hp₁ : p 1 = ⟨z.val, hSP z.property⟩ := by apply Subtype.ext; simp [p, l]
      apply Subtype.ext
      change (g (p 1)).val = (g ⟨z.val, hSP z.property⟩).val
      rw [hp₁]

/-- Every component of the contact-free part of the support circle is the
near arc of some overlapping disk. -/
theorem JordanPolygon.connectedComponentIn_supportCircle_realized {P : Set Plane}
    (hp : JordanPolygon P) {x z : Plane} (hx : x ∈ medialAxis P)
    (hz : z ∈ sphere x (clearance P x) \ medialContacts P x) :
    ∃ (hproper : P ≠ univ) (y : overlappingMedialCenters P x),
      overlapNearArc hp.1 hproper hx y =
        connectedComponentIn (sphere x (clearance P x) \ medialContacts P x) z := by
  obtain ⟨hproper, f, _, hf, _⟩ := hp.exists_nearArc_projection hx
  exact ⟨hproper, f ⟨z, hz⟩, (hf ⟨z, hz⟩).2⟩

/-- The near arcs classify the connected components of the set of medial
centers whose disks overlap the given support disk. -/
theorem JordanPolygon.overlapNearArc_eq_iff_connectedComponent {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ medialAxis P) :
    ∃ hproper : P ≠ univ, ∀ y₁ y₂ : overlappingMedialCenters P x,
      overlapNearArc hp.1 hproper hx y₁ = overlapNearArc hp.1 hproper hx y₂ ↔
        connectedComponent y₁ = connectedComponent y₂ := by
  let S := sphere x (clearance P x) \ medialContacts P x
  obtain ⟨hproper, f, hc, hf, hpath⟩ := hp.exists_nearArc_projection hx
  refine ⟨hproper, ?_⟩
  intro y₁ y₂
  let near := overlapNearArc hp.1 hproper hx
  have hl := isLocallyConstant_overlapNearArc hp.1 hproper hx
  constructor
  · intro he
    obtain ⟨⟨p, hpS, hpC⟩, z₁, hz₁, hz₁b⟩ := overlapNearArc_spec hp.1 hproper hx y₁
    obtain ⟨_, z₂, hz₂, hz₂b⟩ := overlapNearArc_spec hp.1 hproper hx y₂
    have hc₁ : z₁ ∈ connectedComponentIn S p := hpC ▸ hz₁
    have hc₂ : z₂ ∈ connectedComponentIn S p := hpC ▸ (he.symm ▸ hz₂)
    have hs₁ : z₁ ∈ S := connectedComponentIn_subset S p hc₁
    have hs₂ : z₂ ∈ S := connectedComponentIn_subset S p hc₂
    let a : S := ⟨z₁, hs₁⟩
    let b : S := ⟨z₂, hs₂⟩
    have hba : z₂ ∈ connectedComponentIn S z₁ := (connectedComponentIn_eq hc₁) ▸ hc₂
    rw [connectedComponentIn_eq_image hs₁] at hba
    obtain ⟨v, hv, hvz⟩ := hba
    have hvb : v = b := Subtype.ext hvz
    have hfb : f b ∈ connectedComponent (f a) :=
      hc.image_connectedComponent_subset a (mem_image_of_mem f (hvb ▸ hv))
    have ha' : f a ∈ connectedComponent y₁ := pathComponent_subset_component y₁ (hpath y₁ a hz₁b)
    have hb' : f b ∈ connectedComponent y₂ := pathComponent_subset_component y₂ (hpath y₂ b hz₂b)
    exact (connectedComponent_eq ha').trans ((connectedComponent_eq hfb).trans (connectedComponent_eq hb').symm)
  · intro he
    have hm : y₂ ∈ connectedComponent y₁ := he.symm ▸ mem_connectedComponent
    exact hl.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent hm

end

end Mo510489
