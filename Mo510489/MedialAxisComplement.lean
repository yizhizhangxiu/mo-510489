import Mo510489.MedialAxisBoundary
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! # The complement of the medial axis -/

namespace Mo510489

open Set Metric
open scoped Topology
open OMA.S_mo_510489

noncomputable section

/-- Between an interior point and any of its nearest boundary contacts,
the centered disk fits inside the disk at the original point. Its center
therefore does not belong to the medial axis. -/
theorem notMem_medialAxis_lineMap_of_medialContact {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {x a : Plane} (hx : x ∈ P) (ha : a ∈ medialContacts P x)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : AffineMap.lineMap x a t ∉ medialAxis P := by
  let y : Plane := AffineMap.lineMap x a t
  have hax : a ≠ x := fun he => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) ha.1 (he ▸ hx)
  have ha' : a ∈ Pᶜ := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) ha.1 h
  have hd : dist x a = clearance P x := (dist_comm _ _).trans (mem_sphere.mp ha.2)
  have hdy : dist y x = t * clearance P x := by
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_pos ht.1, hd]
  have hady : dist y a = (1 - t) * clearance P x := by
    rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht.2), hd]
  have hsub : ball y (clearance P y) ⊆ ball x (clearance P x) := by
    apply ball_subset_ball'
    have h := infDist_le_dist_of_mem (x := y) ha'
    change clearance P y ≤ dist y a at h
    rw [hady] at h
    rw [hdy]
    linarith
  intro hy
  have he := (medialAxis_ball_maximal ho hproper hy hsub (ball_clearance_subset P x)).1
  exact ht.1.ne' ((AffineMap.lineMap_injective ℝ hax.symm) (he.symm.trans (AffineMap.lineMap_apply_zero x a).symm))

/-- The medial axis has empty interior. From every one of its points the
open segment toward a nearest boundary point immediately leaves it. -/
theorem interior_medialAxis_eq_empty {P : Set Plane} (ho : IsOpen P) (hproper : P ≠ univ) :
    interior (medialAxis P) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxM := interior_subset hx
  obtain ⟨hP, a, ha, _⟩ := hxM
  have hc : ContinuousAt (AffineMap.lineMap x a : ℝ → Plane) 0 :=
    (lipschitzWith_lineMap (𝕜 := ℝ) x a).continuous.continuousAt
  have he : (AffineMap.lineMap x a : ℝ → Plane) ⁻¹' interior (medialAxis P) ∈ 𝓝 (0 : ℝ) :=
    hc.preimage_mem_nhds
      (isOpen_interior.mem_nhds (by simpa using hx))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp he
  let t := min ε 1 / 2
  have ht : 0 < t := half_pos (lt_min hε zero_lt_one)
  have ht' := half_lt_self (lt_min hε zero_lt_one)
  have ht_ball : t ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact ht'.trans_le (min_le_left _ _)
  exact notMem_medialAxis_lineMap_of_medialContact ho hproper hP ha
    ⟨ht, ht'.trans_le (min_le_right _ _)⟩ (interior_subset (hball ht_ball))

/-- A path-connected exterior remains path-connected when the non-medial
part of the domain is added to it. -/
theorem isPathConnected_compl_medialAxis {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) (hP : IsPathConnected Pᶜ) : IsPathConnected (medialAxis P)ᶜ := by
  obtain ⟨a₀, ha₀, hpaths⟩ := hP
  have hsub : Pᶜ ⊆ (medialAxis P)ᶜ := fun _ hz hM => hz hM.1
  refine ⟨a₀, hsub ha₀, ?_⟩
  intro x hx
  by_cases hxP : x ∈ P
  · obtain ⟨a, ha⟩ := medialContacts_nonempty hproper hxP
    have ha' : a ∈ Pᶜ := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) ha.1 h
    have hxa : JoinedIn (medialAxis P)ᶜ x a := by
      let f : ℝ → Plane := AffineMap.lineMap x a
      refine ⟨⟨⟨fun t => f t, (lipschitzWith_lineMap (𝕜 := ℝ) x a).continuous.comp continuous_subtype_val⟩,
        by simp [f], by simp [f]⟩, ?_⟩
      intro t
      rcases eq_or_lt_of_le t.property.1 with ht | ht
      · change f t.val ∈ (medialAxis P)ᶜ
        simpa [← ht, f] using hx
      rcases lt_or_eq_of_le t.property.2 with ht' | ht'
      · exact notMem_medialAxis_lineMap_of_medialContact ho hproper hxP ha ⟨ht, ht'⟩
      · change f t.val ∈ (medialAxis P)ᶜ
        simpa [ht', f] using hsub ha'
    exact ((hpaths ha').mono hsub).trans hxa.symm
  · exact (hpaths hxP).mono hsub

end

end Mo510489
