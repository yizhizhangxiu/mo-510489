import Mo510489.MedialAxisSegments

/-!
# Finite boundary features of a Jordan polygon

Each boundary side is traversed in full. Hence every disk contact is one
of the finitely many clamped projections on the sides, and two distinct
contacts locate the medial center on an edge bisector.
-/

namespace Mo510489

open Set Metric
open scoped InnerProductSpace
open OMA.S_mo_510489

noncomputable section

private theorem edgeProjectionParam_lineMap {a b : Plane} (hab : a ≠ b) (t : ℝ) :
    edgeProjectionParam (AffineMap.lineMap a b t) a b = t := by
  have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
  rw [edgeProjectionParam, AffineMap.lineMap_apply_module', add_sub_cancel_right,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact mul_div_cancel_right₀ t (pow_ne_zero 2 hn)

private theorem image_eq_segment_of_mapsTo {γ : Curve} {l r : ℝ}
    (hlr : l ≤ r) (hc : ContinuousOn γ (Icc l r))
    (hmap : MapsTo γ (Icc l r) (segment ℝ (γ l) (γ r))) :
    γ '' Icc l r = segment ℝ (γ l) (γ r) := by
  apply subset_antisymm hmap.image_subset
  by_cases heq : γ l = γ r
  · rw [← heq, segment_same]
    exact singleton_subset_iff.mpr (mem_image_of_mem _ ⟨le_rfl, hlr⟩)
  let proj := fun z : Plane => edgeProjectionParam z (γ l) (γ r)
  have hcp : Continuous proj := by
    unfold proj edgeProjectionParam
    fun_prop
  have hp₀ : proj (γ l) = 0 := by
    simpa only [AffineMap.lineMap_apply_zero, proj] using edgeProjectionParam_lineMap heq 0
  have hp₁ : proj (γ r) = 1 := by
    simpa only [AffineMap.lineMap_apply_one, proj] using edgeProjectionParam_lineMap heq 1
  intro z hz
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  have him : Icc (proj (γ l)) (proj (γ r)) ⊆ (proj ∘ γ) '' Icc l r :=
    intermediate_value_Icc hlr (hcp.comp_continuousOn hc)
  rw [hp₀, hp₁] at him
  obtain ⟨t, ht, hts⟩ := him hs
  have hy := hmap ht
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨u, _, hu⟩ := hy
  change proj (γ t) = s at hts
  rw [← hu, show proj (AffineMap.lineMap (γ l) (γ r) u) = u from
    edgeProjectionParam_lineMap heq u] at hts
  exact ⟨t, ht, hu.symm.trans (congrArg (AffineMap.lineMap (γ l) (γ r)) hts)⟩

private theorem exists_edge_parameter_interval {m : ℕ} (hm : 0 < m)
    {t : Fin (m + 1) → ℝ} (ht : StrictMono t)
    {u : ℝ} (hu : u ∈ Icc (t 0) (t (Fin.last m))) :
    ∃ i : Fin m, u ∈ Icc (t i.castSucc) (t i.succ) := by
  classical
  let B := Finset.univ.filter (fun i : Fin (m + 1) => u ≤ t i)
  have hB : B.Nonempty := ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩⟩
  let j := B.min' hB
  have hj : u ≤ t j := (Finset.mem_filter.mp (B.min'_mem hB)).2
  by_cases hz : j.val = 0
  · let i : Fin m := ⟨0, hm⟩
    have hzero : j = 0 := Fin.ext hz
    exact ⟨i, hu.1, (show u ≤ t 0 from hzero ▸ hj).trans (ht.monotone (Fin.zero_le _))⟩
  · let i : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hs : i.succ = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
    have hil : i.castSucc < j := by rw [← hs]; exact Fin.castSucc_lt_succ
    refine ⟨i, ?_, hs.symm ▸ hj⟩
    by_contra! hlt
    have hmem : i.castSucc ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le⟩
    exact hil.not_ge (B.min'_le _ hmem)

/-- A Jordan polygon's entire frontier is a finite union of closed edges.
Each edge joins consecutive vertices of its polygonal loop, and an
edge's open interior misses the other closed edges. -/
theorem JordanPolygon.exists_indexed_frontier_with_distinct_vertices {P : Set Plane}
    (hP : JordanPolygon P) :
    ∃ (m : ℕ) (v : Fin (m + 1) → Plane), 3 ≤ m ∧ v 0 = v (Fin.last m) ∧
      (frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ)) ∧
      (∀ i : Fin m, v i.castSucc ≠ v i.succ) ∧
      (∀ i j : Fin m, i ≠ j →
        Disjoint (openSegment ℝ (v i.castSucc) (v i.succ)) (segment ℝ (v j.castSucc) (v j.succ))) ∧
      Function.Injective (fun i : Fin m => v i.castSucc) := by
  obtain ⟨_, _, _, γ, m, t, hm, ht, h₀, h₁, hc, hinj, hl, hF, hs⟩ := hP
  let v := γ ∘ t
  have part (i : Fin m) :
      Icc (t i.castSucc) (t i.succ) ⊆ interval := by
    rw [interval, ← h₀, ← h₁]
    exact Icc_subset_Icc (ht.monotone (Fin.zero_le _)) (ht.monotone (Fin.le_last _))
  have hseg (i : Fin m) :
      γ '' Icc (t i.castSucc) (t i.succ) = segment ℝ (v i.castSucc) (v i.succ) :=
    image_eq_segment_of_mapsTo (ht.monotone (Fin.castSucc_lt_succ (i := i)).le)
      (hc.mono (part i)) (hs i)
  have hne (i : Fin m) : v i.castSucc ≠ v i.succ := by
    intro he
    change γ (t i.castSucc) = γ (t i.succ) at he
    have hstart : t i.castSucc ∈ Ico (0 : ℝ) 1 := by
      rw [← h₀, ← h₁]
      exact ⟨ht.monotone (Fin.zero_le _), ht (by simpa only [Fin.lt_def, Fin.val_castSucc,
        Fin.val_last] using i.isLt)⟩
    by_cases hlast : i.succ = Fin.last m
    · rw [hlast, h₁, ← hl] at he
      have he0 := ht.injective ((hinj hstart ⟨le_rfl, zero_lt_one⟩ he).trans h₀.symm)
      have hia := congrArg Fin.val he0
      have hib := congrArg Fin.val hlast
      simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_succ, Fin.val_last] at hia hib
      omega
    · have hend : t i.succ ∈ Ico (0 : ℝ) 1 := by
        rw [← h₀, ← h₁]
        exact ⟨ht.monotone (Fin.zero_le _), ht (lt_of_le_of_ne (Fin.le_last _) hlast)⟩
      exact (Fin.castSucc_lt_succ (i := i)).ne (ht.injective (hinj hstart hend he))
  refine ⟨m, v, hm, ?_, ?_, hne, ?_, ?_⟩
  · simpa [v, h₀, h₁] using hl
  · rw [← hF]
    apply subset_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨i, hi⟩ := exists_edge_parameter_interval (by omega) ht
        (show u ∈ Icc (t 0) (t (Fin.last m)) by simpa [interval, h₀, h₁] using hu)
      exact mem_iUnion.mpr ⟨i, hseg i ▸ mem_image_of_mem γ hi⟩
    · intro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact image_mono (part i) ((hseg i).symm ▸ hi)
  · intro i j hij
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u, hu, huz⟩ := (hseg i).symm ▸ openSegment_subset_segment ℝ _ _ hz
    obtain ⟨w, hw, hwz⟩ := (hseg j).symm ▸ hz'
    have hu₀ : t i.castSucc < u := lt_of_le_of_ne hu.1 (by
      intro he
      rw [← he] at huz
      exact hne i (left_mem_openSegment_iff.mp (huz ▸ hz)))
    have hu₁ : u < t i.succ := lt_of_le_of_ne hu.2 (by
      intro he
      rw [he] at huz
      exact hne i (right_mem_openSegment_iff.mp (huz ▸ hz)))
    have hUI : u ∈ Ico (0 : ℝ) 1 := ⟨(part i hu).1, hu₁.trans_le (h₁ ▸ ht.monotone (Fin.le_last _))⟩
    rcases lt_or_eq_of_le (part j hw).2 with hw1 | hw1
    · have he := hinj hUI ⟨(part j hw).1, hw1⟩ (huz.trans hwz.symm)
      rcases lt_or_gt_of_ne hij with hj | hj
      · have hab : i.succ ≤ j.castSucc := by
          change i.val + 1 ≤ j.val
          exact Nat.succ_le_of_lt hj
        exact (hu₁.trans_le ((ht.monotone hab).trans hw.1)).ne he
      · have hab : j.succ ≤ i.castSucc := by
          change j.val + 1 ≤ i.val
          exact Nat.succ_le_of_lt hj
        exact ((hw.2.trans (ht.monotone hab)).trans_lt hu₀).ne he.symm
    · have hzw : z = γ 1 := by rw [← hw1]; exact hwz.symm
      have he := hinj hUI ⟨le_rfl, zero_lt_one⟩ (huz.trans (hzw.trans hl.symm))
      have hstart : 0 ≤ t i.castSucc := h₀ ▸ ht.monotone (Fin.zero_le _)
      exact (hstart.trans_lt hu₀).ne he.symm
  · intro i j he
    have hmem (k : Fin m) : t k.castSucc ∈ Ico (0 : ℝ) 1 := by
      rw [← h₀, ← h₁]
      exact ⟨ht.monotone (Fin.zero_le _), ht (by change k.val < m; exact k.isLt)⟩
    exact Fin.castSucc_injective _ (ht.injective (hinj (hmem i) (hmem j) he))

theorem JordanPolygon.exists_indexed_frontier {P : Set Plane} (hP : JordanPolygon P) :
    ∃ (m : ℕ) (v : Fin (m + 1) → Plane), 3 ≤ m ∧ v 0 = v (Fin.last m) ∧
      (frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ)) ∧
      (∀ i : Fin m, v i.castSucc ≠ v i.succ) ∧
      ∀ i j : Fin m, i ≠ j →
        Disjoint (openSegment ℝ (v i.castSucc) (v i.succ)) (segment ℝ (v j.castSucc) (v j.succ)) := by
  obtain ⟨m, v, hm, hcycle, hF, hne, hdis, _⟩ := hP.exists_indexed_frontier_with_distinct_vertices
  exact ⟨m, v, hm, hcycle, hF, hne, hdis⟩

/-- Every boundary contact is the clamped projection on a side containing
that contact. -/
theorem medialContact_eq_closestOnEdge {P : Set Plane} (ho : IsOpen P)
    {x y a b : Plane} (hy : y ∈ medialContacts P x)
    (hedge : segment ℝ a b ⊆ frontier P) (hyedge : y ∈ segment ℝ a b) :
    y = closestOnEdge x a b := by
  by_contra hne
  have hnear := dist_closestOnEdge_lt hyedge hne
  have hz : closestOnEdge x a b ∈ Pᶜ := fun hP =>
    disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) (hedge (closestOnEdge_mem _ _ _)) hP
  have hbound : clearance P x ≤ dist x (closestOnEdge x a b) := infDist_le_dist_of_mem hz
  have hy' : dist x y = clearance P x := (dist_comm x y).trans (mem_sphere.mp hy.2)
  exact (hnear.trans_le hy'.le).not_ge hbound

/-- An inscribed disk has only finitely many contacts with a polygonal
frontier, bounded by the number of sides. -/
theorem medialContacts_finite_of_indexed_frontier {P : Set Plane} (ho : IsOpen P)
    {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ)) (x : Plane) :
    (medialContacts P x).Finite ∧ (medialContacts P x).ncard ≤ m := by
  classical
  let f (i : Fin m) := closestOnEdge x (v i.castSucc) (v i.succ)
  have hsub : medialContacts P x ⊆ range f := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ hy.1)
    refine ⟨i, (medialContact_eq_closestOnEdge ho hy ?_ hi).symm⟩
    rw [hF]
    exact fun z hz => mem_iUnion.mpr ⟨i, hz⟩
  refine ⟨(finite_range f).subset hsub, ?_⟩
  calc
    _ ≤ (range f).ncard := ncard_le_ncard hsub (finite_range f)
    _ = (Finset.univ.image f).card := by rw [← ncard_coe_finset]; simp
    _ ≤ m := by simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := f))

/-- The medial axis is contained in a finite collection of pairwise edge
bisectors, with different projections on the two active sides. -/
theorem medialAxis_exists_bisector_of_indexed_frontier {P : Set Plane} (ho : IsOpen P)
    {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {x : Plane} (hx : x ∈ medialAxis P) :
    ∃ i j : Fin m, i ≠ j ∧
      closestOnEdge x (v i.castSucc) (v i.succ) ≠ closestOnEdge x (v j.castSucc) (v j.succ) ∧
      dist x (closestOnEdge x (v i.castSucc) (v i.succ)) =
        dist x (closestOnEdge x (v j.castSucc) (v j.succ)) := by
  obtain ⟨_, a, ha, b, hb, hab⟩ := hx
  have get_edge {y : Plane} (hy : y ∈ medialContacts P x) :
      ∃ i : Fin m, y = closestOnEdge x (v i.castSucc) (v i.succ) := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ hy.1)
    refine ⟨i, medialContact_eq_closestOnEdge ho hy ?_ hi⟩
    rw [hF]
    exact fun z hz => mem_iUnion.mpr ⟨i, hz⟩
  obtain ⟨i, hi⟩ := get_edge ha
  obtain ⟨j, hj⟩ := get_edge hb
  have h₁ : closestOnEdge x (v i.castSucc) (v i.succ) ≠
      closestOnEdge x (v j.castSucc) (v j.succ) := by
    rwa [← hi, ← hj]
  refine ⟨i, j, fun h => h₁ (by rw [h]), h₁, ?_⟩
  rw [← hi, ← hj, dist_comm x a, dist_comm x b, mem_sphere.mp ha.2, mem_sphere.mp hb.2]

end

end Mo510489
