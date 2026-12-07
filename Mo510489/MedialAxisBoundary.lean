import Mo510489.MedialAxisClosed
import Mathlib.Order.Filter.Finite

/-! # Local behavior of the medial axis at the polygon boundary -/

namespace Mo510489

open Set Filter Metric
open scoped Topology InnerProductSpace
open OMA.S_mo_510489

noncomputable section

/-- Near a boundary point, every nearest contact lies on a side incident
to that boundary point. -/
theorem eventually_medialContacts_incident {P : Set Plane} (ho : IsOpen P)
    {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {x : Plane} (hx : x ∈ frontier P) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ medialContacts P y, ∃ i : Fin m,
      x ∈ segment ℝ (v i.castSucc) (v i.succ) ∧ z = closestOnEdge y (v i.castSucc) (v i.succ) := by
  let edge (i : Fin m) := segment ℝ (v i.castSucc) (v i.succ)
  let p (i : Fin m) (y : Plane) := closestOnEdge y (v i.castSucc) (v i.succ)
  have hx' : x ∈ Pᶜ := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) hx h
  have hzero : clearance P x = 0 := infDist_zero_of_mem hx'
  have he (i : Fin m) : ∀ᶠ y in 𝓝 x, dist y (p i y) = clearance P y → x ∈ edge i := by
    by_cases h : x ∈ edge i
    · exact Eventually.of_forall fun _ _ => h
    · have hi : dist x (p i x) ≠ clearance P x := by
        rw [hzero, dist_ne_zero]
        exact fun he => h (he.symm ▸ closestOnEdge_mem x (v i.castSucc) (v i.succ))
      have hc : IsClosed {y | dist y (p i y) = clearance P y} :=
        isClosed_eq (continuous_id.dist (continuous_closestOnEdge _ _)) (continuous_infDist_pt Pᶜ)
      have hh : ∀ᶠ y in 𝓝 x, y ∈ {y | dist y (p i y) = clearance P y}ᶜ :=
        hc.isOpen_compl.mem_nhds hi
      exact hh.mono fun _ hy he => (hy he).elim
  filter_upwards [eventually_all.mpr he] with y hy z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ hz.1)
  have hz' : z = p i y := medialContact_eq_closestOnEdge ho hz
    (fun _ hw => hF.symm ▸ mem_iUnion.mpr ⟨i, hw⟩) hi
  have hd : dist y (p i y) = clearance P y := by
    rw [← hz', dist_comm]
    exact mem_sphere.mp hz.2
  exact ⟨i, hy i hd, hz'⟩

/-- An interior point of a polygon side has a neighborhood free of
medial-axis points. -/
theorem notMem_closure_medialAxis_of_openSide {P : Set Plane} (ho : IsOpen P)
    {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    (hdis : ∀ i j : Fin m, i ≠ j →
      Disjoint (openSegment ℝ (v i.castSucc) (v i.succ)) (segment ℝ (v j.castSucc) (v j.succ)))
    {i : Fin m} {x : Plane} (hx : x ∈ openSegment ℝ (v i.castSucc) (v i.succ)) :
    x ∉ closure (medialAxis P) := by
  have hxF : x ∈ frontier P := hF.symm ▸ mem_iUnion.mpr ⟨i, openSegment_subset_segment ℝ _ _ hx⟩
  have he := eventually_medialContacts_incident ho hF hxF
  rw [mem_closure_iff_frequently, Filter.Frequently, not_not]
  filter_upwards [he] with y hy hyaxis
  obtain ⟨_, a, ha, b, hb, hab⟩ := hyaxis
  obtain ⟨j, hj, haj⟩ := hy a ha
  obtain ⟨k, hk, hbk⟩ := hy b hb
  have hj' : i = j := by by_contra h; exact disjoint_left.mp (hdis i j h) hx hj
  have hk' : i = k := by by_contra h; exact disjoint_left.mp (hdis i k h) hx hk
  subst j
  subst k
  exact hab (haj.trans hbk.symm)

/-- Every polygon-boundary limit of medial-axis points is a polygon vertex. -/
theorem JordanPolygon.exists_medialAxis_boundary_vertex_cover {P : Set Plane} (hp : JordanPolygon P) :
    ∃ (m : ℕ) (v : Fin (m + 1) → Plane),
      frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ) ∧
      closure (medialAxis P) \ P ⊆ range v := by
  obtain ⟨m, v, _, _, hF, _, hdis⟩ := hp.exists_indexed_frontier
  refine ⟨m, v, hF, ?_⟩
  intro x hx
  have hxF : x ∈ frontier P := by
    rw [frontier, hp.1.interior_eq]
    exact ⟨closure_mono (fun _ hy => hy.1) hx.1, hx.2⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ hxF)
  rw [← insert_endpoints_openSegment] at hi
  rcases hi with hi | hi | hi
  · exact ⟨i.castSucc, hi.symm⟩
  · exact ⟨i.succ, hi.symm⟩
  · exact (notMem_closure_medialAxis_of_openSide hp.1 hF hdis hi hx.1).elim

private theorem continuous_edgeProjectionParam (a b : Plane) :
    Continuous (fun y => edgeProjectionParam y a b) := by
  unfold edgeProjectionParam
  fun_prop

private theorem edgeProjectionParam_pos_of_ne_start {y x a : Plane}
    (h : closestOnEdge y x a ≠ x) : 0 < edgeProjectionParam y x a := by
  by_contra! hp
  apply h
  simp [closestOnEdge, min_eq_right (hp.trans zero_le_one), max_eq_left hp]

/-- At a boundary point incident to two sides, any approaching medial-axis
points follow a single positive ray when the two side directions differ. -/
theorem exists_positiveRay_of_medialAxis_two_incident_sides {P : Set Plane}
    (ho : IsOpen P) {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {x a b : Plane} (hxa : x ≠ a) (hxb : x ≠ b)
    (haF : segment ℝ x a ⊆ frontier P) (hbF : segment ℝ x b ⊆ frontier P)
    (hside : ∀ i : Fin m, x ∈ segment ℝ (v i.castSucc) (v i.succ) →
      segment ℝ (v i.castSucc) (v i.succ) ⊆ segment ℝ x a ∨
      segment ℝ (v i.castSucc) (v i.succ) ⊆ segment ℝ x b)
    (hdir : ‖a - x‖⁻¹ • (a - x) ≠ ‖b - x‖⁻¹ • (b - x))
    (hx : x ∈ closure (medialAxis P)) :
    ∃ d : Plane, d ≠ 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ medialAxis P →
      ∃ t : ℝ, 0 < t ∧ y = x + t • d := by
  let u : Plane := ‖a - x‖⁻¹ • (a - x)
  let w : Plane := ‖b - x‖⁻¹ • (b - x)
  have hu : 0 < ‖a - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa.symm)
  have hw : 0 < ‖b - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxb.symm)
  have hxF := haF (left_mem_segment ℝ x a)
  have hcontact : ∀ᶠ y in 𝓝 x, ∀ z ∈ medialContacts P y,
      z = closestOnEdge y x a ∨ z = closestOnEdge y x b := by
    filter_upwards [eventually_medialContacts_incident ho hF hxF] with y hy z hz
    obtain ⟨i, hi, rfl⟩ := hy z hz
    rcases hside i hi with hs | hs
    · exact Or.inl (medialContact_eq_closestOnEdge ho hz haF (hs (closestOnEdge_mem _ _ _)))
    · exact Or.inr (medialContact_eq_closestOnEdge ho hz hbF (hs (closestOnEdge_mem _ _ _)))
  have hsmall (c : Plane) : ∀ᶠ y in 𝓝 x, edgeProjectionParam y x c < 1 := by
    apply (continuous_edgeProjectionParam x c).continuousAt.eventually_lt continuousAt_const
    simp [edgeProjectionParam]
  have heq : ∀ᶠ y in 𝓝 x, y ∈ medialAxis P →
      ⟪y - x, u - w⟫_ℝ = 0 ∧ 0 < ⟪y - x, u⟫_ℝ := by
    filter_upwards [hcontact, hsmall a, hsmall b] with y hcon hsa hsb hy
    let p := closestOnEdge y x a
    let q := closestOnEdge y x b
    have htwo : p ∈ medialContacts P y ∧ q ∈ medialContacts P y ∧ p ≠ q := by
      obtain ⟨_, l, hl, r, hr, hlr⟩ := hy
      rcases hcon l hl with h | h <;> rcases hcon r hr with h' | h' <;>
        (rw [h, h'] at hlr; rw [h] at hl; rw [h'] at hr)
      · exact (hlr rfl).elim
      · exact ⟨hl, hr, hlr⟩
      · exact ⟨hr, hl, hlr.symm⟩
      · exact (hlr rfl).elim
    have hd : dist y p = dist y q := by
      rw [dist_comm y p, dist_comm y q, mem_sphere.mp htwo.1.2, mem_sphere.mp htwo.2.1.2]
    have hp : p ≠ x := by
      intro h
      have hlt := dist_closestOnEdge_lt (left_mem_segment ℝ x b)
        (show x ≠ q from fun he => htwo.2.2 (h.trans he))
      exact hlt.not_ge ((congrArg (dist y) h.symm).trans hd).le
    have hq : q ≠ x := by
      intro h
      have hlt := dist_closestOnEdge_lt (left_mem_segment ℝ x a)
        (show x ≠ p from fun he => htwo.2.2 (he.symm.trans h.symm))
      exact hlt.not_ge ((congrArg (dist y) h.symm).trans hd.symm).le
    have hpa := edgeProjectionParam_pos_of_ne_start hp
    have hpb := edgeProjectionParam_pos_of_ne_start hq
    have hda := dist_closestOnEdge_sq y x a
    have hdb := dist_closestOnEdge_sq y x b
    rw [if_neg (not_le.mpr hpa), if_neg (not_le.mpr hsa)] at hda
    rw [if_neg (not_le.mpr hpb), if_neg (not_le.mpr hsb)] at hdb
    have hsq : ⟪y - x, u⟫_ℝ ^ 2 = ⟪y - x, w⟫_ℝ ^ 2 := by
      change dist y p ^ 2 = _ at hda
      change dist y q ^ 2 = _ at hdb
      rw [hd, hdb] at hda
      dsimp [u, w]
      rw [real_inner_smul_right, real_inner_smul_right, mul_pow, mul_pow, inv_pow, inv_pow,
        ← div_eq_inv_mul, ← div_eq_inv_mul]
      linarith only [hda]
    have hpos (c : Plane) (hc : 0 < ‖c - x‖) (h : 0 < edgeProjectionParam y x c) :
        0 < ⟪y - x, ‖c - x‖⁻¹ • (c - x)⟫_ℝ := by
      rw [edgeProjectionParam, div_pos_iff_of_pos_right (sq_pos_of_pos hc)] at h
      rw [real_inner_smul_right]
      exact mul_pos (inv_pos.mpr hc) h
    have hpu := hpos a hu hpa
    have hpw := hpos b hw hpb
    exact ⟨by rw [inner_sub_right, (sq_eq_sq₀ hpu.le hpw.le).mp hsq, sub_self], hpu⟩
  obtain ⟨y, hy, hy'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually heq).exists
  obtain ⟨hyeq, hypos⟩ := hy' hy
  let d := y - x
  have hd : d ≠ 0 := by intro h; change 0 < ⟪d, u⟫_ℝ at hypos; simp [h] at hypos
  refine ⟨d, hd, heq.mono ?_⟩
  intro z hz hzM
  obtain ⟨hzeq, hzpos⟩ := hz hzM
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩
  have hspan : z - x ∈ Submodule.span ℝ ({d} : Set Plane) :=
    Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
      (sub_ne_zero.mpr hdir) hd (by rwa [real_inner_comm]) (by rwa [real_inner_comm])
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hspan
  rw [← ht, real_inner_smul_left] at hzpos
  exact ⟨t, pos_of_mul_pos_left hzpos hypos.le, by rw [ht]; abel⟩

private theorem distinct_directions_of_disjoint_sides {x a b : Plane} (hxa : x ≠ a) (hxb : x ≠ b)
    (hd : Disjoint (openSegment ℝ x a) (segment ℝ x b)) :
    ‖a - x‖⁻¹ • (a - x) ≠ ‖b - x‖⁻¹ • (b - x) := by
  intro he
  have ha : 0 < ‖a - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa.symm)
  have hb : 0 < ‖b - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxb.symm)
  let r := min ‖a - x‖ ‖b - x‖ / 2
  have hr : 0 < r := half_pos (lt_min ha hb)
  have ha' : r < ‖a - x‖ := (half_lt_self (lt_min ha hb)).trans_le (min_le_left _ _)
  have hb' : r < ‖b - x‖ := (half_lt_self (lt_min ha hb)).trans_le (min_le_right _ _)
  have hm (c : Plane) (hc : 0 < ‖c - x‖) (hrc : r < ‖c - x‖) :
      r • (‖c - x‖⁻¹ • (c - x)) + x ∈ openSegment ℝ x c := by
    rw [openSegment_eq_image_lineMap]
    refine ⟨r / ‖c - x‖, ⟨div_pos hr hc, (div_lt_one hc).mpr hrc⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module', smul_smul, div_eq_mul_inv]
  exact disjoint_left.mp hd (hm a ha ha') (openSegment_subset_segment ℝ _ _ (he.symm ▸ hm b hb hb'))

/-- A polygon's medial axis approaches any boundary limit point along just
one possible ray. The statement permits flat and reflex polygon vertices. -/
theorem JordanPolygon.exists_positiveRay_of_medialAxis_boundary {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ closure (medialAxis P)) (hxP : x ∉ P) :
    ∃ d : Plane, d ≠ 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ medialAxis P →
      ∃ t : ℝ, 0 < t ∧ y = x + t • d := by
  obtain ⟨m, v, hm, hcycle, hF, hne, hdis, hstart⟩ := hp.exists_indexed_frontier_with_distinct_vertices
  have hxF : x ∈ frontier P := by
    rw [frontier, hp.1.interior_eq]
    exact ⟨closure_mono (fun _ hy => hy.1) hx, hxP⟩
  have hendpoints (i : Fin m) (hi : x ∈ segment ℝ (v i.castSucc) (v i.succ)) :
      x = v i.castSucc ∨ x = v i.succ := by
    rw [← insert_endpoints_openSegment] at hi
    rcases hi with hi | hi | hi
    · exact Or.inl hi
    · exact Or.inr hi
    · exact (notMem_closure_medialAxis_of_openSide hp.1 hF hdis hi hx).elim
  let zero : Fin m := ⟨0, by omega⟩
  let last : Fin m := ⟨m - 1, by omega⟩
  have hz : zero.castSucc = 0 := Fin.ext rfl
  have hl : last.succ = Fin.last m := Fin.ext (by simp [last]; omega)
  have hend : Function.Injective (fun i : Fin m => v i.succ) := by
    intro i j he
    change v i.succ = v j.succ at he
    rcases Fin.eq_castSucc_or_eq_last i.succ with ⟨i', hi⟩ | hi <;>
      rcases Fin.eq_castSucc_or_eq_last j.succ with ⟨j', hj⟩ | hj
    · rw [hi, hj] at he
      exact Fin.succ_injective _ (hi.trans (congrArg Fin.castSucc (hstart he)) |>.trans hj.symm)
    · rw [hi, hj, ← hcycle, ← hz] at he
      exact (Fin.succ_ne_zero i (hi.trans (congrArg Fin.castSucc (hstart he)) |>.trans hz)).elim
    · rw [hi, hj, ← hcycle, ← hz] at he
      exact (Fin.succ_ne_zero j (hj.trans (congrArg Fin.castSucc (hstart he.symm)) |>.trans hz)).elim
    · exact Fin.succ_injective _ (hi.trans hj.symm)
  have hconvert (k : Fin (m + 1)) :
      (∃ i : Fin m, v k = v i.castSucc) ∧ (∃ j : Fin m, v k = v j.succ) := by
    constructor
    · rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | hk
      · exact ⟨i, rfl⟩
      · exact ⟨zero, by rw [hk, ← hcycle, hz]⟩
    · by_cases hk : k = 0
      · exact ⟨last, by rw [hk, hl, hcycle]⟩
      · have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun he => hk (Fin.ext he))
        let j : Fin m := ⟨k.val - 1, by have := k.isLt; omega⟩
        exact ⟨j, congrArg v (Fin.ext (by simp [j]; omega))⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hF ▸ hxF)
  obtain ⟨⟨i, hxi⟩, ⟨j, hxj⟩⟩ : (∃ i : Fin m, x = v i.castSucc) ∧ (∃ j : Fin m, x = v j.succ) := by
    rcases hendpoints k hk with he | he
    · exact he.symm ▸ hconvert k.castSucc
    · exact he.symm ▸ hconvert k.succ
  let a := v i.succ
  let b := v j.castSucc
  have hij : i ≠ j := by
    rintro rfl
    exact hne i (hxi.symm.trans hxj)
  have hxa : x ≠ a := hxi.symm ▸ hne i
  have hxb : x ≠ b := hxj.symm ▸ (hne j).symm
  have haF : segment ℝ x a ⊆ frontier P := by
    intro z hz'
    exact hF.symm ▸ mem_iUnion.mpr ⟨i, hxi ▸ hz'⟩
  have hbF : segment ℝ x b ⊆ frontier P := by
    intro z hz'
    rw [segment_symm] at hz'
    exact hF.symm ▸ mem_iUnion.mpr ⟨j, hxj ▸ hz'⟩
  refine exists_positiveRay_of_medialAxis_two_incident_sides hp.1 hF hxa hxb haF hbF ?_ ?_ hx
  · intro l hxl
    rcases hendpoints l hxl with he | he
    · have hli : l = i := hstart (he.symm.trans hxi)
      subst l
      exact Or.inl (by rw [hxi])
    · have hlj : l = j := hend (he.symm.trans hxj)
      subst l
      exact Or.inr (by rw [hxj, segment_symm])
  · apply distinct_directions_of_disjoint_sides hxa hxb
    rw [show openSegment ℝ x a = openSegment ℝ (v i.castSucc) (v i.succ) from hxi ▸ rfl,
      show segment ℝ x b = segment ℝ (v j.castSucc) (v j.succ) from by rw [hxj, segment_symm]]
    exact hdis i j hij

end

end Mo510489
