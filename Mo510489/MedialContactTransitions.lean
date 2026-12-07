import Mo510489.BishopAngleGrowth
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Local separation of polygonal medial contacts -/

namespace Mo510489

open Set Metric
open scoped Topology InnerProductSpace
open OMA.S_mo_510489 (Plane)

noncomputable section

private theorem closestOnEdge_rev (x a b : Plane) :
    closestOnEdge x a b = closestOnEdge x b a := by
  by_contra h
  have ha := closestOnEdge_mem x a b
  have hb := closestOnEdge_mem x b a
  rw [segment_symm] at ha hb
  exact (dist_closestOnEdge_lt hb (fun he => h he.symm)).not_gt (dist_closestOnEdge_lt ha h)

private theorem closestOnEdge_eq_left_of_param_nonpos {x a b : Plane}
    (h : edgeProjectionParam x a b ≤ 0) : closestOnEdge x a b = a := by
  rw [closestOnEdge, min_eq_right (h.trans zero_le_one), max_eq_left h,
    AffineMap.lineMap_apply_zero]

private theorem param_nonpos_of_closestOnEdge_eq_left {x a b : Plane}
    (hab : a ≠ b) (h : closestOnEdge x a b = a) : edgeProjectionParam x a b ≤ 0 := by
  have hn : dist a b ≠ 0 := dist_ne_zero.mpr hab
  have hd : dist (closestOnEdge x a b) a = 0 := by rw [h, dist_self]
  rw [closestOnEdge, dist_lineMap_left, mul_eq_zero] at hd
  have ht := norm_eq_zero.mp (hd.resolve_right hn)
  exact le_of_not_gt (fun hp => (lt_min zero_lt_one hp).not_ge
    ((le_max_right 0 _).trans_eq ht))

private theorem closestOnEdge_normal {x a b : Plane} (hab : a ≠ b)
    (ha : closestOnEdge x a b ≠ a) (hb : closestOnEdge x a b ≠ b) :
    ⟪x - closestOnEdge x a b, b - a⟫_ℝ = 0 := by
  let t := edgeProjectionParam x a b
  have ht₀ : 0 < t := lt_of_not_ge (fun h => ha (closestOnEdge_eq_left_of_param_nonpos h))
  have ht₁ : t < 1 := lt_of_not_ge fun h => hb (by
    rw [closestOnEdge, min_eq_left h, max_eq_right zero_le_one, AffineMap.lineMap_apply_one])
  have hd : ‖b - a‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))
  rw [closestOnEdge, min_eq_right ht₁.le, max_eq_right ht₀.le, AffineMap.lineMap_apply_module',
    show x - (t • (b - a) + a) = x - a - t • (b - a) by abel, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  change ⟪x - a, b - a⟫_ℝ - t * ‖b - a‖ ^ 2 = 0
  rw [show t * ‖b - a‖ ^ 2 = ⟪x - a, b - a⟫_ℝ from div_mul_cancel₀ _ hd, sub_self]

private theorem eventually_equal_contact_projections_of_shared_vertex
    {P : Set Plane} {x p a b : Plane} (hxp : x ≠ p) (hpa : p ≠ a) (hpb : p ≠ b)
    (ha : closestOnEdge x p a = p) (hb : closestOnEdge x p b = p) :
    ∀ᶠ y in 𝓝 x, closestOnEdge y p a ∈ medialContacts P y →
      closestOnEdge y p b ∈ medialContacts P y →
      closestOnEdge y p a = closestOnEdge y p b := by
  have hIfLeft {y : Plane} (hA : closestOnEdge y p a ∈ medialContacts P y)
      (hB : closestOnEdge y p b ∈ medialContacts P y) :
      (closestOnEdge y p a = p ∨ closestOnEdge y p b = p) →
        closestOnEdge y p a = closestOnEdge y p b := by
    intro h
    have hda : dist y (closestOnEdge y p a) = clearance P y :=
      (dist_comm _ _).trans (mem_sphere.mp hA.2)
    have hdb : dist y (closestOnEdge y p b) = clearance P y :=
      (dist_comm _ _).trans (mem_sphere.mp hB.2)
    rcases h with h | h
    · rw [h] at hda ⊢
      by_contra hh
      have ht := dist_closestOnEdge_lt (left_mem_segment ℝ p b) hh
      rw [hdb, hda] at ht
      exact (lt_irrefl _) ht
    · rw [h] at hdb ⊢
      by_contra hh
      have ht := dist_closestOnEdge_lt (left_mem_segment ℝ p a) (fun he => hh he.symm)
      rw [hda, hdb] at ht
      exact (lt_irrefl _) ht
  have ha₀ := param_nonpos_of_closestOnEdge_eq_left hpa ha
  have hb₀ := param_nonpos_of_closestOnEdge_eq_left hpb hb
  rcases lt_or_eq_of_le ha₀ with hlt | heA
  · have hc : Continuous (fun y : Plane => edgeProjectionParam y p a) := by
      unfold edgeProjectionParam
      fun_prop
    filter_upwards [hc.continuousAt (Iio_mem_nhds hlt)] with y hy hA hB
    exact hIfLeft hA hB (Or.inl (closestOnEdge_eq_left_of_param_nonpos hy.le))
  rcases lt_or_eq_of_le hb₀ with hlt | heB
  · have hc : Continuous (fun y : Plane => edgeProjectionParam y p b) := by
      unfold edgeProjectionParam
      fun_prop
    filter_upwards [hc.continuousAt (Iio_mem_nhds hlt)] with y hy hA hB
    exact hIfLeft hA hB (Or.inr (closestOnEdge_eq_left_of_param_nonpos hy.le))
  have haa : ⟪x - p, a - p⟫_ℝ = 0 := by
    unfold edgeProjectionParam at heA
    exact (div_eq_zero_iff.mp heA).resolve_right
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpa.symm)))
  have hbb : ⟪x - p, b - p⟫_ℝ = 0 := by
    unfold edgeProjectionParam at heB
    exact (div_eq_zero_iff.mp heB).resolve_right
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpb.symm)))
  let : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
      (sub_ne_zero.mpr hxp) (sub_ne_zero.mpr hpa.symm) hbb haa)
  have heva : ∀ᶠ y in 𝓝 x, closestOnEdge y p a ≠ a :=
    (lipschitzWith_closestOnEdge p a).continuous.continuousAt
      (isOpen_ne.mem_nhds (show closestOnEdge x p a ≠ a by rwa [ha]))
  have hevb : ∀ᶠ y in 𝓝 x, closestOnEdge y p b ≠ b :=
    (lipschitzWith_closestOnEdge p b).continuous.continuousAt
      (isOpen_ne.mem_nhds (show closestOnEdge x p b ≠ b by rwa [hb]))
  filter_upwards [heva, hevb] with y hya hyb hA hB
  by_cases hleft : closestOnEdge y p a = p ∨ closestOnEdge y p b = p
  · exact hIfLeft hA hB hleft
  push Not at hleft
  have hnA := closestOnEdge_normal hpa hleft.1 hya
  have hnB := closestOnEdge_normal hpb hleft.2 hyb
  have hkn : k ≠ 0 := by
    intro he
    rw [he, zero_smul] at hk
    exact hpb.symm (sub_eq_zero.mp hk.symm)
  rw [← hk, real_inner_smul_right, mul_eq_zero] at hnB
  have horth : ⟪closestOnEdge y p a - closestOnEdge y p b, a - p⟫_ℝ = 0 := by
    rw [show closestOnEdge y p a - closestOnEdge y p b =
      (y - closestOnEdge y p b) - (y - closestOnEdge y p a) by abel,
      inner_sub_left, hnB.resolve_left hkn, hnA, sub_self]
  let t := max 0 (min 1 (edgeProjectionParam y p a))
  let s := max 0 (min 1 (edgeProjectionParam y p b))
  have hdiff : closestOnEdge y p a - closestOnEdge y p b = (t - s * k) • (a - p) := by
    simp only [closestOnEdge, AffineMap.lineMap_apply_module']
    change (t • (a - p) + p) - (s • (b - p) + p) = _
    rw [← hk, smul_smul, sub_smul, add_sub_add_right_eq_sub]
  rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_eq_zero] at horth
  have hnorm := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpa.symm))
  exact sub_eq_zero.mp (by rw [hdiff, horth.resolve_right hnorm, zero_smul])


private theorem mem_endpoints_of_notMem_openSegment {a b p : Plane}
    (hp : p ∈ segment ℝ a b) (hpo : p ∉ openSegment ℝ a b) :
    p = a ∨ p = b := by
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  by_cases h₀ : t = 0
  · exact Or.inl (by rw [h₀, AffineMap.lineMap_apply_zero])
  by_cases h₁ : t = 1
  · exact Or.inr (by rw [h₁, AffineMap.lineMap_apply_one])
  exfalso
  apply hpo
  rw [openSegment_eq_image_lineMap]
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 (fun h => h₀ h.symm), lt_of_le_of_ne ht.2 h₁⟩, rfl⟩

private theorem eventually_equal_contact_projections_of_disjoint_edges
    {P : Set Plane} (ho : IsOpen P) {x a b c d : Plane} (hx : x ∈ P)
    (hab : a ≠ b) (hcd : c ≠ d) (hedge : segment ℝ a b ⊆ frontier P)
    (hAB : Disjoint (openSegment ℝ a b) (segment ℝ c d))
    (hBA : Disjoint (openSegment ℝ c d) (segment ℝ a b))
    (he : closestOnEdge x a b = closestOnEdge x c d) :
    ∀ᶠ y in 𝓝 x, closestOnEdge y a b ∈ medialContacts P y →
      closestOnEdge y c d ∈ medialContacts P y →
      closestOnEdge y a b = closestOnEdge y c d := by
  let p := closestOnEdge x a b
  have hpA : p ∈ segment ℝ a b := closestOnEdge_mem _ _ _
  have hpB : p ∈ segment ℝ c d := by
    change closestOnEdge x a b ∈ segment ℝ c d
    rw [he]
    exact closestOnEdge_mem _ _ _
  have hxp : x ≠ p := fun h =>
    disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) (hedge hpA) (h ▸ hx)
  have hA := mem_endpoints_of_notMem_openSegment hpA
    (fun h => disjoint_left.mp hAB h hpB)
  have hB := mem_endpoints_of_notMem_openSegment hpB
    (fun h => disjoint_left.mp hBA h hpA)
  have orient {u v : Plane} (hne : u ≠ v) (he : p = u ∨ p = v) :
      ∃ w, p ≠ w ∧ ∀ y, closestOnEdge y u v = closestOnEdge y p w := by
    rcases he with h | h
    · exact ⟨v, h.symm ▸ hne, fun y => by rw [h]⟩
    · exact ⟨u, h.symm ▸ hne.symm, fun y => by rw [h]; exact closestOnEdge_rev y u v⟩
  obtain ⟨u, hpu, hu⟩ := orient hab hA
  obtain ⟨v, hpv, hv⟩ := orient hcd hB
  have h₁ : closestOnEdge x p u = p := (hu x).symm
  have h₂ : closestOnEdge x p v = p := (hv x).symm.trans he.symm
  filter_upwards [eventually_equal_contact_projections_of_shared_vertex
    (P := P) hxp hpu hpv h₁ h₂] with y hy
  simpa only [hu y, hv y] using hy

/-- Around any point in a Jordan polygon, different contacts of nearby
medial disks have a common positive separation. -/
theorem JordanPolygon.exists_local_medialContact_separation {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ P) :
    ∃ ε > 0, ∀ᶠ y in 𝓝 x, ∀ a ∈ medialContacts P y, ∀ b ∈ medialContacts P y,
      a ≠ b → ε ≤ dist a b := by
  classical
  obtain ⟨m, v, hm, _, hF, hneq, hdis⟩ := hp.exists_indexed_frontier
  let E (i : Fin m) := segment ℝ (v i.castSucc) (v i.succ)
  let f (i : Fin m) (y : Plane) := closestOnEdge y (v i.castSucc) (v i.succ)
  have hE (i : Fin m) : E i ⊆ frontier P := by
    rw [hF]
    exact subset_iUnion E i
  have hpos (ij : Fin m × Fin m) : ∃ ε > 0, ∀ᶠ y in 𝓝 x,
      f ij.1 y ∈ medialContacts P y → f ij.2 y ∈ medialContacts P y →
      f ij.1 y ≠ f ij.2 y → ε ≤ dist (f ij.1 y) (f ij.2 y) := by
    let i := ij.1
    let j := ij.2
    by_cases he : f i x = f j x
    · refine ⟨1, zero_lt_one, ?_⟩
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun y _ _ h => (h (congrArg (fun k => f k y) hij)).elim
      · have hev := eventually_equal_contact_projections_of_disjoint_edges hp.1 hx (hneq i)
          (hneq j) (hE i) (hdis i j hij) (hdis j i (fun h => hij h.symm)) he
        exact hev.mono fun y hy ha hb hn => (hn (hy ha hb)).elim
    · let ε := dist (f i x) (f j x) / 2
      have hd := dist_pos.mpr he
      have hf (k : Fin m) : Continuous (f k) :=
        (lipschitzWith_closestOnEdge (v k.castSucc) (v k.succ)).continuous
      have hc : Continuous (fun y => dist (f i y) (f j y)) := (hf i).dist (hf j)
      have hl : ∀ᶠ y in 𝓝 x, ε < dist (f i y) (f j y) :=
        hc.continuousAt (Ioi_mem_nhds (half_lt_self hd))
      exact ⟨ε, half_pos hd, hl.mono fun y hy _ _ _ => hy.le⟩
  choose ε hε hev using hpos
  have hmn : (range ε).Nonempty := ⟨ε (⟨0, by omega⟩, ⟨0, by omega⟩), mem_range_self _⟩
  obtain ⟨δ, hδ⟩ := (finite_range ε).isCompact.exists_isLeast hmn
  obtain ⟨ij, hδeq⟩ := hδ.1
  have hsv : ∀ᶠ y in 𝓝 x, ∀ ij : Fin m × Fin m,
      f ij.1 y ∈ medialContacts P y → f ij.2 y ∈ medialContacts P y →
      f ij.1 y ≠ f ij.2 y → ε ij ≤ dist (f ij.1 y) (f ij.2 y) := by
    classical
    exact (Filter.eventually_all_finite (Set.finite_univ : (univ : Set (Fin m × Fin m)).Finite)).mpr
      (fun ij _ => hev ij) |>.mono fun y hy ij => hy ij trivial
  refine ⟨δ, hδeq ▸ hε ij, ?_⟩
  filter_upwards [hsv] with y hy a ha b hb hne
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ ha.1)
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hF ▸ hb.1)
  have hea : a = f i y := medialContact_eq_closestOnEdge hp.1 ha (hE i) hi
  have heb : b = f j y := medialContact_eq_closestOnEdge hp.1 hb (hE j) hj
  rw [hea, heb]
  exact (hδ.2 (mem_range_self (i, j))).trans
    (hy (i, j) (hea ▸ ha) (heb ▸ hb) (fun h => hne (hea.trans (h.trans heb.symm))))


/-- Near a disk with two contacts, a family of disks with exactly two
contacts admits two continuous labels. The edge carrying a labelled
contact is allowed to change. -/
theorem JordanPolygon.exists_continuous_two_contact_labels {P T : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ P) (hxT : x ∈ T)
    (htwo : ∀ y ∈ T, ∃ a b : Plane, a ≠ b ∧ medialContacts P y = {a, b}) :
    ∃ δ > 0, ∃ a b : ↥(T ∩ ball x δ) → Plane, Continuous a ∧ Continuous b ∧
      ∀ y, a y ≠ b y ∧ medialContacts P y.val = {a y, b y} := by
  classical
  obtain ⟨a₀, b₀, hab₀, hC₀⟩ := htwo x hxT
  obtain ⟨s, hs, hsep⟩ := hp.exists_local_medialContact_separation hx
  let ε := min (dist a₀ b₀) s / 4
  have hmin : 0 < min (dist a₀ b₀) s := lt_min (dist_pos.mpr hab₀) hs
  have hε : 0 < ε := div_pos hmin (by norm_num)
  have hsmall : 2 * ε < s := by
    have h := min_le_right (dist a₀ b₀) s
    dsimp [ε]
    linarith
  have hgap : 3 * ε < dist a₀ b₀ := by
    have h := min_le_left (dist a₀ b₀) s
    dsimp [ε]
    linarith
  obtain ⟨η, hη, hupper⟩ := hp.exists_medialContacts_subset_neighborhood (x := x) hε
  obtain ⟨η', hη', hlocal⟩ := Metric.mem_nhds_iff.mp hsep
  let δ := min η η'
  have hδ : 0 < δ := lt_min hη hη'
  let V := T ∩ ball x δ
  have hcollect (y : V) : ∃ a b : Plane,
      a ∈ ball a₀ ε ∧ b ∈ ball b₀ ε ∧ a ≠ b ∧ medialContacts P y.val = {a, b} := by
    obtain ⟨a, b, hab, he⟩ := htwo y.val y.property.1
    have ha : a ∈ medialContacts P y.val := by rw [he]; simp
    have hb : b ∈ medialContacts P y.val := by rw [he]; simp
    have hyη : dist y.val x < η := (mem_ball.mp y.property.2).trans_le (min_le_left _ _)
    have hyη' : y.val ∈ ball x η' :=
      mem_ball.mpr ((mem_ball.mp y.property.2).trans_le (min_le_right _ _))
    have habsep := hlocal hyη' a ha b hb hab
    have hchoose {z : Plane} (hz : z ∈ medialContacts P y.val) :
        z ∈ ball a₀ ε ∨ z ∈ ball b₀ ε := by
      obtain ⟨w, hw, hzw⟩ := hupper hyη hz
      rw [hC₀] at hw
      rcases (mem_insert_iff.mp hw) with rfl | hw
      · exact Or.inl (mem_ball.mpr hzw)
      · have hw' := mem_singleton_iff.mp hw
        exact Or.inr (mem_ball.mpr (hw' ▸ hzw))
    have hcannot {z : Plane} (ha : a ∈ ball z ε) (hb : b ∈ ball z ε) : False := by
      have htri := dist_triangle a z b
      rw [dist_comm z b] at htri
      linarith [mem_ball.mp ha, mem_ball.mp hb]
    rcases hchoose ha with ha | ha <;> rcases hchoose hb with hb | hb
    · exact (hcannot ha hb).elim
    · exact ⟨a, b, ha, hb, hab, he⟩
    · exact ⟨b, a, hb, ha, (fun h => hab h.symm), he.trans (pair_comm _ _)⟩
    · exact (hcannot ha hb).elim
  choose a b ha hb hne he using hcollect
  have hcross {u v : Plane} (hu : u ∈ ball a₀ ε) (hv : v ∈ ball b₀ ε) :
      ε ≤ dist u v := by
    have htri₁ := dist_triangle a₀ u b₀
    have htri₂ := dist_triangle u v b₀
    rw [dist_comm a₀ u] at htri₁
    linarith [mem_ball.mp hu, mem_ball.mp hv]
  refine ⟨δ, hδ, a, b, ?_, ?_, fun y => ⟨hne y, he y⟩⟩
  · rw [continuous_iff_continuousAt]
    intro y
    apply Metric.continuousAt_iff.mpr
    intro κ hκ
    obtain ⟨η, hη, hlocal⟩ := hp.exists_medialContacts_subset_neighborhood (x := y.val)
      (lt_min hκ hε)
    refine ⟨η, hη, fun z hz => ?_⟩
    have hzA : a z ∈ medialContacts P z.val := by rw [he]; simp
    obtain ⟨w, hw, hd⟩ := hlocal (show dist z.val y.val < η from hz) hzA
    rw [he] at hw
    rcases mem_insert_iff.mp hw with h | h
    · exact (h ▸ hd).trans_le (min_le_left _ _)
    · have hh := mem_singleton_iff.mp h
      have hd' : dist (a z) (b y) < ε := (hh ▸ hd).trans_le (min_le_right _ _)
      exact ((hcross (ha z) (hb y)).not_gt hd').elim
  · rw [continuous_iff_continuousAt]
    intro y
    apply Metric.continuousAt_iff.mpr
    intro κ hκ
    obtain ⟨η, hη, hlocal⟩ := hp.exists_medialContacts_subset_neighborhood (x := y.val)
      (lt_min hκ hε)
    refine ⟨η, hη, fun z hz => ?_⟩
    have hzB : b z ∈ medialContacts P z.val := by rw [he]; simp
    obtain ⟨w, hw, hd⟩ := hlocal (show dist z.val y.val < η from hz) hzB
    rw [he] at hw
    rcases mem_insert_iff.mp hw with h | h
    · have hd' : dist (b z) (a y) < ε := (h ▸ hd).trans_le (min_le_right _ _)
      rw [dist_comm] at hd'
      exact ((hcross (ha y) (hb z)).not_gt hd').elim
    · have hh := mem_singleton_iff.mp h
      exact (hh ▸ hd).trans_le (min_le_left _ _)


/-- The local angular parametrization of the actual far arc needs only
two distinct contacts, even if their supporting edges change. -/
theorem exists_farArc_parameters_across_contact_switch {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {y}))
    (t₀ : ↥(medialAxis P \ {y})) (ht₀ : t₀ ∈ T)
    (htwo : ∀ t ∈ T, ∃ a b : Plane, a ≠ b ∧ medialContacts P t.val = {a, b}) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ U ⊆ T, U ∈ 𝓝[T] t₀ ∧ ∃ u₀ : U, u₀.val = t₀ ∧
      ∃ a : U → Plane, ∃ l u : U → ℝ, Continuous a ∧ Continuous l ∧ Continuous u ∧
        ∀ᶠ t in 𝓝 u₀, l t ≤ u t ∧
          e '' rootMedialFarArc hp hy hproper t.val =
            anglePoint (e t.val.val) (e (a t)) '' Icc (l t) (u t) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let X := ↥(medialAxis P \ {y})
  let A : Set Plane := (Subtype.val : X → Plane) '' T
  have ha₀ : t₀.val ∈ A := mem_image_of_mem _ ht₀
  have htwo' : ∀ u ∈ A, ∃ a b : Plane, a ≠ b ∧ medialContacts P u = {a, b} := by
    rintro _ ⟨t, ht, rfl⟩
    exact htwo t ht
  obtain ⟨δ, hδ, a, b, ha, hb, hlabel⟩ := hp.exists_continuous_two_contact_labels
    t₀.property.1.1 ha₀ htwo'
  let U : Set X := T ∩ (Subtype.val : X → Plane) ⁻¹' ball t₀.val δ
  have hU : U ∈ 𝓝[T] t₀ := by
    exact inter_mem_nhdsWithin T
      (continuous_subtype_val.continuousAt (Metric.ball_mem_nhds _ hδ))
  let u₀ : U := ⟨t₀, ht₀, mem_ball_self hδ⟩
  let f (t : U) : ↥(A ∩ ball t₀.val δ) :=
    ⟨t.val.val, mem_image_of_mem _ t.property.1, t.property.2⟩
  have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  obtain ⟨l, u, hl, hu, _, hparams⟩ := exists_locally_continuous_rootFarArc_parameters hp hy
    hproper U u₀ (ha.comp hf) (hb.comp hf) (fun t => (hlabel (f t)).2)
    (fun t h => (hlabel (f t)).1 h.symm)
  exact ⟨U, inter_subset_left, hU, u₀, rfl, a ∘ f, l, u, ha.comp hf, hl, hu, hparams⟩


set_option maxHeartbeats 450000 in
/-- At a point of the two-contact locus the actual far-arc maximum is
continuous through contact-edge switches, provided the fixed pole
avoids the far arcs under consideration. -/
theorem exists_continuousAt_rootFarArcSineMax_across_contact_switch {P : Set Plane}
    (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y})) (t₀ : ↥(medialAxis P \ {y})) (ht₀ : t₀ ∈ T)
    (htwo : ∀ t ∈ T, ∃ a b : Plane, a ≠ b ∧ medialContacts P t.val = {a, b})
    {q : ℂ} (hqu : q ≠ Complex.orthonormalBasisOneI.repr.symm y)
    (hq : ∀ t ∈ T, q ∉ Complex.orthonormalBasisOneI.repr.symm ''
      rootMedialFarArc hp hy hproper t) :
    ∃ U ⊆ T, U ∈ 𝓝[T] t₀ ∧ ∃ u₀ : U, u₀.val = t₀ ∧
      ContinuousAt (fun t : U => rootFarArcSineMax hp hy hproper q t.val) u₀ := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨U, hUT, hU, u₀, hu₀, a, l, u, ha, hl, hu, hparam⟩ :=
    exists_farArc_parameters_across_contact_switch hp hy hproper T t₀ ht₀ htwo
  let c (t : U) : Plane := t.val.val
  let F (t : U) := rootMedialFarArc hp hy hproper t.val
  let M (t : U) := rootFarArcSineMax hp hy hproper q t.val
  let g (t : U) (w : Plane) := bishopTangentSine (e y) q (e w) (Complex.I * (e w - e (c t)))
  have hc : Continuous c := continuous_subtype_val.comp continuous_subtype_val
  have hmax (t : U) : ∃ w ∈ F t, M t = g t w ∧ ∀ w' ∈ F t, g t w' ≤ M t := by
    have hy' : y ∈ medialAxis P \ {c t} := ⟨hy, fun h => t.val.property.2 h.symm⟩
    obtain ⟨w, hw, hm⟩ := exists_isMaxOn_bishopFarArcSine hp t.val.property.1 hy'
      hproper hqu (hq t.val (hUT t.property))
    have he : IsGreatest (g t '' F t) (g t w) := by
      refine ⟨mem_image_of_mem _ hw, ?_⟩
      rintro _ ⟨p, hp', rfl⟩
      exact hm hp'
    refine ⟨w, hw, he.csSup_eq, fun p hp' => ?_⟩
    change g t p ≤ sSup (g t '' F t)
    rw [he.csSup_eq]
    exact hm hp'
  refine ⟨U, hUT, hU, u₀, hu₀, ?_⟩
  change Filter.Tendsto M (𝓝 u₀) (𝓝 (M u₀))
  apply tendsto_order.mpr
  constructor
  · intro k hk
    obtain ⟨w, hw, he, _⟩ := hmax u₀
    obtain ⟨hlu, hF₀⟩ := hparam.self_of_nhds
    have hwE : e w ∈ anglePoint (e (c u₀)) (e (a u₀)) '' Icc (l u₀) (u u₀) := by
      rw [← hF₀]
      exact mem_image_of_mem e hw
    obtain ⟨θ, hθ, hew⟩ := hwE
    rw [← segment_eq_Icc hlu, segment_eq_image_lineMap] at hθ
    obtain ⟨s, hs, rfl⟩ := hθ
    let z (t : U) := anglePoint (e (c t)) (e (a t)) (AffineMap.lineMap (l t) (u t) s)
    have hz : Continuous z := by
      unfold z anglePoint
      simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
      fun_prop
    have hz₀ : z u₀ = e w := hew
    let Q (t : U) := (e y, q, z t, Complex.I * (z t - e (c t)))
    have hQ : Continuous Q := continuous_const.prodMk (continuous_const.prodMk
      (hz.prodMk (continuous_const.mul (hz.sub (e.continuous.comp hc)))))
    let S : Set (ℂ × ℂ × ℂ × ℂ) :=
      {p | p.2.1 ≠ p.1 ∧ p.2.2.1 ≠ p.2.1 ∧ p.2.2.2 ≠ 0}
    have hS : IsOpen S :=
      (isClosed_eq continuous_snd.fst continuous_fst).isOpen_compl.inter
      ((isClosed_eq continuous_snd.snd.fst continuous_snd.fst).isOpen_compl.inter
        (isClosed_eq continuous_snd.snd.snd continuous_const).isOpen_compl)
    have hQ₀ : Q u₀ ∈ S := by
      change q ≠ e y ∧ z u₀ ≠ q ∧ Complex.I * (z u₀ - e (c u₀)) ≠ 0
      rw [hz₀]
      refine ⟨hqu, fun heq => hq u₀.val (hUT u₀.property) ⟨w, hw, heq⟩,
        mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr ?_)⟩
      intro heq
      have hd := mem_sphere.mp hw.1
      rw [e.injective heq, dist_self] at hd
      exact (clearance_pos hp.1 hproper u₀.val.property.1.1).ne' hd.symm
    let G (t : U) := bishopTangentSine (e y) q (z t) (Complex.I * (z t - e (c t)))
    have hG : ContinuousAt G u₀ := by
      change ContinuousAt ((fun p : ℂ × ℂ × ℂ × ℂ =>
        bishopTangentSine p.1 p.2.1 p.2.2.1 p.2.2.2) ∘ Q) u₀
      exact ContinuousAt.comp
        (continuousOn_bishopTangentSine.continuousAt (hS.mem_nhds hQ₀)) hQ.continuousAt
    have hkG : k < G u₀ := by
      change k < bishopTangentSine (e y) q (z u₀) (Complex.I * (z u₀ - e (c u₀)))
      rw [hz₀]
      change k < g u₀ w
      rwa [← he]
    have hev : ∀ᶠ t in 𝓝 u₀, k < G t := hG (Ioi_mem_nhds hkG)
    filter_upwards [hparam, hev] with t ht hkt
    have hsample : z t ∈ e '' F t := by
      rw [ht.2, ← segment_eq_Icc ht.1]
      exact mem_image_of_mem _ (lineMap_mem_segment ℝ _ _ hs)
    obtain ⟨w', hw', he'⟩ := hsample
    obtain ⟨_, _, _, hupper⟩ := hmax t
    change k < bishopTangentSine (e y) q (z t) (Complex.I * (z t - e (c t))) at hkt
    rw [← he'] at hkt
    exact hkt.trans_le (hupper w' hw')
  · intro k hk
    have hclosed := isClosed_superlevel_rootFarArcSineMax hp hy hproper hqu U
      (fun t => hq t.val (hUT t.property)) k
    exact Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds (not_le.mpr hk))
      (fun t ht => lt_of_not_ge (show ¬ k ≤ M t from ht))


/-- The true maximum angle is continuous on the two-contact locus,
including at changes of the two supporting polygon edges. -/
theorem continuousOn_rootFarArcSineMax_of_two_contacts {P : Set Plane} (hp : JordanPolygon P)
    {y : Plane} (hy : y ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {y}))
    (htwo : ∀ t ∈ T, ∃ a b : Plane, a ≠ b ∧ medialContacts P t.val = {a, b})
    {q : ℂ} (hqu : q ≠ Complex.orthonormalBasisOneI.repr.symm y)
    (hq : ∀ t ∈ T, q ∉ Complex.orthonormalBasisOneI.repr.symm ''
      rootMedialFarArc hp hy hproper t) :
    ContinuousOn (rootFarArcSineMax hp hy hproper q) T := by
  intro t₀ ht₀
  obtain ⟨U, _, hU, u₀, rfl, hc⟩ :=
    exists_continuousAt_rootFarArcSineMax_across_contact_switch hp hy hproper
      T t₀ ht₀ htwo hqu hq
  exact ((continuousWithinAt_iff_continuousAt_domRestrict
    (rootFarArcSineMax hp hy hproper q) u₀.property).mpr hc).mono_of_mem_nhdsWithin hU


/-- The first stopping time on a path in the two-contact locus is
valid even if the contacts change supporting edges along the path. -/
theorem exists_first_rootFarArcSineMax_threshold_across_contact_switch
    {P : Set Plane} (hp : JordanPolygon P) {y : Plane} (hy : y ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {y}))
    (htwo : ∀ t ∈ T, ∃ a b : Plane, a ≠ b ∧ medialContacts P t.val = {a, b})
    {q : ℂ} (hqu : q ≠ Complex.orthonormalBasisOneI.repr.symm y)
    (hq : ∀ t ∈ T, q ∉ Complex.orthonormalBasisOneI.repr.symm ''
      rootMedialFarArc hp hy hproper t)
    {a b κ : ℝ} (hab : a ≤ b) {γ : ℝ → ↥(medialAxis P \ {y})}
    (hγ : ContinuousOn γ (Icc a b)) (hγT : MapsTo γ (Icc a b) T)
    (ha : rootFarArcSineMax hp hy hproper q (γ a) < κ)
    (hb : κ ≤ rootFarArcSineMax hp hy hproper q (γ b)) :
    let g (t : ℝ) := rootFarArcSineMax hp hy hproper q (γ t)
    ∃ t ∈ Ioc a b, g t = κ ∧ (∀ s ∈ Ico a t, g s < κ) ∧
      IsGreatest (g '' Icc a t) κ :=
  exists_first_angle_threshold hab
    ((continuousOn_rootFarArcSineMax_of_two_contacts hp hy hproper T htwo hqu hq).comp hγ hγT)
    ha hb

end

end Mo510489

