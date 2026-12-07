import Mo510489.MedialAxisMaximality
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Relative closedness of the polygonal medial axis

At an interior limit, two nearest points cannot merge. If they did, the
two supporting lines would pass through the common limit and be
perpendicular to the same nonzero radius, so the projections would
already coincide.
-/

namespace Mo510489

open Set Filter Metric
open scoped Topology InnerProductSpace
open OMA.S_mo_510489

noncomputable section

theorem continuous_closestOnEdge (a b : Plane) :
    Continuous (fun x => closestOnEdge x a b) := by
  unfold closestOnEdge edgeProjectionParam
  rw [show (fun x : Plane => AffineMap.lineMap a b
      (max 0 (min 1 (⟪x - a, b - a⟫_ℝ / ‖b - a‖ ^ 2)))) =
      (fun x : Plane => (max 0 (min 1 (⟪x - a, b - a⟫_ℝ / ‖b - a‖ ^ 2))) • (b - a) + a)
      from funext fun _ => AffineMap.lineMap_apply_module' _ _ _]
  fun_prop

private theorem inner_eq_zero_of_closestOnEdge_mem_open {x a b : Plane}
    (h : closestOnEdge x a b ∈ openSegment ℝ a b) :
    ⟪x - closestOnEdge x a b, b - a⟫_ℝ = 0 := by
  let p := closestOnEdge x a b
  change p ∈ openSegment ℝ a b at h
  rw [openSegment_eq_image_lineMap] at h
  obtain ⟨t, ht, he⟩ := h
  have hp : p = t • (b - a) + a := by rw [← he, AffineMap.lineMap_apply_module']
  have ha : ⟪x - p, a - p⟫_ℝ ≤ 0 := inner_le_zero_of_closestOnEdge x a b (left_mem_segment ℝ _ _)
  have hb : ⟪x - p, b - p⟫_ℝ ≤ 0 := inner_le_zero_of_closestOnEdge x a b (right_mem_segment ℝ _ _)
  have hap : a - p = (-t) • (b - a) := by rw [hp, neg_smul]; abel
  have hbp : b - p = (1 - t) • (b - a) := by rw [hp, sub_smul, one_smul]; abel
  rw [hap, real_inner_smul_right] at ha
  rw [hbp, real_inner_smul_right] at hb
  exact le_antisymm (nonpos_of_mul_nonpos_right hb (sub_pos.mpr ht.2))
    (nonneg_of_mul_nonpos_right ha (neg_lt_zero.mpr ht.1))

private theorem exists_dir_smul_of_mem_segment {a b p q : Plane}
    (hp : p ∈ segment ℝ a b) (hq : q ∈ segment ℝ a b) :
    ∃ s : ℝ, p - q = s • (b - a) := by
  rw [segment_eq_image_lineMap] at hp hq
  obtain ⟨s, _, rfl⟩ := hp
  obtain ⟨t, _, rfl⟩ := hq
  exact ⟨s - t, by simp only [AffineMap.lineMap_apply_module', sub_smul]; abel⟩

private theorem eq_of_orthogonal_projections_of_same_line {x a b c d y p q : Plane}
    (hab : a ≠ b) (hk : d - c ∈ Submodule.span ℝ ({b - a} : Set Plane))
    (hya : y ∈ segment ℝ a b) (hyc : y ∈ segment ℝ c d)
    (hp : p ∈ segment ℝ a b) (hq : q ∈ segment ℝ c d)
    (hip : ⟪x - p, b - a⟫_ℝ = 0) (hiq : ⟪x - q, d - c⟫_ℝ = 0) (hcd : c ≠ d) :
    p = q := by
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hk
  obtain ⟨s, hs⟩ := exists_dir_smul_of_mem_segment hp hya
  obtain ⟨t, ht⟩ := exists_dir_smul_of_mem_segment hq hyc
  have hk0 : k ≠ 0 := fun he => sub_ne_zero.mpr hcd.symm (by simpa [he] using hk.symm)
  have hq' : ⟪x - q, b - a⟫_ℝ = 0 := by
    rw [← hk, real_inner_smul_right] at hiq
    exact (mul_eq_zero.mp hiq).resolve_left hk0
  have hdiff : p - q = (s - t * k) • (b - a) := by
    rw [show p - q = (p - y) - (q - y) by abel, hs, ht, ← hk, smul_smul, sub_smul]
  have horth : ⟪p - q, b - a⟫_ℝ = 0 := by
    rw [show p - q = (x - q) - (x - p) by abel, inner_sub_left, hq', hip, sub_zero]
  rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq] at horth
  have hcoef := (mul_eq_zero.mp horth).resolve_right
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)))
  exact sub_eq_zero.mp (by rw [hdiff, hcoef, zero_smul])

private theorem eventually_ne_endpoint_of_ne_limit {f : Plane → Plane} (hf : Continuous f)
    {x b : Plane} {A : Set Plane} (hne : f x ≠ b) :
    ∀ᶠ y in 𝓝[A] x, f y ≠ b := by
  have he : ∀ᶠ y in 𝓝 x, f y ∈ ({b} : Set Plane)ᶜ :=
    hf.continuousAt.eventually
      (isClosed_singleton.isOpen_compl.mem_nhds (show f x ∈ ({b} : Set Plane)ᶜ from hne))
  exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ h => h

/-- The medial axis is closed relative to the interior of the polygon. -/
theorem medialAxis_mem_of_mem_closure_of_indexed_frontier {P : Set Plane}
    (ho : IsOpen P) (hproper : P ≠ univ) {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    (hne : ∀ i : Fin m, v i.castSucc ≠ v i.succ)
    {x : Plane} (hxP : x ∈ P) (hx : x ∈ closure (medialAxis P)) :
    x ∈ medialAxis P := by
  let p (i : Fin m) (y : Plane) := closestOnEdge y (v i.castSucc) (v i.succ)
  let edge (i : Fin m) := segment ℝ (v i.castSucc) (v i.succ)
  let l := 𝓝[medialAxis P] x
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hlim : Tendsto (fun y : Plane => y) l (𝓝 x) := nhdsWithin_le_nhds
  have hc (i : Fin m) : Continuous (p i) := continuous_closestOnEdge _ _
  have hmem (i : Fin m) (y : Plane) : p i y ∈ edge i := closestOnEdge_mem _ _ _
  have hpF (i : Fin m) (y : Plane) : p i y ∈ frontier P := hF.symm ▸ mem_iUnion.mpr ⟨i, hmem i y⟩
  have hc' : Continuous (clearance P) := continuous_infDist_pt Pᶜ
  have he : ∀ᶠ y in l, ∃ i j : Fin m, p i y ≠ p j y ∧
      dist y (p i y) = clearance P y ∧ dist y (p j y) = clearance P y := by
    have he : ∀ᶠ y in l, y ∈ medialAxis P := self_mem_nhdsWithin
    apply he.mono
    rintro y ⟨hy, a, ha, b, hb, hab⟩
    have lift {z : Plane} (hz : z ∈ medialContacts P y) : ∃ i, z = p i y := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ hz.1)
      refine ⟨i, medialContact_eq_closestOnEdge ho hz ?_ hi⟩
      exact fun z hz => hF.symm ▸ mem_iUnion.mpr ⟨i, hz⟩
    obtain ⟨i, hi⟩ := lift ha
    obtain ⟨j, hj⟩ := lift hb
    refine ⟨i, j, ?_, ?_, ?_⟩
    · rwa [← hi, ← hj]
    · rw [← hi, dist_comm]; exact mem_sphere.mp ha.2
    · rw [← hj, dist_comm]; exact mem_sphere.mp hb.2
  obtain ⟨i, hi'⟩ := frequently_exists.mp he.frequently
  obtain ⟨j, hf⟩ := frequently_exists.mp hi'
  have same_at_limit (k : Fin m)
      (hh : ∃ᶠ y in l, dist y (p k y) = clearance P y) :
      dist x (p k x) = clearance P x :=
    (isClosed_eq (continuous_id.dist (hc k)) hc').mem_of_frequently_of_tendsto hh hlim
  have hi := same_at_limit i (hf.mono fun _ h => h.2.1)
  have hj := same_at_limit j (hf.mono fun _ h => h.2.2)
  by_cases hab : p i x ≠ p j x
  · exact ⟨hxP, p i x, ⟨hpF i x, mem_sphere.mpr ((dist_comm _ _).trans hi)⟩,
      p j x, ⟨hpF j x, mem_sphere.mpr ((dist_comm _ _).trans hj)⟩, hab⟩
  · have hab := not_ne_iff.mp hab
    let a := p i x
    have hai : a ∈ edge i := hmem i x
    have haj : a ∈ edge j := by
      change p i x ∈ edge j
      rw [hab]
      exact hmem j x
    have hax : x ≠ a := by
      intro h
      have hr := clearance_pos ho hproper hxP
      change dist x a = clearance P x at hi
      rw [← h, dist_self] at hi
      linarith
    have no_overlap {y : Plane} (hneq : p i y ≠ p j y) (heq : dist y (p i y) = dist y (p j y)) :
        p i y ≠ a ∧ p j y ≠ a := by
      constructor
      · intro h
        rw [h] at heq
        exact (dist_closestOnEdge_lt haj (h.symm.trans_ne hneq)).ne heq.symm
      · intro h
        rw [h] at heq
        exact (dist_closestOnEdge_lt hai (h.symm.trans_ne hneq.symm)).ne heq
    have endpoint (k : Fin m) (q : Plane) (hq : q = v k.castSucc ∨ q = v k.succ)
        (hka : p k x = a) : ∀ᶠ y in l, p k y ≠ a → p k y ≠ q := by
      by_cases hq' : q = a
      · subst q
        exact Eventually.of_forall (fun _ h => h)
      · exact (eventually_ne_endpoint_of_ne_limit (A := medialAxis P) (hc k)
          (hka.trans_ne (Ne.symm hq'))).mono
          (fun _ h _ => h)
    have hop (k : Fin m) (hka : p k x = a) :
        ∀ᶠ y in l, p k y ≠ a → p k y ∈ openSegment ℝ (v k.castSucc) (v k.succ) := by
      filter_upwards [endpoint k _ (Or.inl rfl) hka, endpoint k _ (Or.inr rfl) hka] with y hleft hright hne'
      have h := hmem k y
      change p k y ∈ segment ℝ (v k.castSucc) (v k.succ) at h
      rw [← insert_endpoints_openSegment] at h
      exact (mem_insert_iff.mp ((mem_insert_iff.mp h).resolve_left (hleft hne'))).resolve_left (hright hne')
    have hfre : ∃ᶠ y in l,
        p i y ≠ p j y ∧ p i y ∈ openSegment ℝ (v i.castSucc) (v i.succ) ∧
          p j y ∈ openSegment ℝ (v j.castSucc) (v j.succ) := by
      refine ((hf.and_eventually (hop i rfl)).and_eventually (hop j hab.symm)).mono ?_
      rintro y ⟨⟨⟨h₀, h₁, h₂⟩, hl₁⟩, hl₂⟩
      have hn := no_overlap h₀ (h₁.trans h₂.symm)
      exact ⟨h₀, hl₁ hn.1, hl₂ hn.2⟩
    have ortho_at_limit (k : Fin m)
        (hh : ∃ᶠ y in l, p k y ∈ openSegment ℝ (v k.castSucc) (v k.succ)) :
        ⟪x - p k x, v k.succ - v k.castSucc⟫_ℝ = 0 := by
      have hcont : Continuous (fun y : Plane => ⟪y - p k y, v k.succ - v k.castSucc⟫_ℝ) := by
        fun_prop
      exact (isClosed_eq hcont continuous_const).mem_of_frequently_of_tendsto
        (hh.mono fun _ h => inner_eq_zero_of_closestOnEdge_mem_open h) hlim
    have hoi := ortho_at_limit i (hfre.mono fun _ h => h.2.1)
    have hoj := ortho_at_limit j (hfre.mono fun _ h => h.2.2)
    have hd : v j.succ - v j.castSucc ∈ Submodule.span ℝ ({v i.succ - v i.castSucc} : Set Plane) := by
      have : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩
      rw [← hab] at hoj
      exact Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
        (sub_ne_zero.mpr hax) (sub_ne_zero.mpr (hne i).symm) hoj hoi
    obtain ⟨y, hy, hiy, hjy⟩ := hfre.exists
    exact (hy (eq_of_orthogonal_projections_of_same_line (hne i) hd hai haj
      (hmem i y) (hmem j y) (inner_eq_zero_of_closestOnEdge_mem_open hiy)
      (inner_eq_zero_of_closestOnEdge_mem_open hjy) (hne j))).elim

end

end Mo510489
