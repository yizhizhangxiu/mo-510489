import Mo510489.MedialAxisClipping
import Mo510489.MedialAxisBoundary

/-!
# The finite embedded graph of the closed medial axis

The clipped bisectors supply a finite set of vertices and finitely many
embedded arcs. An arc's interior is disjoint from the vertices and
the interiors of the other arcs.
-/

namespace Mo510489

open Set Metric Filter
open scoped Topology
open OMA.S_mo_510489

noncomputable section

private theorem closure_image_Ioo_eq_image_Icc {f : ℝ → Plane} (hf : Continuous f)
    {a b : ℝ} (hab : a < b) : closure (f '' Ioo a b) = f '' Icc a b := by
  apply subset_antisymm
  · exact closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image hf).isClosed
  · rw [← closure_Ioo hab.ne]
    exact image_closure_subset_closure_image hf

/-- The closure of a polygonal medial axis has a finite embedded graph
description by vertices and closed arcs. The medial axis itself has the
same open arcs and the vertices that lie in the domain. -/
theorem JordanPolygon.exists_medialAxis_embedded_graph_with_quadratic {P : Set Plane} (hp : JordanPolygon P)
    (selected : Finset Plane := ∅) :
    ∃ (J : Type) (f : J → ℝ → Plane) (a b : J → ℝ) (vertices : Finset Plane),
      Finite J ∧
      (∀ j, Continuous (f j) ∧ Function.Injective (f j) ∧ a j < b j ∧
        f j (a j) ∈ vertices ∧ f j (b j) ∈ vertices) ∧
      (∀ j, Disjoint (f j '' Ioo (a j) (b j)) (vertices : Set Plane)) ∧
      Pairwise (fun i j => Disjoint (f i '' Ioo (a i) (b i)) (f j '' Ioo (a j) (b j))) ∧
      medialAxis P = ((vertices : Set Plane) ∩ P) ∪ ⋃ j : J, f j '' Ioo (a j) (b j) ∧
      (closure (medialAxis P) = (vertices : Set Plane) ∪ ⋃ j : J, f j '' Icc (a j) (b j)) ∧
      (∀ x ∈ selected, x ∈ medialAxis P → x ∈ vertices) ∧
      ∀ j, HasQuadraticParam (f j) := by
  classical
  obtain ⟨I, f, cuts, points, cells, hfin, hf, hbounded, hdis, hrep, hcut, hquad⟩ :=
    hp.exists_medialAxis_disjoint_interval_pieces_refining_with_quadratic selected
  let J := {j : I × Finset ℝ // j.2 ∈ cells j.1 ∧ (signInterval (cuts j.1) j.2).Nonempty}
  have hJ : Finite J := by
    apply Finite.of_injective (fun j : J => (⟨j.val.1, ⟨j.val.2, j.property.1⟩⟩ : Σ i, cells i))
    intro i j h
    apply Subtype.ext
    have h₁ := congrArg Sigma.fst h
    have h₂ := congrArg (fun x : Σ i, cells i => x.2.val) h
    exact Prod.ext h₁ h₂
  let g (j : J) := f j.val.1
  have hInterval (j : J) :=
    exists_Ioo_eq_signInterval (Finset.mem_powerset.mp ((hf j.val.1).2.2.2 j.property.1))
      j.property.2 (hbounded j.val.1 j.val.2 j.property.1)
  choose a ha b hb hab hI using hInterval
  let W : Set Plane := ⋃ i : I, f i '' (points i : Set ℝ)
  let V : Set Plane := W ∪ range (fun j => g j (a j)) ∪ range (fun j => g j (b j))
  have hWfin : W.Finite := finite_iUnion (fun i => (points i).finite_toSet.image _)
  have hVfin : V.Finite := (hWfin.union (finite_range _)).union (finite_range _)
  let vertices := hVfin.toFinset
  have hvertices : (vertices : Set Plane) = V := hVfin.coe_toFinset
  have hfixed : W ⊆ medialAxis P := by
    rw [hrep]
    rintro x hx
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, t, Or.inl ht, rfl⟩
  have hmed : medialAxis P = W ∪ ⋃ j : J, g j '' Ioo (a j) (b j) := by
    rw [hrep]
    ext x
    constructor
    · intro hx
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
      rcases ht with ht | ht
      · exact Or.inl (mem_iUnion.mpr ⟨i, t, ht, rfl⟩)
      · obtain ⟨c, hci⟩ := mem_iUnion.mp ht
        obtain ⟨hc, hct⟩ := mem_iUnion.mp hci
        let j : J := ⟨(i, c), hc, ⟨t, hct⟩⟩
        exact Or.inr (mem_iUnion.mpr ⟨j, t, hI j ▸ hct, rfl⟩)
    · rintro (hx | hx)
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨i, t, Or.inl ht, rfl⟩
      · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨j.val.1, t,
          Or.inr (mem_iUnion.mpr ⟨j.val.2, mem_iUnion.mpr ⟨j.property.1, (hI j).symm ▸ ht⟩⟩), rfl⟩
  have hopen (j : J) : g j '' Ioo (a j) (b j) ⊆ medialAxis P := by
    rw [hmed]
    exact fun _ hx => Or.inr (mem_iUnion.mpr ⟨j, hx⟩)
  have hclosed (j : J) : closure (g j '' Ioo (a j) (b j)) = g j '' Icc (a j) (b j) :=
    closure_image_Ioo_eq_image_Icc (hf j.val.1).2.1 (hab j)
  have hVclosure : V ⊆ closure (medialAxis P) := by
    rintro x ((hx | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact subset_closure (hfixed hx)
    · apply closure_mono (hopen j)
      rw [hclosed]
      exact mem_image_of_mem _ ⟨le_rfl, (hab j).le⟩
    · apply closure_mono (hopen j)
      rw [hclosed]
      exact mem_image_of_mem _ ⟨(hab j).le, le_rfl⟩
  have hpoint (j : J) (i : I) {t : ℝ} (ht : t ∈ cuts i) :
      f i t ∉ g j '' Ioo (a j) (b j) := by
    by_cases heq : j.val.1 = i
    · rintro ⟨s, hs, hst⟩
      have hst' : f i s = f i t := by simpa only [g, heq] using hst
      have he := (hf i).1 hst'
      subst s
      have hs' : t ∈ signInterval (cuts j.val.1) j.val.2 := (hI j).symm ▸ hs
      exact notMem_cuts_of_mem_signInterval hs' (heq.symm ▸ ht)
    · exact fun hmem => disjoint_left.mp (hdis j.val.1 i heq j.val.2 j.property.1)
        ((hI j).symm ▸ hmem) (mem_range_self t)
  refine ⟨J, g, a, b, vertices, hJ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    change Continuous (g j) ∧ Function.Injective (g j) ∧ a j < b j ∧
      g j (a j) ∈ (vertices : Set Plane) ∧ g j (b j) ∈ (vertices : Set Plane)
    rw [hvertices]
    exact ⟨(hf j.val.1).2.1, (hf j.val.1).1, hab j, Or.inl (Or.inr (mem_range_self j)),
      Or.inr (mem_range_self j)⟩
  · intro j
    rw [hvertices]
    apply disjoint_left.mpr
    rintro x hx ((hx' | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx'
      exact hpoint j i ((hf i).2.2.1 ht) hx
    · exact hpoint j i.val.1 (ha i) hx
    · exact hpoint j i.val.1 (hb i) hx
  · intro i j hij
    rw [← hI i, ← hI j]
    by_cases hidx : i.val.1 = j.val.1
    · have hcell : i.val.2 ≠ j.val.2 :=
        fun he => hij (Subtype.ext (Prod.ext hidx he))
      have hci := Finset.mem_powerset.mp ((hf i.val.1).2.2.2 i.property.1)
      have hcj := Finset.mem_powerset.mp ((hf j.val.1).2.2.2 j.property.1)
      apply disjoint_left.mpr
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hts⟩
      have hts' : f i.val.1 t = f i.val.1 s := by simpa only [g, ← hidx] using hts
      have he := (hf i.val.1).1 hts'
      subst t
      exact disjoint_left.mp (disjoint_signInterval hci (hidx.symm ▸ hcj) hcell) hs (hidx.symm ▸ ht)
    · exact (hdis i.val.1 j.val.1 hidx _ i.property.1).mono_right (image_subset_range _ _)
  · rw [hvertices]
    apply subset_antisymm
    · intro x hx
      rw [hmed] at hx
      rcases hx with hx | hx
      · exact Or.inl ⟨Or.inl (Or.inl hx), (hfixed hx).1⟩
      · exact Or.inr hx
    · rintro x (⟨hx, hxP⟩ | hx)
      · obtain ⟨m, v, _, _, hF, hne, _⟩ := hp.exists_indexed_frontier
        have hproper : P ≠ univ := fun h => hp.2.1.isCompact_closure.ne_univ (by rw [h, closure_univ])
        exact medialAxis_mem_of_mem_closure_of_indexed_frontier hp.1 hproper hF hne hxP (hVclosure hx)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact hopen j hj
  · rw [hvertices]
    apply subset_antisymm
    · apply closure_minimal
      · rw [hmed]
        rintro x (hx | hx)
        · exact Or.inl (Or.inl (Or.inl hx))
        · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
          exact Or.inr (mem_iUnion.mpr ⟨j, image_mono Ioo_subset_Icc_self hj⟩)
      · exact hVfin.isClosed.union (isClosed_iUnion_of_finite fun j =>
          (isCompact_Icc.image (hf j.val.1).2.1).isClosed)
    · rintro x (hx | hx)
      · exact hVclosure hx
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact closure_mono (hopen j) ((hclosed j).symm ▸ hj)
  · intro x hx hm
    rw [hmed] at hm
    rcases hm with hxW | hxArc
    · change x ∈ (vertices : Set Plane)
      rw [hvertices]
      exact Or.inl (Or.inl hxW)
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hxArc
      exact (hpoint j j.val.1 (hcut j.val.1 t hx) (mem_image_of_mem _ ht)).elim
  · intro j
    exact hquad j.val.1

private theorem ray_initial_subset_of_left_endpoint {A : Set Plane} {x d : Plane}
    (hd : d ≠ 0) (hray : ∀ᶠ y in 𝓝 x, y ∈ A → ∃ t : ℝ, 0 < t ∧ y = x + t • d)
    {f : ℝ → Plane} {a b : ℝ} (hf : Continuous f) (hab : a < b) (hfa : f a = x)
    (hmed : f '' Ioo a b ⊆ A) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Ioo 0 R, x + (r / ‖d‖) • d ∈ f '' Ioo a b := by
  have hfc : Tendsto f (𝓝 a) (𝓝 x) := hfa ▸ hf.continuousAt.tendsto
  have hloc : ∀ᶠ s in 𝓝 a, f s ∈ A → ∃ t : ℝ, 0 < t ∧ f s = x + t • d :=
    hfc.eventually hray
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hloc
  let c := a + min (ε / 2) ((b - a) / 2)
  have hac : a < c := by dsimp [c]; linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))]
  have hcb : c < b := by dsimp [c]; linarith [min_le_right (ε / 2) ((b - a) / 2)]
  have hstep : c - a < ε := by dsimp [c]; linarith [min_le_left (ε / 2) ((b - a) / 2)]
  have hlocal (s : ℝ) (hs : s ∈ Ioc a c) : ∃ t : ℝ, 0 < t ∧ f s = x + t • d :=
    hball (show s ∈ ball a ε by
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2])
      (hmed (mem_image_of_mem f ⟨hs.1, hs.2.trans_lt hcb⟩))
  let g := fun s => dist (f s) x
  have hg : Continuous g := hf.dist continuous_const
  have hga : g a = 0 := by simp [g, hfa]
  obtain ⟨t, ht, hc⟩ := hlocal c ⟨hac, le_rfl⟩
  have hdistance {s : ℝ} {u : ℝ} (hu : 0 < u) (he : f s = x + u • d) : g s = u * ‖d‖ := by
    simp [g, he, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hu]
  refine ⟨g c, hdistance ht hc ▸ mul_pos ht (norm_pos_iff.mpr hd), ?_⟩
  intro r hr
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hac.le hg.continuousOn
    (show r ∈ Icc (g a) (g c) by rw [hga]; exact ⟨hr.1.le, hr.2.le⟩)
  have hsa : a < s := by
    refine lt_of_le_of_ne hs.1 ?_
    intro h
    exact hr.1.ne (by rwa [← h, hga] at he)
  obtain ⟨u, hu, hu'⟩ := hlocal s ⟨hsa, hs.2⟩
  have hcoef : r / ‖d‖ = u := (div_eq_iff (norm_ne_zero_iff.mpr hd)).mpr
    (he.symm.trans (hdistance hu hu'))
  exact ⟨s, ⟨hsa, hs.2.trans_lt hcb⟩, by rw [hu', hcoef]⟩
theorem JordanPolygon.exists_medialAxis_embedded_graph {P : Set Plane} (hp : JordanPolygon P)
    (selected : Finset Plane := ∅) :
    ∃ (J : Type) (f : J → ℝ → Plane) (a b : J → ℝ) (vertices : Finset Plane),
      Finite J ∧
      (∀ j, Continuous (f j) ∧ Function.Injective (f j) ∧ a j < b j ∧
        f j (a j) ∈ vertices ∧ f j (b j) ∈ vertices) ∧
      (∀ j, Disjoint (f j '' Ioo (a j) (b j)) (vertices : Set Plane)) ∧
      Pairwise (fun i j => Disjoint (f i '' Ioo (a i) (b i)) (f j '' Ioo (a j) (b j))) ∧
      medialAxis P = ((vertices : Set Plane) ∩ P) ∪ ⋃ j : J, f j '' Ioo (a j) (b j) ∧
      (closure (medialAxis P) = (vertices : Set Plane) ∪ ⋃ j : J, f j '' Icc (a j) (b j)) ∧
      ∀ x ∈ selected, x ∈ medialAxis P → x ∈ vertices := by
  obtain ⟨J, f, a, b, vertices, hfin, hf, hv, hd, hmed, hclosure, hs, _⟩ :=
    hp.exists_medialAxis_embedded_graph_with_quadratic selected
  exact ⟨J, f, a, b, vertices, hfin, hf, hv, hd, hmed, hclosure, hs⟩

/-- Every continuous arc ending at a point and locally constrained to a
positive ray contains an initial interval of that ray. -/
theorem ray_initial_subset_of_endpoint {A : Set Plane} {x d : Plane}
    (hd : d ≠ 0) (hray : ∀ᶠ y in 𝓝 x, y ∈ A → ∃ t : ℝ, 0 < t ∧ y = x + t • d)
    {f : ℝ → Plane} {a b : ℝ} (hf : Continuous f) (hab : a < b)
    (hx : f a = x ∨ f b = x) (hmed : f '' Ioo a b ⊆ A) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Ioo 0 R, x + (r / ‖d‖) • d ∈ f '' Ioo a b := by
  rcases hx with h | h
  · exact ray_initial_subset_of_left_endpoint hd hray hf hab h hmed
  · have he : (fun t : ℝ => f (-t)) '' Ioo (-b) (-a) = f '' Ioo a b := by
      ext y
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨-s, ⟨neg_lt_neg hs.2, neg_lt_neg hs.1⟩, by simp⟩
    rw [← he] at hmed ⊢
    exact ray_initial_subset_of_left_endpoint hd hray (hf.comp continuous_neg) (neg_lt_neg hab)
      (by simpa using h) hmed

/-- The finite embedded graph can be chosen so that each vertex outside the
polygon is incident to exactly one arc. -/
theorem JordanPolygon.exists_medialAxis_embedded_graph_with_boundary_leaves_with_quadratic {P : Set Plane}
    (hp : JordanPolygon P) (selected : Finset Plane := ∅) :
    ∃ (J : Type) (f : J → ℝ → Plane) (a b : J → ℝ) (vertices : Finset Plane),
      Finite J ∧
      (∀ j, Continuous (f j) ∧ Function.Injective (f j) ∧ a j < b j ∧
        f j (a j) ∈ vertices ∧ f j (b j) ∈ vertices) ∧
      (∀ j, Disjoint (f j '' Ioo (a j) (b j)) (vertices : Set Plane)) ∧
      Pairwise (fun i j => Disjoint (f i '' Ioo (a i) (b i)) (f j '' Ioo (a j) (b j))) ∧
      medialAxis P = ((vertices : Set Plane) ∩ P) ∪ ⋃ j : J, f j '' Ioo (a j) (b j) ∧
      closure (medialAxis P) = (vertices : Set Plane) ∪ ⋃ j : J, f j '' Icc (a j) (b j) ∧
      (∀ x ∈ selected, x ∈ medialAxis P → x ∈ vertices) ∧
      (∀ x ∈ vertices, x ∉ P → ∃! j, f j (a j) = x ∨ f j (b j) = x) ∧
      ∀ j, HasQuadraticParam (f j) := by
  obtain ⟨J, f, a, b, vertices, hfin, hf, hdisV, hdis, hmed, hclosure, hsel, hquad⟩ :=
    hp.exists_medialAxis_embedded_graph_with_quadratic selected
  refine ⟨J, f, a, b, vertices, hfin, hf, hdisV, hdis, hmed, hclosure, hsel, ?_, hquad⟩
  intro x hx hxP
  have hclosed (j : J) : IsClosed (f j '' Icc (a j) (b j)) :=
    (isCompact_Icc.image (hf j).1).isClosed
  have hVclosed : IsClosed ((vertices : Set Plane) ∩ P) :=
    ((vertices.finite_toSet.inter_of_left P).isClosed)
  have hcover : closure (medialAxis P) ⊆ ((vertices : Set Plane) ∩ P) ∪ ⋃ j, f j '' Icc (a j) (b j) := by
    apply closure_minimal ?_ (hVclosed.union (isClosed_iUnion_of_finite hclosed))
    rw [hmed]
    exact union_subset_union_right _ (iUnion_mono fun _ => image_mono Ioo_subset_Icc_self)
  have hxC : x ∈ closure (medialAxis P) := hclosure.symm ▸ Or.inl hx
  have hxe := hcover hxC
  rcases hxe with hxe | hxe
  · exact (hxP hxe.2).elim
  obtain ⟨j, s, hs, hsj⟩ := mem_iUnion.mp hxe
  have hends : f j (a j) = x ∨ f j (b j) = x := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · exact Or.inl (h ▸ hsj)
    rcases lt_or_eq_of_le hs.2 with h' | h'
    · exact (disjoint_left.mp (hdisV j) ⟨s, ⟨h, h'⟩, hsj⟩ hx).elim
    · exact Or.inr (h' ▸ hsj)
  refine ⟨j, hends, ?_⟩
  intro i hi
  by_contra hij
  obtain ⟨d, hd, hray⟩ := hp.exists_positiveRay_of_medialAxis_boundary hxC hxP
  have hin (k : J) : f k '' Ioo (a k) (b k) ⊆ medialAxis P := by
    rw [hmed]
    exact fun _ hz => Or.inr (mem_iUnion.mpr ⟨k, hz⟩)
  obtain ⟨Ri, hRi, hi'⟩ := ray_initial_subset_of_endpoint hd hray (hf i).1 (hf i).2.2.1 hi (hin i)
  obtain ⟨Rj, hRj, hj'⟩ := ray_initial_subset_of_endpoint hd hray (hf j).1 (hf j).2.2.1 hends (hin j)
  let r := min Ri Rj / 2
  have hr : 0 < r := half_pos (lt_min hRi hRj)
  have hr' := half_lt_self (lt_min hRi hRj)
  exact disjoint_left.mp (hdis hij) (hi' r ⟨hr, hr'.trans_le (min_le_left _ _)⟩)
    (hj' r ⟨hr, hr'.trans_le (min_le_right _ _)⟩)

theorem JordanPolygon.exists_medialAxis_embedded_graph_with_boundary_leaves {P : Set Plane}
    (hp : JordanPolygon P) (selected : Finset Plane := ∅) :
    ∃ (J : Type) (f : J → ℝ → Plane) (a b : J → ℝ) (vertices : Finset Plane),
      Finite J ∧
      (∀ j, Continuous (f j) ∧ Function.Injective (f j) ∧ a j < b j ∧
        f j (a j) ∈ vertices ∧ f j (b j) ∈ vertices) ∧
      (∀ j, Disjoint (f j '' Ioo (a j) (b j)) (vertices : Set Plane)) ∧
      Pairwise (fun i j => Disjoint (f i '' Ioo (a i) (b i)) (f j '' Ioo (a j) (b j))) ∧
      medialAxis P = ((vertices : Set Plane) ∩ P) ∪ ⋃ j : J, f j '' Ioo (a j) (b j) ∧
      closure (medialAxis P) = (vertices : Set Plane) ∪ ⋃ j : J, f j '' Icc (a j) (b j) ∧
      (∀ x ∈ selected, x ∈ medialAxis P → x ∈ vertices) ∧
      ∀ x ∈ vertices, x ∉ P → ∃! j, f j (a j) = x ∨ f j (b j) = x := by
  obtain ⟨J, f, a, b, vertices, hfin, hf, hv, hd, hmed, hclosure, hs, hleaf, _⟩ :=
    hp.exists_medialAxis_embedded_graph_with_boundary_leaves_with_quadratic selected
  exact ⟨J, f, a, b, vertices, hfin, hf, hv, hd, hmed, hclosure, hs, hleaf⟩

end

end Mo510489


