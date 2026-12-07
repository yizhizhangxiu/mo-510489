import Mo510489.FilledQuadrants
import Mo510489.FrontierGraph

/-!
# Degrees of the grid frontier

A sample on each coordinate ray gives a bijection between occupied
frontier rays and the graph neighbors of a vertex.
-/

namespace Mo510489

open Set
open OMA.S_mo_510489

noncomputable section

private abbrev Ray := Fin 2 × Bool

private def rayPoint (p : Plane) (t : ℝ) (d : Ray) : Plane :=
  replaceCoordinate p d.1 (if d.2 then p d.1 + t else p d.1 - t)

private theorem rayPoint_same (p : Plane) (t : ℝ) (d : Ray) :
    rayPoint p t d d.1 = if d.2 then p d.1 + t else p d.1 - t := by simp [rayPoint]

private theorem rayPoint_other (p : Plane) (t : ℝ) (d : Ray) (j : Fin 2) (h : j ≠ d.1) :
    rayPoint p t d j = p j := by simp [rayPoint, h]

private theorem rayPoint_ne (p : Plane) {t : ℝ} (ht : 0 < t) (d : Ray) :
    rayPoint p t d d.1 ≠ p d.1 := by
  rw [rayPoint_same]
  cases d.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

private theorem exists_radius_below_grid_levels (L : Fin 2 → Finset ℝ) (p : Plane)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, 0 < t ∧ t < δ ∧ ∀ i, ∀ u ∈ L i, u ≠ p i → t < |u - p i| := by
  classical
  let D : Finset ℝ := Finset.univ.biUnion (fun i : Fin 2 => (L i).image (fun u => |u - p i|))
  let M := insert δ (D.filter (fun x => 0 < x))
  have hM : M.Nonempty := ⟨δ, Finset.mem_insert_self _ _⟩
  let m := M.min' hM
  have hm : 0 < m := by
    rcases Finset.mem_insert.mp (M.min'_mem hM) with h | h
    · rw [show m = δ from h]
      exact hδ
    · exact (Finset.mem_filter.mp h).2
  have hmδ : m ≤ δ := M.min'_le _ (Finset.mem_insert_self _ _)
  refine ⟨m / 2, by linarith, by linarith, fun i u hu hne => ?_⟩
  have huv : |u - p i| ∈ M := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hu⟩,
      abs_pos.mpr (sub_ne_zero.mpr hne)⟩)
  exact (half_lt_self hm).trans_le (M.min'_le _ huv)

private theorem rayPoint_no_intermediate_level {L : Fin 2 → Finset ℝ} {p : Plane} {t : ℝ}
    (ht : 0 < t) (hgap : ∀ i, ∀ u ∈ L i, u ≠ p i → t < |u - p i|) (d : Ray) :
    ∀ u ∈ L d.1, u ∈ uIcc (p d.1) (rayPoint p t d d.1) → u = p d.1 := by
  intro u hu hbetween
  by_contra hne
  have hdist := hgap d.1 u hu hne
  have hd : |u - p d.1| ≤ t := by
    rw [abs_le]
    rw [rayPoint_same, mem_uIcc] at hbetween
    rcases hbetween with h | h <;> by_cases hb : d.2 = true <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h <;>
      exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  exact hdist.not_ge hd

private theorem gridEdge_sample_at_endpoint {L : Fin 2 → Finset ℝ} {u v p : Plane} {t : ℝ}
    (he : IsGridEdge L u v) (hp : p = u ∨ p = v) (ht : 0 < t)
    (hgap : ∀ i, ∀ w ∈ L i, w ≠ p i → t < |w - p i|) :
    ∃! d : Ray, rayPoint p t d ∈ segment ℝ u v := by
  rcases he with ⟨hu, hv, i, huv, hs, _⟩
  have pick_axis (d : Ray) (hmem : rayPoint p t d ∈ segment ℝ u v) : d.1 = i := by
    by_contra hne
    have h := (segment_coordinate huv hs hmem).2 d.1 hne
    rcases hp with rfl | rfl
    · exact rayPoint_ne p ht d h
    · exact rayPoint_ne p ht d (h.trans (hs d.1 hne))
  have in_segment {q : Plane} (hq : q i ∈ Icc (u i) (v i))
      (hs' : ∀ j, j ≠ i → q j = u j) : q ∈ segment ℝ u v := by
    have hu' : replaceCoordinate q i (u i) = u := by
      ext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj, hs' j hj]
    have hv' : replaceCoordinate q i (v i) = v := by
      ext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj, hs' j hj, hs j hj]
    simpa only [hu', hv'] using mem_segment_of_coordinate_between huv hq
  rcases hp with rfl | rfl
  · refine ⟨(i, true), in_segment ?_ (fun j hj => rayPoint_other p t (i, true) j hj), ?_⟩
    · have h := hgap i (v i) (hv i) huv.ne'
      rw [abs_of_pos (sub_pos.mpr huv)] at h
      rw [rayPoint_same p t (i, true)]
      simp only [↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨j, b⟩ hj
      have heq := pick_axis (j, b) hj
      change j = i at heq
      subst j
      cases b
      · have h := (segment_coordinate huv hs hj).1.1
        rw [rayPoint_same p t (i, false)] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        linarith
      · rfl
  · refine ⟨(i, false), in_segment ?_ (fun j hj => (rayPoint_other p t (i, false) j hj).trans
      (hs j hj).symm), ?_⟩
    · have h := hgap i (u i) (hu i) huv.ne
      rw [abs_of_neg (sub_neg.mpr huv)] at h
      rw [rayPoint_same p t (i, false)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨j, b⟩ hj
      have heq := pick_axis (j, b) hj
      change j = i at heq
      subst j
      cases b
      · rfl
      · have h := (segment_coordinate huv hs hj).1.2
        rw [rayPoint_same p t (i, true)] at h
        simp only [↓reduceIte] at h
        linarith

private theorem neighbors_eq_of_shared_rayPoint {L : Fin 2 → Finset ℝ} {F : Set Plane}
    {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    (hF : F = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {p u v : frontierVertices edges} (hp : p.val ∈ gridVertices L)
    (hu : (frontierGraph edges).Adj p u) (hv : (frontierGraph edges).Adj p v)
    {t : ℝ} (ht : 0 < t) (hgap : ∀ i, ∀ w ∈ L i, w ≠ p.val i → t < |w - p.val i|)
    (d : Ray) (hqu : rayPoint p.val t d ∈ segment ℝ p.val u.val)
    (hqv : rayPoint p.val t d ∈ segment ℝ p.val v.val) : u = v := by
  let q := rayPoint p.val t d
  have hnear := rayPoint_no_intermediate_level ht hgap d
  have hqi : q d.1 ∉ L d.1 := fun h =>
    rayPoint_ne p.val ht d (hnear _ h right_mem_uIcc)
  obtain ⟨e, ⟨_, hgrid, hopen, _⟩, _⟩ := existsUnique_frontier_edge_of_nearby_point
    hedges hF hp (frontierGraph_adj_segment_subset hF hu hqu) hqi
    (fun j hj => rayPoint_other p.val t d j hj) hnear
  have determine {w : frontierVertices edges} (hw : (frontierGraph edges).Adj p w)
      (hqw : q ∈ segment ℝ p.val w.val) :
      e = (p.val, w.val) ∨ e = (w.val, p.val) := by
    have hne : p.val ≠ w.val := fun he => hw.1 (Subtype.ext he)
    have check (f : Plane × Plane) (hf : f ∈ edges) (hfne : f.1 ≠ f.2)
        (hqm : q ∈ segment ℝ f.1 f.2) : e = f := by
      have hg := (hedges f hf).resolve_left (fun h => hfne h.1)
      by_contra hn
      exact disjoint_left.mp (hgrid.disjoint_openSegment hg hn) hopen hqm
    rcases hw.2 with h | h
    · exact Or.inl (check _ h hne hqw)
    · rw [segment_symm] at hqw
      exact Or.inr (check _ h hne.symm hqw)
  apply Subtype.ext
  rcases determine hu hqu with he | he <;> rcases determine hv hqv with he' | he'
  · exact congrArg Prod.snd (he.symm.trans he')
  · exact (hu.1 (Subtype.ext (congrArg Prod.snd (he.symm.trans he')).symm)).elim
  · exact (hu.1 (Subtype.ext (congrArg Prod.fst (he.symm.trans he')).symm)).elim
  · exact congrArg Prod.fst (he.symm.trans he')

private def neighborSet_equiv_sampled_rays {L : Fin 2 → Finset ℝ} {F : Set Plane}
    {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    (hF : F = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {p : frontierVertices edges} (hp : p.val ∈ gridVertices L) {t : ℝ} (ht : 0 < t)
    (hgap : ∀ i, ∀ w ∈ L i, w ≠ p.val i → t < |w - p.val i|) :
    (frontierGraph edges).neighborSet p ≃ {d : Ray | rayPoint p.val t d ∈ F} := by
  classical
  have sample (w : (frontierGraph edges).neighborSet p) :
      ∃! d : Ray, rayPoint p.val t d ∈ segment ℝ p.val w.val.val := by
    have hw : (frontierGraph edges).Adj p w.val := w.property
    have hne : p.val ≠ w.val.val := fun h => hw.1 (Subtype.ext h)
    rcases hw.2 with h | h
    · exact gridEdge_sample_at_endpoint ((hedges _ h).resolve_left fun h' => hne h'.1)
        (Or.inl rfl) ht hgap
    · rw [segment_symm]
      exact gridEdge_sample_at_endpoint ((hedges _ h).resolve_left fun h' => hne.symm h'.1)
        (Or.inr rfl) ht hgap
  let f (w : (frontierGraph edges).neighborSet p) : {d : Ray | rayPoint p.val t d ∈ F} :=
    ⟨(sample w).exists.choose, frontierGraph_adj_segment_subset hF w.property
      (sample w).exists.choose_spec⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro u v h
    have hd := congrArg Subtype.val h
    change (sample u).exists.choose = (sample v).exists.choose at hd
    apply Subtype.ext
    exact neighbors_eq_of_shared_rayPoint hedges hF hp u.property v.property ht hgap _
      (sample u).exists.choose_spec (hd.symm ▸ (sample v).exists.choose_spec)
  · rintro ⟨d, hd⟩
    have hnear := rayPoint_no_intermediate_level ht hgap d
    have hqi : rayPoint p.val t d d.1 ∉ L d.1 := fun h =>
      rayPoint_ne p.val ht d (hnear _ h right_mem_uIcc)
    obtain ⟨e, ⟨he, hgrid, hopen, hend⟩, _⟩ := existsUnique_frontier_edge_of_nearby_point
      hedges hF hp hd hqi (fun j hj => rayPoint_other p.val t d j hj) hnear
    have hne : e.1 ≠ e.2 := by
      obtain ⟨_, _, i, hi, _, _⟩ := hgrid
      exact fun heq => hi.ne (congrArg (fun x : Plane => x i) heq)
    obtain ⟨u, v, hu, hv, huv⟩ := frontierGraph_edge he hne
    have hseg := openSegment_subset_segment ℝ e.1 e.2 hopen
    rw [← hu, ← hv] at hseg
    have hsome : ∃ w : (frontierGraph edges).neighborSet p,
        rayPoint p.val t d ∈ segment ℝ p.val w.val.val := by
      rcases hend with h | h
      · have hpu : p = u := Subtype.ext (h.trans hu.symm)
        subst u
        exact ⟨⟨v, huv⟩, hseg⟩
      · have hpv : p = v := Subtype.ext (h.trans hv.symm)
        subst v
        rw [segment_symm] at hseg
        exact ⟨⟨u, huv.symm⟩, hseg⟩
    obtain ⟨w, hw⟩ := hsome
    exact ⟨w, Subtype.ext ((sample w).unique (sample w).exists.choose_spec hw)⟩

private def quadrantRayTransition (a b c d : Bool) (r : Ray) : Bool :=
  if r.1 = 0 then (if r.2 then decide (b ≠ c) else decide (a ≠ d))
  else (if r.2 then decide (d ≠ c) else decide (a ≠ b))

private theorem card_quadrantRayTransition (a b c d : Bool) :
    (Finset.univ.filter fun r : Ray => quadrantRayTransition a b c d r = true).card =
      quadrantTransitionCount a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem rayTransition_of_occupancy {A B : Prop} {u v : Bool}
    (hu : u = true ↔ A) (hv : v = true ↔ B) : (¬ (A ↔ B)) ↔ decide (u ≠ v) = true := by
  rw [← hu, ← hv]
  cases u <;> cases v <;> decide

private theorem card_filled_frontier_samples {ι : Type*} {s : Finset ι}
    {p a : Plane} {c : ι → Plane} {r : ι → ℝ} {δ t : ℝ} {W : Set Plane}
    (hW : IsOpen W) (ht : 0 < t) (htδ : t < δ) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (hdesc : ∀ d z, InNearQuadrant p z δ d →
      (z ∈ W ↔ SquareUnionAdmitsQuadrant s p c r d))
    (hp : p ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ) :
    {d : Ray | rayPoint p t d ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ}.ncard =
      2 := by
  classical
  let occ (d : Fin 2 → Bool) := SquareUnionAdmitsQuadrant s p c r d
  let b₀ := decide (occ (quadrantSigns false false))
  let b₁ := decide (occ (quadrantSigns true false))
  let b₂ := decide (occ (quadrantSigns true true))
  let b₃ := decide (occ (quadrantSigns false true))
  have h₀ : b₀ = true ↔ occ (quadrantSigns false false) := decide_eq_true_iff
  have h₁ : b₁ = true ↔ occ (quadrantSigns true false) := decide_eq_true_iff
  have h₂ : b₂ = true ↔ occ (quadrantSigns true true) := decide_eq_true_iff
  have h₃ : b₃ = true ↔ occ (quadrantSigns false true) := decide_eq_true_iff
  have hδ := ht.trans htδ
  have compare {d : Fin 2 → Bool} {j i : Fin 2} {b u v : Bool}
      (hji : j ≠ i) (hs : d j = b) (hu : u = true ↔ occ d)
      (hv : v = true ↔ occ (flip d i)) :
      (rayPoint p t (j, b) ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ) ↔
        decide (u ≠ v) = true := by
    have hi := rayPoint_other p t (j, b) i hji.symm
    have hbox : rayPoint p t (j, b) ∈ nearHalfBox p δ d i := by
      apply mem_nearHalfBox_of_ray hδ hi
      intro k hk
      have hjk : k = j := by
        fin_cases k <;> fin_cases j <;> fin_cases i <;> simp_all
      subst k
      rw [hs, show rayPoint p t (j, b) j = if b then p j + t else p j - t from
        rayPoint_same p t (j, b)]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨by linarith, by linarith⟩
    exact (filled_frontier_ray_iff hW hδ hr hgen hdesc hp hbox hi).trans
      (rayTransition_of_occupancy hu hv)
  have flip_first (x y : Bool) : flip (quadrantSigns x y) 0 = quadrantSigns (!x) y := by
    funext i
    fin_cases i <;> simp [flip, quadrantSigns]
  have flip_second (x y : Bool) : flip (quadrantSigns x y) 1 = quadrantSigns x (!y) := by
    funext i
    fin_cases i <;> simp [flip, quadrantSigns]
  let B := Finset.univ.filter (fun d : Ray => quadrantRayTransition b₀ b₁ b₂ b₃ d = true)
  have hB : {d : Ray | rayPoint p t d ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ} =
      (B : Set Ray) := by
    ext ⟨j, b⟩
    simp only [B, mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases j <;> cases b
    · exact compare (i := 1) (by decide) rfl h₀ (by simpa [flip_second] using h₃)
    · exact compare (i := 1) (by decide) rfl h₁ (by simpa [flip_second] using h₂)
    · exact compare (i := 0) (by decide) rfl h₀ (by simpa [flip_first] using h₁)
    · exact compare (i := 0) (by decide) rfl h₃ (by simpa [flip_first] using h₂)
  rw [hB, ncard_coe_finset, card_quadrantRayTransition]
  exact filled_frontier_transition_count hW hδ hr hgen hdesc hp _ _ _ _ h₀ h₁ h₂ h₃

/-- Every vertex in the finite graph of the filled square frontier has
degree two, including vertices listed as degenerate segments. -/
theorem frontierGraph_degree_two_of_square_union {ι : Type*} (s : Finset ι)
    (c : ι → Plane) (r : ι → ℝ) (a : Plane) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    {L : Fin 2 → Finset ℝ} {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    (hF : frontier (closure (connectedComponentIn (closure (⋃ j ∈ s, openSquare (c j) (r j)))ᶜ a))ᶜ =
      ⋃ e ∈ edges, segment ℝ e.1 e.2) :
    ∀ p, ((frontierGraph edges).neighborSet p).ncard = 2 := by
  classical
  intro p
  have hvertex : p.val ∈ edges.biUnion (fun e => {e.1, e.2}) := p.property
  obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.mp hvertex
  have hends : e.1 ∈ gridVertices L ∧ e.2 ∈ gridVertices L := by
    rcases hedges e he with ⟨h, hg⟩ | hg
    · exact ⟨hg, h ▸ hg⟩
    · exact ⟨hg.1, hg.2.1⟩
  have hpseg : p.val ∈ gridVertices L ∧ p.val ∈ segment ℝ e.1 e.2 := by
    rcases Finset.mem_insert.mp hpe with h | h
    · rw [h]
      exact ⟨hends.1, left_mem_segment ℝ _ _⟩
    · rw [Finset.mem_singleton.mp h]
      exact ⟨hends.2, right_mem_segment ℝ _ _⟩
  have hp := hF.symm ▸ (mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨he, hpseg.2⟩⟩ :
    p.val ∈ ⋃ e ∈ edges, segment ℝ e.1 e.2)
  obtain ⟨δ, hδ, hdesc⟩ := exists_near_quadrant_description s p.val c r hr
  obtain ⟨t, ht, htδ, hgap⟩ := exists_radius_below_grid_levels L p.val hδ
  rw [Set.ncard_congr' (neighborSet_equiv_sampled_rays hedges hF hpseg.1 ht hgap)]
  exact card_filled_frontier_samples
    (isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_openSquare (c j) (r j))
    ht htδ hr hgen hdesc hp

/-- Every compact subset of a simply connected open set has a relatively
compact filled enclosure with a two-regular grid frontier. -/
theorem exists_relativelyCompact_cycle_frontier_enclosure
    {U K : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (V : Set Plane) (L : Fin 2 → Finset ℝ) (edges : Finset (Plane × Plane)),
      IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      IsConnected V ∧ IsConnected (closure V)ᶜ ∧ closure (closure V)ᶜ = Vᶜ ∧
      (∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2) ∧
      frontier V = (⋃ e ∈ edges, segment ℝ e.1 e.2) ∧
      (∀ p, ((frontierGraph edges).neighborSet p).ncard = 2) ∧
      (∃ p, ∃ w : (frontierGraph edges).Walk p p, w.IsCycle) := by
  classical
  obtain ⟨V, L, edges, ho, hKV, hc, hVU, _, hgrid, hF, s, hr, hgen, _, hW, _, _, a, ha, hV⟩ :=
    exists_relativelyCompact_segment_frontier_enclosure hU hsc hK hKU
  obtain ⟨hcon, hext⟩ := connected_filled_square_union s Prod.fst Prod.snd a hr hgen hW.isConnected ha
  have hVcon : IsConnected V := hV.symm ▸ hcon
  have hEcon : IsConnected (closure V)ᶜ := by
    rw [hV, hext]
    exact isConnected_connectedComponentIn_iff.mpr ha
  have hregular : closure (closure V)ᶜ = Vᶜ := by
    rw [show Vᶜ = closure (connectedComponentIn (closure (⋃ j ∈ s, openSquare j.1 j.2))ᶜ a)
      from by rw [hV, compl_compl]]
    rw [hV, hext]
  have hd : ∀ p, ((frontierGraph edges).neighborSet p).ncard = 2 := by
    rw [hV] at hF
    exact frontierGraph_degree_two_of_square_union s Prod.fst Prod.snd a hr hgen hgrid hF
  have hproper : V ≠ univ := by
    obtain ⟨x, hx⟩ := hEcon.nonempty
    exact fun h => hx (subset_closure (h ▸ mem_univ x))
  obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr ⟨hVcon.nonempty, hproper⟩
  rw [hF] at hx
  obtain ⟨e, he⟩ := mem_iUnion.mp hx
  obtain ⟨he, _⟩ := mem_iUnion.mp he
  let p : frontierVertices edges := ⟨e.1, Finset.mem_biUnion.mpr ⟨e, he, by simp⟩⟩
  have hp : ((frontierGraph edges).neighborSet p).Nonempty := by
    by_contra hn
    simpa [Set.not_nonempty_iff_eq_empty.mp hn] using hd p
  obtain ⟨q, hq⟩ := hp
  obtain ⟨w, hw, _⟩ := frontierGraph_exists_component_cycle (fun _ _ => hd _) hq
  exact ⟨V, L, edges, ho, hKV, hc, hVU, hVcon, hEcon, hregular, hgrid, hF, hd, p, w, hw⟩

/-- A graph cycle yields a cyclic list of distinct vertices in the plane.
The interior of each straight edge avoids the entirety of every other edge. -/
theorem frontierCycle_indexed_segments {L : Fin 2 → Finset ℝ} {F : Set Plane}
    {edges : Finset (Plane × Plane)}
    (hedges : ∀ e ∈ edges, (e.1 = e.2 ∧ e.1 ∈ gridVertices L) ∨ IsGridEdge L e.1 e.2)
    (hF : F = ⋃ e ∈ edges, segment ℝ e.1 e.2)
    {p : frontierVertices edges} {w : (frontierGraph edges).Walk p p} (hw : w.IsCycle) :
    ∃ v : Fin (w.length + 1) → Plane,
      3 ≤ w.length ∧ v 0 = v (Fin.last w.length) ∧ Function.Injective (v ∘ Fin.castSucc) ∧
      (∀ i, v i = (w.getVert i.val).val) ∧
      (∀ i : Fin w.length, v i.castSucc ≠ v i.succ ∧ segment ℝ (v i.castSucc) (v i.succ) ⊆ F) ∧
      ∀ i j : Fin w.length, i ≠ j →
        Disjoint (openSegment ℝ (v i.castSucc) (v i.succ)) (segment ℝ (v j.castSucc) (v j.succ)) := by
  let v (i : Fin (w.length + 1)) := (w.getVert i.val).val
  refine ⟨v, hw.three_le_length, ?_, ?_, fun _ => rfl, ?_, ?_⟩
  · exact congrArg Subtype.val (w.getVert_zero.trans w.getVert_length.symm)
  · intro i j he
    apply Fin.ext
    exact hw.getVert_injOn' (by change i.val ≤ w.length - 1; omega)
      (by change j.val ≤ w.length - 1; omega) (Subtype.ext he)
  · intro i
    have ha := w.adj_getVert_succ i.isLt
    exact ⟨fun h => ha.1 (Subtype.ext h), frontierGraph_adj_segment_subset hF ha⟩
  · intro i j hij
    let V := frontierVertices edges
    have ordered (k : Fin w.length) :
        ∃ (e : V × V), IsGridEdge L e.1.val e.2.val ∧
          (e = (w.getVert k.val, w.getVert (k.val + 1)) ∨
            e = (w.getVert (k.val + 1), w.getVert k.val)) := by
      have ha := w.adj_getVert_succ k.isLt
      have hne : (w.getVert k.val).val ≠ (w.getVert (k.val + 1)).val :=
        fun h => ha.1 (Subtype.ext h)
      rcases ha.2 with h | h
      · exact ⟨_, (hedges _ h).resolve_left (fun h' => hne h'.1), Or.inl rfl⟩
      · exact ⟨_, (hedges _ h).resolve_left (fun h' => hne.symm h'.1), Or.inr rfl⟩
    obtain ⟨e, he, heq⟩ := ordered i
    obtain ⟨f, hf, hfq⟩ := ordered j
    have hne : (e.1.val, e.2.val) ≠ (f.1.val, f.2.val) := by
      intro hpair
      have hEF : e = f :=
        Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) (Subtype.ext (congrArg Prod.snd hpair))
      have getEdge (k : Fin w.length) (z : V × V)
          (hz : z = (w.getVert k.val, w.getVert (k.val + 1)) ∨
            z = (w.getVert (k.val + 1), w.getVert k.val)) :
          w.edges[k.val]'(by simp) = s(z.1, z.2) := by
        rw [SimpleGraph.Walk.getElem_edges]
        rcases hz with rfl | rfl
        · rfl
        · exact Sym2.eq_swap
      have helem := (getEdge i e heq).trans (hEF ▸ (getEdge j f hfq).symm)
      exact hij (Fin.ext (hw.edges_nodup.getElem_inj_iff.mp helem))
    have hdis := he.disjoint_openSegment hf hne
    change Disjoint (openSegment ℝ (w.getVert i.val).val (w.getVert (i.val + 1)).val)
      (segment ℝ (w.getVert j.val).val (w.getVert (j.val + 1)).val)
    rcases heq with rfl | rfl <;> rcases hfq with rfl | rfl
    · exact hdis
    · rwa [segment_symm]
    · rwa [openSegment_symm]
    · rwa [openSegment_symm, segment_symm]

end

end Mo510489
