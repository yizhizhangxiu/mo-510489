import Mo510489.GridQuadrants
import Mo510489.GridBoundary

/-!
# Quadrants and the exterior component

Adjacent empty quadrants communicate through an open half-box. This allows
the quadrant labels of a square neighborhood to be transferred through filling.
-/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489
open scoped Topology

/-- Reverse the sign in one coordinate. -/
def flip (d : Fin 2 → Bool) (i : Fin 2) : Fin 2 → Bool :=
  Function.update d i (!d i)

private def halfInterval (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) (i j : Fin 2) : Set ℝ :=
  if j = i then Ioo (p j - δ) (p j + δ)
  else if d j then Ioo (p j) (p j + δ) else Ioo (p j - δ) (p j)

/-- Neighboring quadrants and the open ray between them. -/
def nearHalfBox (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) (i : Fin 2) : Set Plane :=
  ⋂ j : Fin 2, (fun z : Plane => z j) ⁻¹' halfInterval p δ d i j

theorem mem_nearHalfBox_of_ray {p q : Plane} {δ : ℝ} {d : Fin 2 → Bool} {i : Fin 2}
    (hδ : 0 < δ) (hi : q i = p i)
    (hside : ∀ j, j ≠ i → if d j then q j ∈ Ioo (p j) (p j + δ)
      else q j ∈ Ioo (p j - δ) (p j)) : q ∈ nearHalfBox p δ d i := by
  apply mem_iInter.mpr
  intro j
  change q j ∈ halfInterval p δ d i j
  by_cases h : j = i
  · subst j
    rw [halfInterval, if_pos rfl, hi]
    exact ⟨by linarith, by linarith⟩
  · rw [halfInterval, if_neg h]
    have hj := hside j h
    cases hd : d j <;> simpa only [hd, Bool.false_eq_true, ↓reduceIte] using hj

private theorem isOpen_nearHalfBox (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) (i : Fin 2) :
    IsOpen (nearHalfBox p δ d i) := by
  apply isOpen_iInter_of_finite
  intro j
  apply IsOpen.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j)
  unfold halfInterval
  split
  · exact isOpen_Ioo
  · split <;> exact isOpen_Ioo

private theorem convex_nearHalfBox (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) (i : Fin 2) :
    Convex ℝ (nearHalfBox p δ d i) := by
  apply convex_iInter
  intro j
  have h : Convex ℝ (halfInterval p δ d i j) := by
    unfold halfInterval
    split
    · exact convex_Ioo _ _
    · split <;> exact convex_Ioo _ _
  exact h.linear_preimage (EuclideanSpace.projₗ j)

private theorem openMap_coordinate (i : Fin 2) :
    IsOpenMap (fun z : Plane => z i) :=
  (isOpenMap_eval i).comp (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isOpenMap

private theorem inNearQuadrant_subset_halfBox {p z : Plane} {δ : ℝ}
    {d : Fin 2 → Bool} (i : Fin 2) (hz : InNearQuadrant p z δ d) :
    z ∈ nearHalfBox p δ d i := by
  apply mem_iInter.mpr
  intro j
  change z j ∈ halfInterval p δ d i j
  by_cases hji : j = i
  · subst j
    rw [halfInterval, if_pos rfl]
    have hi := hz i
    cases h : d i <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hi <;>
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · rw [halfInterval, if_neg hji]
    exact (by cases h : d j <;> simpa [h, mem_Ioo] using hz j)

private theorem nearHalfBox_flip (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) (i : Fin 2) :
    nearHalfBox p δ (flip d i) i = nearHalfBox p δ d i := by
  unfold nearHalfBox
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp [halfInterval]
  · simp [halfInterval, flip, hj]

private theorem nearHalfBox_cases {p z : Plane} {δ : ℝ} {d : Fin 2 → Bool} {i : Fin 2}
    (hz : z ∈ nearHalfBox p δ d i) (hne : z i ≠ p i) :
    InNearQuadrant p z δ d ∨ InNearQuadrant p z δ (flip d i) := by
  have hcoord (j : Fin 2) := mem_iInter.mp hz j
  have hcentral := hcoord i
  change z i ∈ halfInterval p δ d i i at hcentral
  rw [halfInterval, if_pos rfl] at hcentral
  have hother (j : Fin 2) (hj : j ≠ i) := hcoord j
  have hcase (f : Fin 2 → Bool) (hf : ∀ j, j ≠ i → f j = d j)
      (hs : if f i then p i < z i ∧ z i < p i + δ else p i - δ < z i ∧ z i < p i) :
      InNearQuadrant p z δ f := by
    intro j
    by_cases hj : j = i
    · subst j
      exact hs
    · have h := hother j hj
      change z j ∈ halfInterval p δ d i j at h
      rw [halfInterval, if_neg hj] at h
      rw [hf j hj]
      cases hd : d j <;> simpa [hd, mem_Ioo] using h
  rcases lt_or_gt_of_ne hne with hl | hr
  · cases hd : d i
    · exact Or.inl (hcase d (fun _ _ => rfl) (by simpa [hd] using And.intro hcentral.1 hl))
    · exact Or.inr (hcase (flip d i) (fun j hj => by simp [flip, hj])
        (by simpa [flip, hd] using And.intro hcentral.1 hl))
  · cases hd : d i
    · exact Or.inr (hcase (flip d i) (fun j hj => by simp [flip, hj])
        (by simpa [flip, hd] using And.intro hr hcentral.2))
    · exact Or.inl (hcase d (fun _ _ => rfl) (by simpa [hd] using And.intro hr hcentral.2))

private theorem nearHalfBox_subset_compl_closure {W : Set Plane}
    {p : Plane} {δ : ℝ} {d : Fin 2 → Bool} {i : Fin 2} (hW : IsOpen W)
    (h₁ : ∀ z, InNearQuadrant p z δ d → z ∉ W)
    (h₂ : ∀ z, InNearQuadrant p z δ (flip d i) → z ∉ W) :
    nearHalfBox p δ d i ⊆ (closure W)ᶜ := by
  have hO := isOpen_nearHalfBox p δ d i
  have hDense : Dense {z : Plane | z i ≠ p i} := (dense_compl_singleton (p i)).preimage
    (openMap_coordinate i)
  have hdis : Disjoint (nearHalfBox p δ d i) W := by
    apply Set.disjoint_left.mpr
    intro z hz hzW
    obtain ⟨u, ⟨hu, huW⟩, hne⟩ :=
      hDense.inter_open_nonempty _ (hO.inter hW) ⟨z, hz, hzW⟩
    rcases nearHalfBox_cases hu hne with h | h
    · exact h₁ u h huW
    · exact h₂ u h huW
  have hc : closure W ⊆ (nearHalfBox p δ d i)ᶜ :=
    closure_minimal hdis.symm.subset_compl_right hO.isClosed_compl
  exact fun z hz hcl => hc hcl hz

/-- The open half-box between two empty quadrants is in the same component
of the complement of the closed square neighborhood. -/
theorem adjacent_empty_quadrants_in_same_component {W : Set Plane}
    {p x : Plane} {δ : ℝ} {d : Fin 2 → Bool} (i : Fin 2)
    (hW : IsOpen W) (hx : InNearQuadrant p x δ d)
    (h₁ : ∀ z, InNearQuadrant p z δ d → z ∉ W)
    (h₂ : ∀ z, InNearQuadrant p z δ (Function.update d i (!d i)) → z ∉ W) :
    nearHalfBox p δ d i ⊆ connectedComponentIn (closure W)ᶜ x :=
  (convex_nearHalfBox p δ d i).isPreconnected.subset_connectedComponentIn
    (inNearQuadrant_subset_halfBox i hx) (nearHalfBox_subset_compl_closure hW h₁ h₂)

private theorem nearQuadrant_nonempty (p : Plane) {δ : ℝ} (hδ : 0 < δ)
    (d : Fin 2 → Bool) : ∃ z, InNearQuadrant p z δ d := by
  refine ⟨WithLp.toLp 2 (fun i => if d i then p i + δ / 2 else p i - δ / 2), ?_⟩
  intro i
  change (if d i then p i < (if d i then p i + δ / 2 else p i - δ / 2) ∧
    (if d i then p i + δ / 2 else p i - δ / 2) < p i + δ
    else p i - δ < (if d i then p i + δ / 2 else p i - δ / 2) ∧
    (if d i then p i + δ / 2 else p i - δ / 2) < p i)
  cases d i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

private theorem bool_not_eq_of_ne {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

private theorem empty_near_quadrants_share_component {ι : Type*} {s : Finset ι}
    {p x y : Plane} {c : ι → Plane} {r : ι → ℝ} {δ : ℝ} {W : Set Plane}
    (hW : IsOpen W) (hδ : 0 < δ) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (hdesc : ∀ d z, InNearQuadrant p z δ d →
      (z ∈ W ↔ SquareUnionAdmitsQuadrant s p c r d))
    {d e : Fin 2 → Bool} (hx : InNearQuadrant p x δ d) (hy : InNearQuadrant p y δ e)
    (hd : ¬ SquareUnionAdmitsQuadrant s p c r d) (he : ¬ SquareUnionAdmitsQuadrant s p c r e) :
    y ∈ connectedComponentIn (closure W)ᶜ x := by
  have hmiss {f} (hf : ¬ SquareUnionAdmitsQuadrant s p c r f) :
      ∀ z, InNearQuadrant p z δ f → z ∉ W := fun z hz hw => hf ((hdesc f z hz).mp hw)
  have adjacent {f : Fin 2 → Bool} (i : Fin 2) {u v : Plane}
      (hu : InNearQuadrant p u δ f) (hv : InNearQuadrant p v δ (flip f i))
      (hf : ¬ SquareUnionAdmitsQuadrant s p c r f)
      (hg : ¬ SquareUnionAdmitsQuadrant s p c r (flip f i)) :
      v ∈ connectedComponentIn (closure W)ᶜ u := by
    apply adjacent_empty_quadrants_in_same_component i hW hu (hmiss hf) (hmiss hg)
    rw [← nearHalfBox_flip p δ f i]
    exact inNearQuadrant_subset_halfBox i hv
  by_cases h₀ : d 0 = e 0
  · by_cases h₁ : d 1 = e 1
    · have hde : d = e := by funext j; fin_cases j; exacts [h₀, h₁]
      subst e
      exact nearQuadrant_subset_component_of_unoccupied hx (hmiss hd) hy
    · have hef : flip d 1 = e := by
        funext j
        fin_cases j
        · simpa [flip] using h₀
        · simpa [flip] using bool_not_eq_of_ne h₁
      subst e
      exact adjacent 1 hx hy hd he
  · by_cases h₁ : d 1 = e 1
    · have hef : flip d 0 = e := by
        funext j
        fin_cases j
        · simpa [flip] using bool_not_eq_of_ne h₀
        · simpa [flip] using h₁
      subst e
      exact adjacent 0 hx hy hd he
    · have hleft : flip (flip d 0) 1 = e := by
        funext j
        fin_cases j
        · simpa [flip] using bool_not_eq_of_ne h₀
        · simpa [flip] using bool_not_eq_of_ne h₁
      have hright : flip (flip d 1) 0 = e := by
        funext j
        fin_cases j
        · simpa [flip] using bool_not_eq_of_ne h₀
        · simpa [flip] using bool_not_eq_of_ne h₁
      have hback : flip (flip d 0) 0 = d := by
        funext j
        fin_cases j <;> simp [flip]
      have bridge (i j : Fin 2) (hij : flip (flip d i) j = e)
          (hf : ¬ SquareUnionAdmitsQuadrant s p c r (flip d i)) :
          y ∈ connectedComponentIn (closure W)ᶜ x := by
        obtain ⟨z, hz⟩ := nearQuadrant_nonempty p hδ (flip d i)
        have hxz := adjacent i hx hz hd hf
        rw [connectedComponentIn_eq hxz]
        exact adjacent j hz (hij ▸ hy) hf (hij ▸ he)
      by_cases hf : SquareUnionAdmitsQuadrant s p c r (flip d 0)
      · apply bridge 1 0 hright
        intro hg
        apply no_opposite_blocked_quadrants hr hgen 0
          (show flip d 0 0 ≠ flip d 1 0 by simp [flip]) hf hg
        · change ¬ SquareUnionAdmitsQuadrant s p c r (flip (flip d 0) 0)
          rwa [hback]
        · change ¬ SquareUnionAdmitsQuadrant s p c r (flip (flip d 1) 0)
          rwa [hright]
      · exact bridge 0 1 hleft hf

private theorem exists_near_quadrant_in_open {E : Set Plane} {p : Plane} {δ : ℝ}
    (hδ : 0 < δ) (hE : IsOpen E) (hpE : p ∈ closure E) :
    ∃ d z, InNearQuadrant p z δ d ∧ z ∈ E := by
  have hδball : (ball p δ ∩ E).Nonempty := mem_closure_iff_nhds.mp hpE _ (ball_mem_nhds p hδ)
  have hDense (i : Fin 2) : Dense {z : Plane | z i ≠ p i} :=
    (dense_compl_singleton (p i)).preimage (openMap_coordinate i)
  have hopen (i : Fin 2) : IsOpen {z : Plane | z i ≠ p i} :=
    isClosed_singleton.isOpen_compl.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i)
  obtain ⟨z, ⟨hzball, hzE⟩, hz₀, hz₁⟩ := ((hDense 0).inter_of_isOpen_right (hDense 1)
    (hopen 1)).inter_open_nonempty _ (isOpen_ball.inter hE) hδball
  refine ⟨fun i => decide (p i < z i), z, ?_, hzE⟩
  intro i
  have hne : z i ≠ p i := by fin_cases i; exacts [hz₀, hz₁]
  have hi : dist (z i) (p i) < δ :=
    (PiLp.dist_apply_le z p i).trans_lt (mem_ball.mp hzball)
  rw [Real.dist_eq, abs_lt] at hi
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [decide_eq_false (not_lt_of_ge h.le), Bool.false_eq_true, ↓reduceIte]
    exact ⟨by linarith [hi.1], h⟩
  · simp only [decide_eq_true h, ↓reduceIte]
    exact ⟨h, by linarith [hi.2]⟩

/-- At a boundary point after filling, every empty quadrant is in the exterior
component and every occupied quadrant is in the filled open set. -/
theorem filled_frontier_quadrants {ι : Type*} {s : Finset ι}
    {p a : Plane} {c : ι → Plane} {r : ι → ℝ} {δ : ℝ} {W : Set Plane}
    (hW : IsOpen W) (hδ : 0 < δ) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (hdesc : ∀ d z, InNearQuadrant p z δ d →
      (z ∈ W ↔ SquareUnionAdmitsQuadrant s p c r d))
    (hp : p ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ)
    {d : Fin 2 → Bool} {z : Plane} (hz : InNearQuadrant p z δ d) :
    (z ∈ (closure (connectedComponentIn (closure W)ᶜ a))ᶜ ↔
      SquareUnionAdmitsQuadrant s p c r d) ∧
    (z ∈ connectedComponentIn (closure W)ᶜ a ↔
      ¬ SquareUnionAdmitsQuadrant s p c r d) := by
  let E := connectedComponentIn (closure W)ᶜ a
  have he : E ⊆ (closure W)ᶜ := connectedComponentIn_subset _ _
  have heW : E ⊆ Wᶜ := he.trans (compl_subset_compl.mpr subset_closure)
  have hcl : closure E ⊆ Wᶜ := closure_minimal heW hW.isClosed_compl
  have hE : z ∈ E ↔ ¬ SquareUnionAdmitsQuadrant s p c r d := by
    refine ⟨fun h hd => heW h ((hdesc d z hz).mpr hd), fun hd => ?_⟩
    have hpE : p ∈ closure E := by
      change p ∈ frontier (closure E)ᶜ at hp
      rw [frontier_compl] at hp
      simpa only [closure_closure] using frontier_subset_closure hp
    obtain ⟨f, u, hu, huE⟩ := exists_near_quadrant_in_open hδ
      isClosed_closure.isOpen_compl.connectedComponentIn hpE
    have hf : ¬ SquareUnionAdmitsQuadrant s p c r f :=
      fun h => heW huE ((hdesc f u hu).mpr h)
    change z ∈ connectedComponentIn (closure W)ᶜ a
    rw [connectedComponentIn_eq huE]
    exact empty_near_quadrants_share_component hW hδ hr hgen hdesc hu hz hf hd
  refine ⟨⟨?_, fun hd hc => hcl hc ((hdesc d z hz).mpr hd)⟩, hE⟩
  exact fun hin => not_not.mp (fun hd => hin (subset_closure (hE.mpr hd)))

private theorem ray_mem_closure_quadrant {p q : Plane} {δ : ℝ} {d : Fin 2 → Bool}
    {i : Fin 2} (hδ : 0 < δ) (hq : q ∈ nearHalfBox p δ d i) (hqi : q i = p i) :
    q ∈ closure {z | InNearQuadrant p z δ d} := by
  obtain ⟨x, hx⟩ := nearQuadrant_nonempty p hδ d
  apply closure_mono (t := {z | InNearQuadrant p z δ d})
    (s := openSegment ℝ q x) _ (segment_subset_closure_openSegment (left_mem_segment ℝ q x))
  rw [openSegment_eq_image_lineMap]
  rintro z ⟨t, ht, rfl⟩
  intro j
  have hxj := hx j
  have hseg : (AffineMap.lineMap q x t) j = (1 - t) * q j + t * x j := by
    rw [AffineMap.lineMap_apply_module]
    rfl
  by_cases hji : j = i
  · subst j
    rw [hseg, hqi]
    cases hd : d i <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hxj ⊢ <;>
      constructor <;> nlinarith only [ht.1, ht.2, hδ, hxj.1, hxj.2,
        mul_pos ht.1 (sub_pos.mpr hxj.1), mul_pos ht.1 (sub_pos.mpr hxj.2),
        mul_pos (sub_pos.mpr ht.2) hδ]
  · have hqj := mem_iInter.mp hq j
    change q j ∈ halfInterval p δ d i j at hqj
    rw [halfInterval, if_neg hji] at hqj
    rw [hseg]
    cases hd : d j <;> simp only [hd, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at hxj hqj ⊢ <;>
      constructor <;> nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hqj.1),
        mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hqj.2),
        mul_pos ht.1 (sub_pos.mpr hxj.1), mul_pos ht.1 (sub_pos.mpr hxj.2)]

/-- A point on an open coordinate ray is on the filled frontier precisely
when the quadrants next to it have different occupancy. -/
theorem filled_frontier_ray_iff {ι : Type*} {s : Finset ι}
    {p q a : Plane} {c : ι → Plane} {r : ι → ℝ} {δ : ℝ} {W : Set Plane}
    (hW : IsOpen W) (hδ : 0 < δ) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (hdesc : ∀ d z, InNearQuadrant p z δ d →
      (z ∈ W ↔ SquareUnionAdmitsQuadrant s p c r d))
    (hp : p ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ)
    {d : Fin 2 → Bool} {i : Fin 2} (hq : q ∈ nearHalfBox p δ d i) (hqi : q i = p i) :
    q ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ ↔
      ¬ (SquareUnionAdmitsQuadrant s p c r d ↔ SquareUnionAdmitsQuadrant s p c r (flip d i)) := by
  let E := connectedComponentIn (closure W)ᶜ a
  let V : Set Plane := (closure E)ᶜ
  have hE : IsOpen E := isClosed_closure.isOpen_compl.connectedComponentIn
  have hV : IsOpen V := isClosed_closure.isOpen_compl
  have hside {f : Fin 2 → Bool} {z : Plane} (hz : InNearQuadrant p z δ f) :=
    filled_frontier_quadrants hW hδ hr hgen hdesc hp hz
  have hq₁ := ray_mem_closure_quadrant hδ hq hqi
  have hq₂ : q ∈ closure {z | InNearQuadrant p z δ (flip d i)} :=
    ray_mem_closure_quadrant hδ ((nearHalfBox_flip p δ d i).symm ▸ hq) hqi
  change q ∈ frontier V ↔ _
  rw [frontier_eq_closure_inter_closure]
  have occupies {f : Fin 2 → Bool} (hf : SquareUnionAdmitsQuadrant s p c r f) :
      {z | InNearQuadrant p z δ f} ⊆ V := fun _ hz => (hside hz).1.mpr hf
  have empty {f : Fin 2 → Bool} (hf : ¬ SquareUnionAdmitsQuadrant s p c r f) :
      {z | InNearQuadrant p z δ f} ⊆ E := fun _ hz => (hside hz).2.mpr hf
  constructor
  · intro hf hab
    by_cases hd : SquareUnionAdmitsQuadrant s p c r d
    · have hn : q ∈ V := nearHalfBox_subset_compl_closure hE
        (fun z hz he => occupies hd hz (subset_closure he))
        (fun z hz he => occupies (hab.mp hd) hz (subset_closure he)) hq
      exact (closure_minimal (Subset.rfl : Vᶜ ⊆ Vᶜ) hV.isClosed_compl hf.2) hn
    · have he := empty (mt hab.mpr hd)
      have hn : q ∈ (closure V)ᶜ := nearHalfBox_subset_compl_closure hV
        (fun z hz hv => hv (subset_closure (empty hd hz)))
        (fun z hz hv => hv (subset_closure (he hz))) hq
      exact hn hf.1
  · intro hne
    have hEV : E ⊆ Vᶜ := fun _ he hv => hv (subset_closure he)
    by_cases hd : SquareUnionAdmitsQuadrant s p c r d
    · have hf : ¬ SquareUnionAdmitsQuadrant s p c r (flip d i) :=
        fun hf => hne ⟨fun _ => hf, fun _ => hd⟩
      exact ⟨closure_mono (occupies hd) hq₁, closure_mono ((empty hf).trans hEV) hq₂⟩
    · have hf : SquareUnionAdmitsQuadrant s p c r (flip d i) :=
        not_not.mp fun hf => hne ⟨fun h => (hd h).elim, fun h => (hf h).elim⟩
      exact ⟨closure_mono (occupies hf) hq₂, closure_mono ((empty hd).trans hEV) hq₁⟩

private theorem all_labels_eq_of_no_transition (a b c d : Bool) :
    quadrantTransitionCount a b c d = 0 → a = b ∧ a = c ∧ a = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The occupancy labels at a filled boundary point have exactly two
transitions. Together with the ray criterion, these are the two boundary rays. -/
theorem filled_frontier_transition_count {ι : Type*} {s : Finset ι}
    {p a : Plane} {c : ι → Plane} {r : ι → ℝ} {δ : ℝ} {W : Set Plane}
    (hW : IsOpen W) (hδ : 0 < δ) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (hdesc : ∀ d z, InNearQuadrant p z δ d →
      (z ∈ W ↔ SquareUnionAdmitsQuadrant s p c r d))
    (hp : p ∈ frontier (closure (connectedComponentIn (closure W)ᶜ a))ᶜ)
    (b₀ b₁ b₂ b₃ : Bool)
    (h₀ : b₀ = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns false false))
    (h₁ : b₁ = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns true false))
    (h₂ : b₂ = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns true true))
    (h₃ : b₃ = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns false true)) :
    quadrantTransitionCount b₀ b₁ b₂ b₃ = 2 := by
  let E := connectedComponentIn (closure W)ᶜ a
  let V : Set Plane := (closure E)ᶜ
  have hpE : p ∈ closure E := by
    have h := hp
    change p ∈ frontier (closure E)ᶜ at h
    rw [frontier_compl] at h
    simpa only [closure_closure] using frontier_subset_closure h
  obtain ⟨d, x, hx, hxV⟩ := exists_near_quadrant_in_open hδ
    (show IsOpen V from isClosed_closure.isOpen_compl) (frontier_subset_closure hp)
  obtain ⟨e, y, hy, hyE⟩ := exists_near_quadrant_in_open hδ
    (show IsOpen E from isClosed_closure.isOpen_compl.connectedComponentIn) hpE
  have hd := (filled_frontier_quadrants hW hδ hr hgen hdesc hp hx).1.mp hxV
  have he := (filled_frontier_quadrants hW hδ hr hgen hdesc hp hy).2.mp hyE
  rcases quadrant_transition_count_eq_zero_or_two hr hgen b₀ b₁ b₂ b₃ h₀ h₁ h₂ h₃ with hz | ht
  · exfalso
    have hab := all_labels_eq_of_no_transition b₀ b₁ b₂ b₃ hz
    have hflag (f : Fin 2 → Bool) : b₀ = true ↔ SquareUnionAdmitsQuadrant s p c r f := by
      have hf : quadrantSigns (f 0) (f 1) = f := by
        funext j
        fin_cases j <;> rfl
      rw [← hf]
      cases hfirst : f 0 <;> cases hlast : f 1
      · exact h₀
      · exact hab.2.2 ▸ h₃
      · exact hab.1 ▸ h₁
      · exact hab.2.1 ▸ h₂
    exact he ((hflag e).mp ((hflag d).mpr hd))
  · exact ht

/-- Filling a path-connected square union keeps its interior connected.
The complement of the resulting closed enclosure is the original open
exterior component. -/
theorem connected_filled_square_union {ι : Type*} (s : Finset ι)
    (c : ι → Plane) (r : ι → ℝ) (a : Plane) (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (hW : IsConnected (⋃ j ∈ s, openSquare (c j) (r j)))
    (ha : a ∈ (closure (⋃ j ∈ s, openSquare (c j) (r j)))ᶜ) :
    let W := ⋃ j ∈ s, openSquare (c j) (r j)
    let E := connectedComponentIn (closure W)ᶜ a
    let V := (closure E)ᶜ
    IsConnected V ∧ (closure V)ᶜ = E := by
  let W := ⋃ j ∈ s, openSquare (c j) (r j)
  let E := connectedComponentIn (closure W)ᶜ a
  let V := (closure E)ᶜ
  change IsConnected V ∧ (closure V)ᶜ = E
  have ho : IsOpen W := isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_openSquare (c j) (r j)
  have hE : IsOpen E := isClosed_closure.isOpen_compl.connectedComponentIn
  have hV : IsOpen V := isClosed_closure.isOpen_compl
  have haE : a ∈ E := mem_connectedComponentIn ha
  have hWV : W ⊆ V := by
    have hsub : E ⊆ Wᶜ := (connectedComponentIn_subset _ _).trans
      (compl_subset_compl.mpr subset_closure)
    exact fun _ hz he => closure_minimal hsub ho.isClosed_compl he hz
  obtain ⟨w, hw⟩ := hW.nonempty
  constructor
  · have hsub : V ⊆ connectedComponentIn V w := by
      intro z hz
      let C := connectedComponentIn V z
      have hzC : z ∈ C := mem_connectedComponentIn hz
      have haC : a ∉ C := fun h => connectedComponentIn_subset V z h (subset_closure haE)
      have hC : IsOpen C := hV.connectedComponentIn
      have hproper : C ≠ univ := fun h => haC (h ▸ mem_univ a)
      obtain ⟨p, hp⟩ := nonempty_frontier_iff.mpr ⟨⟨z, hzC⟩, hproper⟩
      have hpV : p ∈ frontier V :=
        ⟨closure_mono (connectedComponentIn_subset V z) (frontier_subset_closure hp),
          fun h => frontier_connectedComponentIn_subset_compl hV z hp (interior_subset h)⟩
      obtain ⟨δ, hδ, hdesc⟩ := exists_near_quadrant_description s p c r hr
      obtain ⟨d, x, hx, hxC⟩ := exists_near_quadrant_in_open hδ hC (frontier_subset_closure hp)
      have hxV : x ∈ V := connectedComponentIn_subset V z hxC
      have hxW : x ∈ W := (hdesc d x hx).mpr
        ((filled_frontier_quadrants ho hδ hr hgen hdesc hpV hx).1.mp hxV)
      have hxw := hW.isPreconnected.subset_connectedComponentIn hw hWV hxW
      rw [connectedComponentIn_eq hxw, ← connectedComponentIn_eq hxC]
      exact hzC
    rw [subset_antisymm hsub (connectedComponentIn_subset V w)]
    exact isConnected_connectedComponentIn_iff.mpr (hWV hw)
  · have hVE : V ⊆ Eᶜ := fun _ h he => h (subset_closure he)
    have hfrontE : frontier E ⊆ closure W := by
      simpa only [compl_compl] using
        frontier_connectedComponentIn_subset_compl isClosed_closure.isOpen_compl a
    refine subset_antisymm (fun z hz => ?_) (fun _ he hz => closure_minimal hVE hE.isClosed_compl hz he)
    have hze : z ∈ closure E := not_not.mp fun hn => hz (subset_closure hn)
    rw [closure_eq_self_union_frontier] at hze
    exact hze.resolve_right (fun h => hz (closure_mono hWV (hfrontE h)))

end Mo510489
