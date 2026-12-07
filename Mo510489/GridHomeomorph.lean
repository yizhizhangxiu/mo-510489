import Mo510489.PolygonPosition
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Coordinate homeomorphisms preserving a finite grid

An increasing map can move any point of a grid interval to any other while
fixing all grid lines. Its coordinate action preserves the square union,
its closure, and the component defining the exterior enclosure.
-/

namespace Mo510489

open Set
open OMA.S_mo_510489

noncomputable section

private def ramp (l r x : ℝ) : ℝ := max 0 (min 1 ((x - l) / (r - l)))

private theorem ramp_left {l r x : ℝ} (h : l < r) (hx : x ≤ l) : ramp l r x = 0 := by
  have hs : (x - l) / (r - l) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (sub_pos.mpr h).le
  exact max_eq_left ((min_le_right _ _).trans hs)

private theorem ramp_right {l r x : ℝ} (h : l < r) (hx : r ≤ x) : ramp l r x = 1 := by
  have hs : 1 ≤ (x - l) / (r - l) := (le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith)
  simp [ramp, min_eq_left hs]

private theorem ramp_middle {l r x : ℝ} (h : l < r) (hx : x ∈ Icc l r) :
    ramp l r x = (x - l) / (r - l) := by
  have hb := sub_pos.mpr h
  rw [ramp, min_eq_right ((div_le_iff₀ hb).mpr (by linarith [hx.2])),
    max_eq_right (div_nonneg (sub_nonneg.mpr hx.1) hb.le)]

private def slide (l a b r x : ℝ) : ℝ :=
  x + (b - a) * (ramp l a x - ramp a r x)

private theorem slide_left {l a b r x : ℝ} (ha : l < a) (har : a < r) (hx : x ≤ l) :
    slide l a b r x = x := by
  simp [slide, ramp_left ha hx, ramp_left har (hx.trans ha.le)]

private theorem slide_right {l a b r x : ℝ} (ha : l < a) (har : a < r) (hx : r ≤ x) :
    slide l a b r x = x := by
  simp [slide, ramp_right ha (har.le.trans hx), ramp_right har hx]

private theorem slide_lower {l a b r x : ℝ} (ha : l < a) (har : a < r) (hx : x ∈ Icc l a) :
    slide l a b r x = l + (b - l) / (a - l) * (x - l) := by
  rw [slide, ramp_middle ha hx, ramp_left har hx.2, sub_zero]
  field_simp [ne_of_gt (sub_pos.mpr ha)]
  ring

private theorem slide_upper {l a b r x : ℝ} (ha : l < a) (har : a < r) (hx : x ∈ Icc a r) :
    slide l a b r x = b + (r - b) / (r - a) * (x - a) := by
  rw [slide, ramp_right ha hx.1, ramp_middle har hx]
  field_simp [ne_of_gt (sub_pos.mpr har)]
  ring

private theorem continuous_slide (l a b r : ℝ) : Continuous (slide l a b r) := by
  unfold slide ramp
  fun_prop

/-- A point can be moved within an open real interval by an increasing
homeomorphism which fixes every point outside the interval. -/
theorem exists_orderIso_slide {l r a b : ℝ} (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) :
    ∃ e : ℝ ≃o ℝ, e a = b ∧ ∀ x ∉ Ioo l r, e x = x := by
  let f := slide l a b r
  have hlow : StrictMonoOn f (Icc l a) := by
    intro x hx y hy hxy
    change slide l a b r x < slide l a b r y
    rw [slide_lower ha.1 ha.2 hx, slide_lower ha.1 ha.2 hy]
    linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hxy l)
      (div_pos (sub_pos.mpr hb.1) (sub_pos.mpr ha.1))]
  have hupp : StrictMonoOn f (Icc a r) := by
    intro x hx y hy hxy
    change slide l a b r x < slide l a b r y
    rw [slide_upper ha.1 ha.2 hx, slide_upper ha.1 ha.2 hy]
    linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hxy a)
      (div_pos (sub_pos.mpr hb.2) (sub_pos.mpr ha.2))]
  have hleft : StrictMonoOn f (Iic l) := by
    intro x hx y hy hxy
    change slide l a b r x < slide l a b r y
    rwa [slide_left ha.1 ha.2 hx, slide_left ha.1 ha.2 hy]
  have hright : StrictMonoOn f (Ici r) := by
    intro x hx y hy hxy
    change slide l a b r x < slide l a b r y
    rwa [slide_right ha.1 ha.2 hx, slide_right ha.1 ha.2 hy]
  have hl : StrictMonoOn f (Iic a) := by
    rw [← Iic_union_Icc_eq_Iic ha.1.le]
    exact hleft.union hlow isGreatest_Iic ⟨⟨le_rfl, ha.1.le⟩, fun _ x => x.1⟩
  have hr : StrictMonoOn f (Ici a) := by
    rw [← Icc_union_Ici_eq_Ici ha.2.le]
    exact hupp.union hright ⟨⟨ha.2.le, le_rfl⟩, fun _ x => x.2⟩ isLeast_Ici
  have hm : StrictMono f := hl.Iic_union_Ici hr
  have hfix (x : ℝ) (hx : x ∉ Ioo l r) : f x = x := by
    by_cases h : x ≤ l
    · exact slide_left ha.1 ha.2 h
    · exact slide_right ha.1 ha.2 (le_of_not_gt (fun h' => hx ⟨lt_of_not_ge h, h'⟩))
  have hsur : Function.Surjective f := by
    intro x
    by_cases hx : x ∈ Ioo l r
    · have hsub := intermediate_value_Icc (ha.1.trans ha.2).le
        (continuous_slide l a b r).continuousOn
      change Icc (f l) (f r) ⊆ f '' Icc l r at hsub
      have hx' : x ∈ Icc (f l) (f r) := by
        change x ∈ Icc (slide l a b r l) (slide l a b r r)
        rw [slide_left ha.1 ha.2 le_rfl, slide_right ha.1 ha.2 le_rfl]
        exact mem_Icc_of_Ioo hx
      obtain ⟨y, _, hey⟩ := hsub hx'
      exact ⟨y, hey⟩
    · exact ⟨x, hfix x hx⟩
  refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f hm) hsur, ?_, hfix⟩
  change slide l a b r a = b
  simp [slide_upper ha.1 ha.2 (show a ∈ Icc a r from ⟨le_rfl, ha.2.le⟩)]

/-- The product action of increasing coordinate maps in the exact Euclidean plane. -/
def coordinateHomeomorph (e : Fin 2 → ℝ ≃o ℝ) : Plane ≃ₜ Plane :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans
    ((Homeomorph.piCongrRight (fun i => (e i).toHomeomorph)).trans
      (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm)

@[simp] theorem coordinateHomeomorph_apply (e : Fin 2 → ℝ ≃o ℝ) (z : Plane) (i : Fin 2) :
    coordinateHomeomorph e z i = e i (z i) := rfl

/-- The condition says that fixing all supporting lines preserves the set. -/
def InvariantUnderGrid (lines : Fin 2 → Finset ℝ) (K : Set Plane) : Prop :=
  ∀ e : Fin 2 → ℝ ≃o ℝ, (∀ i x, x ∈ lines i → e i x = x) →
    coordinateHomeomorph e '' K = K

theorem InvariantUnderGrid.closure {L : Fin 2 → Finset ℝ} {K : Set Plane}
    (h : InvariantUnderGrid L K) : InvariantUnderGrid L (closure K) := by
  intro e he
  rw [Homeomorph.image_closure, h e he]

theorem InvariantUnderGrid.frontier {L : Fin 2 → Finset ℝ} {K : Set Plane}
    (h : InvariantUnderGrid L K) : InvariantUnderGrid L (frontier K) := by
  intro e he
  rw [Homeomorph.image_frontier, h e he]

theorem InvariantUnderGrid.compl {L : Fin 2 → Finset ℝ} {K : Set Plane}
    (h : InvariantUnderGrid L K) : InvariantUnderGrid L Kᶜ := by
  intro e he
  rw [Homeomorph.image_compl, h e he]

theorem InvariantUnderGrid.connectedComponentIn {L : Fin 2 → Finset ℝ} {K : Set Plane}
    (h : InvariantUnderGrid L K) {a : Plane} (ha : a ∈ K) (hLa : ∀ i, a i ∈ L i) :
    InvariantUnderGrid L (connectedComponentIn K a) := by
  intro e he
  have hfix : coordinateHomeomorph e a = a := by
    ext i
    exact he i _ (hLa i)
  rw [(coordinateHomeomorph e).image_connectedComponentIn ha, h e he, hfix]

/-- Fixing both edge coordinates of each square preserves their union. -/
theorem invariantUnderGrid_square_union {ι : Type*} (s : Finset ι) (c : ι → Plane)
    (r : ι → ℝ) (L : Fin 2 → Finset ℝ)
    (hL : ∀ j ∈ s, ∀ i, squareEdgeCoordinates (c j) (r j) i ⊆ L i) :
    InvariantUnderGrid L (⋃ j ∈ s, openSquare (c j) (r j)) := by
  intro e he
  have hmem (z : Plane) (j : ι) (hj : j ∈ s) :
      coordinateHomeomorph e z ∈ openSquare (c j) (r j) ↔ z ∈ openSquare (c j) (r j) := by
    change (∀ i, dist (coordinateHomeomorph e z i) (c j i) < r j) ↔ _
    simp only [coordinateHomeomorph_apply, openSquare, mem_ofPred_eq, Real.dist_eq, abs_lt]
    apply forall_congr'
    intro i
    have hl := he i _ (hL j hj i (Or.inl rfl))
    have hr := he i _ (hL j hj i (Or.inr rfl))
    have hlow : e i (c j i - r j) < e i (z i) ↔ c j i - r j < z i := (e i).lt_iff_lt
    have hhigh : e i (z i) < e i (c j i + r j) ↔ z i < c j i + r j := (e i).lt_iff_lt
    rw [hl] at hlow
    rw [hr] at hhigh
    have hleft : -(r j) < e i (z i) - c j i ↔ -(r j) < z i - c j i := by
      rwa [lt_sub_iff_add_lt, lt_sub_iff_add_lt, add_comm (-(r j)), ← sub_eq_add_neg]
    have hright : e i (z i) - c j i < r j ↔ z i - c j i < r j := by
      rwa [sub_lt_iff_lt_add, sub_lt_iff_lt_add, add_comm (r j)]
    exact and_congr hleft hright
  apply subset_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    obtain ⟨hjs, hzj⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjs, (hmem z j hjs).mpr hzj⟩⟩
  · intro z hz
    obtain ⟨y, rfl⟩ := (coordinateHomeomorph e).surjective z
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    obtain ⟨hjs, hzj⟩ := mem_iUnion.mp hj
    exact ⟨y, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjs, (hmem y j hjs).mp hzj⟩⟩, rfl⟩

/-- Membership is constant when one coordinate moves inside a gap of the grid
and every other coordinate is fixed. -/
theorem InvariantUnderGrid.move_inside_gap {L : Fin 2 → Finset ℝ} {K : Set Plane}
    (h : InvariantUnderGrid L K) {p q : Plane} (hp : p ∈ K)
    (i : Fin 2) (hsame : ∀ j, j ≠ i → q j = p j) {l r : ℝ}
    (hpI : p i ∈ Ioo l r) (hqI : q i ∈ Ioo l r) (hgap : ∀ x ∈ L i, x ∉ Ioo l r) :
    q ∈ K := by
  obtain ⟨e, hmove, hfix⟩ := exists_orderIso_slide hpI hqI
  let es (j : Fin 2) : ℝ ≃o ℝ := if j = i then e else OrderIso.refl _
  have hfixed (j : Fin 2) (x : ℝ) (hx : x ∈ L j) : es j x = x := by
    by_cases hj : j = i
    · subst j
      simpa [es] using hfix x (hgap x hx)
    · simp [es, hj]
  have heq : coordinateHomeomorph es p = q := by
    ext j
    rw [coordinateHomeomorph_apply]
    by_cases hj : j = i
    · subst j
      simpa [es] using hmove
    · simp [es, hj, hsame j hj]
  exact h es hfixed ▸ ⟨p, hp, heq⟩

end

end Mo510489
