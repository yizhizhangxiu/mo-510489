import Mo510489.PolygonPosition
import Mathlib.Data.Finset.Max

/-!
# Local quadrant patterns of squares in general position

At a grid vertex, a square occupies a quadrant according to which of
its coordinate inequalities are strict or tight. Distinct supporting lines
rule out two opposite occupied quadrants with both neighbors unoccupied.
-/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489

/-- Positive directions are true and negative directions are false. -/
def SquareAdmitsQuadrant (p c : Plane) (r : ℝ) (d : Fin 2 → Bool) : Prop :=
  ∀ i : Fin 2, p i ∈ Ioo (c i - r) (c i + r) ∨
    (p i = c i - r ∧ d i = true) ∨ (p i = c i + r ∧ d i = false)

def SquareUnionAdmitsQuadrant {ι : Type*} (s : Finset ι)
    (p : Plane) (c : ι → Plane) (r : ι → ℝ) (d : Fin 2 → Bool) : Prop :=
  ∃ j ∈ s, SquareAdmitsQuadrant p (c j) (r j) d

private theorem edge_of_blocked_quadrant_flip {ι : Type*} {s : Finset ι}
    {p : Plane} {c : ι → Plane} {r : ι → ℝ} {d : Fin 2 → Bool}
    {j : ι} (hj : j ∈ s) (h : SquareAdmitsQuadrant p (c j) (r j) d)
    (i : Fin 2) (hflip : ¬ SquareUnionAdmitsQuadrant s p c r (Function.update d i (!d i))) :
    p i ∈ squareEdgeCoordinates (c j) (r j) i := by
  classical
  by_contra hnot
  apply hflip
  refine ⟨j, hj, fun k => ?_⟩
  by_cases hk : k = i
  · subst k
    rcases h i with hs | hs | hs
    · exact Or.inl hs
    · exact (hnot (Or.inl hs.1)).elim
    · exact (hnot (Or.inr hs.1)).elim
  · simpa only [Function.update_of_ne hk] using h k

private theorem same_sign_at_tight_coordinate {p c : Plane} {r : ℝ}
    (hr : 0 < r) {d e : Fin 2 → Bool}
    (hd : SquareAdmitsQuadrant p c r d) (he : SquareAdmitsQuadrant p c r e)
    {i : Fin 2} (ht : p i ∈ squareEdgeCoordinates c r i) :
    d i = e i := by
  rw [squareEdgeCoordinates, mem_insert_iff, mem_singleton_iff] at ht
  rcases ht with ht | ht
  · have htrue (f : Fin 2 → Bool) (hf : SquareAdmitsQuadrant p c r f) : f i = true := by
      rcases hf i with hf' | hf' | hf'
      · exact (hf'.1.ne ht.symm).elim
      · exact hf'.2
      · exfalso; linarith [hf'.1]
    exact (htrue d hd).trans (htrue e he).symm
  · have hfalse (f : Fin 2 → Bool) (hf : SquareAdmitsQuadrant p c r f) : f i = false := by
      rcases hf i with hf' | hf' | hf'
      · exact (hf'.2.ne ht).elim
      · exfalso; linarith [hf'.1]
      · exact hf'.2
    exact (hfalse d hd).trans (hfalse e he).symm

/-- Two occupied quadrants with opposite signs along an axis cannot both
have their neighbors along that axis unoccupied in general position. -/
theorem no_opposite_blocked_quadrants {ι : Type*} {s : Finset ι}
    {p : Plane} {c : ι → Plane} {r : ι → ℝ}
    (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    {d e : Fin 2 → Bool} (i : Fin 2) (hsign : d i ≠ e i)
    (hd : SquareUnionAdmitsQuadrant s p c r d) (he : SquareUnionAdmitsQuadrant s p c r e)
    (hflipd : ¬ SquareUnionAdmitsQuadrant s p c r (Function.update d i (!d i)))
    (hflipe : ¬ SquareUnionAdmitsQuadrant s p c r (Function.update e i (!e i))) : False := by
  obtain ⟨j, hj, hjd⟩ := hd
  obtain ⟨k, hk, hke⟩ := he
  have hline := edge_of_blocked_quadrant_flip hj hjd i hflipd
  have hline' := edge_of_blocked_quadrant_flip hk hke i hflipe
  have hjk : j ≠ k := by
    intro h
    subst k
    exact hsign (same_sign_at_tight_coordinate (hr j hj) hjd hke hline)
  exact Set.disjoint_left.mp (hgen j hj k hk hjk i) hline hline'

/-- Open directional box around a vertex, with a common positive radius. -/
def InNearQuadrant (p z : Plane) (δ : ℝ) (d : Fin 2 → Bool) : Prop :=
  ∀ i : Fin 2, if d i then p i < z i ∧ z i < p i + δ else p i - δ < z i ∧ z i < p i

private def quadrantInterval (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) (i : Fin 2) : Set ℝ :=
  if d i then Ioo (p i) (p i + δ) else Ioo (p i - δ) (p i)

private theorem nearQuadrant_eq_iInter (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) :
    {z | InNearQuadrant p z δ d} =
      ⋂ i : Fin 2, (fun z : Plane => z i) ⁻¹' quadrantInterval p δ d i := by
  ext z
  rw [mem_iInter]
  change _ ↔ ∀ i : Fin 2, z i ∈ quadrantInterval p δ d i
  apply forall_congr'
  intro i
  cases h : d i <;> simp [quadrantInterval, mem_Ioo, h]

theorem isOpen_nearQuadrant (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) :
    IsOpen {z | InNearQuadrant p z δ d} := by
  rw [nearQuadrant_eq_iInter]
  refine isOpen_iInter_of_finite (fun i => ?_)
  apply IsOpen.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i)
  unfold quadrantInterval
  split <;> exact isOpen_Ioo

theorem convex_nearQuadrant (p : Plane) (δ : ℝ) (d : Fin 2 → Bool) :
    Convex ℝ {z | InNearQuadrant p z δ d} := by
  rw [nearQuadrant_eq_iInter]
  refine convex_iInter (fun i => ?_)
  have hI : Convex ℝ (quadrantInterval p δ d i) := by
    unfold quadrantInterval
    split <;> exact convex_Ioo _ _
  exact hI.linear_preimage (EuclideanSpace.projₗ i)

/-- An open quadrant that misses the square union lies in a single component
of the complement of its closure. -/
theorem nearQuadrant_subset_component_of_unoccupied {W : Set Plane}
    {p x : Plane} {δ : ℝ} {d : Fin 2 → Bool}
    (hx : InNearQuadrant p x δ d)
    (hmiss : ∀ z, InNearQuadrant p z δ d → z ∉ W) :
    {z | InNearQuadrant p z δ d} ⊆ connectedComponentIn (closure W)ᶜ x := by
  let Q : Set Plane := {z | InNearQuadrant p z δ d}
  have hcl : closure W ⊆ Qᶜ := closure_minimal (fun z hz hq => hmiss z hq hz)
    (isOpen_nearQuadrant p δ d).isClosed_compl
  have hsub : Q ⊆ (closure W)ᶜ := fun _ hq hW => hcl hW hq
  exact (convex_nearQuadrant p δ d).isPreconnected.subset_connectedComponentIn hx hsub

private theorem cuts_near_coordinate {a p z δ : ℝ} (d : Bool)
    (hp : p ≠ a → δ ≤ |p - a|)
    (hz : if d then p < z ∧ z < p + δ else p - δ < z ∧ z < p) :
    (a < z ↔ a < p ∨ p = a ∧ d = true) ∧
    (z < a ↔ p < a ∨ p = a ∧ d = false) := by
  rcases lt_trichotomy p a with h | rfl | h
  · have hmargin := hp h.ne
    rw [abs_of_neg (sub_neg.mpr h)] at hmargin
    have hz' : z < a := by cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz <;> linarith [hz.2]
    simp [hz', h, h.ne, h.asymm, hz'.asymm]
  · cases d <;> simp_all <;> linarith [hz.1, hz.2]
  · have hmargin := hp h.ne'
    rw [abs_of_pos (sub_pos.mpr h)] at hmargin
    have hz' : a < z := by cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz <;> linarith [hz.1]
    simp [hz', h, h.ne', h.asymm, hz'.asymm]

private theorem openSquare_iff_admits_near_quadrant {p z c : Plane} {δ r : ℝ} {d : Fin 2 → Bool}
    (hr : 0 < r) (hz : InNearQuadrant p z δ d)
    (hδ : ∀ i x, x ∈ squareEdgeCoordinates c r i → p i ≠ x → δ ≤ |p i - x|) :
    z ∈ openSquare c r ↔ SquareAdmitsQuadrant p c r d := by
  change (∀ i : Fin 2, dist (z i) (c i) < r) ↔ _
  unfold SquareAdmitsQuadrant
  apply forall_congr'
  intro i
  have hlo := (cuts_near_coordinate (d i) (hδ i _ (Or.inl rfl)) (hz i)).1
  have hhi := (cuts_near_coordinate (d i) (hδ i _ (Or.inr rfl)) (hz i)).2
  have he : dist (z i) (c i) < r ↔ c i - r < z i ∧ z i < c i + r := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [he, hlo, hhi, mem_Ioo]
  constructor
  · rintro ⟨hl | hl, hu | hu⟩
    · exact Or.inl ⟨hl, hu⟩
    · exact Or.inr (Or.inr hu)
    · exact Or.inr (Or.inl hl)
    · exfalso; linarith [hl.1, hu.1]
  · intro h
    rcases h with ⟨hl, hu⟩ | hl | hu
    · exact ⟨Or.inl hl, Or.inl hu⟩
    · exact ⟨Or.inr hl, Or.inl (by linarith [hl.1])⟩
    · exact ⟨Or.inl (by linarith [hu.1]), Or.inr hu⟩

/-- The symbolic test gives actual membership throughout each sufficiently
small open quadrant of the finite square union. -/
theorem exists_near_quadrant_description {ι : Type*} (s : Finset ι)
    (p : Plane) (c : ι → Plane) (r : ι → ℝ) (hr : ∀ j ∈ s, 0 < r j) :
    ∃ δ > 0, ∀ (d : Fin 2 → Bool) (z : Plane), InNearQuadrant p z δ d →
      (z ∈ ⋃ j ∈ s, openSquare (c j) (r j) ↔ SquareUnionAdmitsQuadrant s p c r d) := by
  classical
  let widths := s.biUnion fun j => Finset.univ.biUnion (fun i : Fin 2 =>
    { |p i - (c j i - r j)|, |p i - (c j i + r j)| })
  let margins := insert (1 : ℝ) (widths.erase 0)
  have hm : margins.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ := margins.min' hm
  have hmemb := margins.min'_mem hm
  have hpos : 0 < δ := by
    rcases Finset.mem_insert.mp hmemb with he | he
    · rw [show δ = 1 from he]; norm_num
    · have hn := Finset.mem_erase.mp he
      obtain ⟨j, _, hi⟩ := Finset.mem_biUnion.mp hn.2
      obtain ⟨i, _, hvalue⟩ := Finset.mem_biUnion.mp hi
      rcases Finset.mem_insert.mp hvalue with h | h
      · exact lt_of_le_of_ne (show 0 ≤ δ by rw [show δ = _ from h]; exact abs_nonneg _) hn.1.symm
      · rw [Finset.mem_singleton] at h
        exact lt_of_le_of_ne (show 0 ≤ δ by rw [show δ = _ from h]; exact abs_nonneg _) hn.1.symm
  have hmargin (j : ι) (hj : j ∈ s) (i : Fin 2) (x : ℝ)
      (hx : x ∈ squareEdgeCoordinates (c j) (r j) i) (hn : p i ≠ x) : δ ≤ |p i - x| := by
    apply margins.min'_le
    refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨(abs_pos.mpr (sub_ne_zero.mpr hn)).ne', Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩⟩)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    rcases mem_insert_iff.mp hx with he | he
    · rw [he]
      exact Finset.mem_insert_self _ _
    · rw [mem_singleton_iff.mp he]
      simp
  refine ⟨δ, hpos, fun d z hz => ?_⟩
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    obtain ⟨hjs, hzj⟩ := mem_iUnion.mp hj
    exact ⟨j, hjs, (openSquare_iff_admits_near_quadrant (hr j hjs) hz
      (hmargin j hjs)).mp hzj⟩
  · rintro ⟨j, hj, h⟩
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj,
      (openSquare_iff_admits_near_quadrant (hr j hj) hz (hmargin j hj)).mpr h⟩⟩

/-- Signs of the two coordinates of a quadrant. -/
def quadrantSigns (x y : Bool) : Fin 2 → Bool := ![x, y]

private theorem quadrantSigns_flip_first (x y : Bool) :
    Function.update (quadrantSigns x y) 0 (!(quadrantSigns x y 0)) = quadrantSigns (!x) y := by
  funext i
  fin_cases i <;> simp [quadrantSigns]

/-- Number of changes in four occupancy flags in cyclic order. -/
def quadrantTransitionCount (a b c d : Bool) : ℕ :=
  (if a = b then 0 else 1) + (if b = c then 0 else 1) +
    (if c = d then 0 else 1) + (if d = a then 0 else 1)

/-- In cyclic order around a grid vertex, the square union in general position
has either zero or two transitions between occupied and unoccupied quadrants. -/
theorem quadrant_transition_count_eq_zero_or_two {ι : Type*} {s : Finset ι}
    {p : Plane} {c : ι → Plane} {r : ι → ℝ} (hr : ∀ j ∈ s, 0 < r j)
    (hgen : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ∀ i : Fin 2,
      Disjoint (squareEdgeCoordinates (c j) (r j) i) (squareEdgeCoordinates (c k) (r k) i))
    (a b c' d : Bool)
    (ha : a = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns false false))
    (hb : b = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns true false))
    (hc : c' = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns true true))
    (hd : d = true ↔ SquareUnionAdmitsQuadrant s p c r (quadrantSigns false true)) :
    quadrantTransitionCount a b c' d = 0 ∨ quadrantTransitionCount a b c' d = 2 := by
  have hac (ha' : a = true) (hc' : c' = true) (hb' : b = false) (hd' : d = false) : False := by
    apply no_opposite_blocked_quadrants hr hgen 0 (by decide) (ha.mp ha') (hc.mp hc')
    · rw [quadrantSigns_flip_first]
      exact fun h => Bool.false_ne_true (hb'.symm.trans (hb.mpr h))
    · rw [quadrantSigns_flip_first]
      exact fun h => Bool.false_ne_true (hd'.symm.trans (hd.mpr h))
  have hbd (hb' : b = true) (hd' : d = true) (ha' : a = false) (hc' : c' = false) : False := by
    apply no_opposite_blocked_quadrants hr hgen 0 (by decide) (hb.mp hb') (hd.mp hd')
    · rw [quadrantSigns_flip_first]
      exact fun h => Bool.false_ne_true (ha'.symm.trans (ha.mpr h))
    · rw [quadrantSigns_flip_first]
      exact fun h => Bool.false_ne_true (hc'.symm.trans (hc.mpr h))
  cases a <;> cases b <;> cases c' <;> cases d <;> simp_all [quadrantTransitionCount]

/-- A compact subset admits a relatively compact path-connected square
neighborhood in general position. The squares are first chosen with room
to enlarge, and then their widths are increased within that room. -/
theorem exists_generalPosition_square_neighborhood {U K : Set Plane}
    (hU : IsOpen U) (hpc : IsPathConnected U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ s : Finset (Plane × ℝ),
      (∀ q ∈ s, 0 < q.2) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ i : Fin 2,
        Disjoint (squareEdgeCoordinates a.1 a.2 i) (squareEdgeCoordinates b.1 b.2 i)) ∧
      IsPathConnected (⋃ q ∈ s, openSquare q.1 q.2) ∧
      K ⊆ (⋃ q ∈ s, openSquare q.1 q.2) ∧
      IsCompact (closure (⋃ q ∈ s, openSquare q.1 q.2)) ∧
      closure (⋃ q ∈ s, openSquare q.1 q.2) ⊆ U := by
  classical
  obtain ⟨T, hKT, hTU, hT, hTpc⟩ := exists_compact_pathConnected_superset hU hpc hK hKU
  have hlocal (c : T) : ∃ r > 0, closedBall c.val (4 * r) ⊆ U := by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU c.val (hTU c.property)
    refine ⟨ε / 8, by positivity, fun _ hz => hεU (mem_ball.mpr ?_)⟩
    exact (mem_closedBall.mp hz).trans_lt (by linarith)
  choose r hr hrU using hlocal
  let base (c : T) := openSquare c.val (r c)
  obtain ⟨s, hs⟩ := hT.elim_finite_subcover base (fun c => isOpen_openSquare c.val (r c))
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, fun i => by simpa using hr ⟨z, hz⟩⟩)
  obtain ⟨r', hr', hedge⟩ := exists_square_widths_in_general_position s
    (Subtype.val : T → Plane) r (fun c => 2 * r c) (fun c _ => by linarith [hr c])
  let f (c : T) : Plane × ℝ := (c.val, r' c)
  let P : Set Plane := ⋃ q ∈ s.image f, openSquare q.1 q.2
  let C : Set Plane := ⋃ c ∈ s, closedBall c.val (4 * r c)
  have hTP : T ⊆ P := by
    intro z hz
    obtain ⟨c, hc⟩ := mem_iUnion.mp (hs hz)
    obtain ⟨hcs, hzc⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨f c, mem_iUnion.mpr ⟨Finset.mem_image_of_mem f hcs,
      openSquare_mono_width _ (hr' c hcs).1.le hzc⟩⟩
  have hC : IsCompact C := s.isCompact_biUnion (fun c _ => isCompact_closedBall _ _)
  have hPC : P ⊆ C := by
    intro z hz
    obtain ⟨a, ha⟩ := mem_iUnion.mp hz
    obtain ⟨has, hza⟩ := mem_iUnion.mp ha
    obtain ⟨c, hcs, rfl⟩ := Finset.mem_image.mp has
    have hp : 0 < r' c := (hr c).trans (hr' c hcs).1
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hcs, closedBall_subset_closedBall
      (show 2 * r' c ≤ 4 * r c by linarith [(hr' c hcs).2])
      (openSquare_subset_closedBall _ hp hza)⟩⟩
  have hcl : closure P ⊆ C := closure_minimal hPC hC.isClosed
  refine ⟨s.image f, ?_, ?_, ?_, hKT.trans hTP,
    hC.of_isClosed_subset isClosed_closure hcl, hcl.trans ?_⟩
  · intro a ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    exact (hr c).trans (hr' c hc).1
  · intro a ha b hb hab i
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hb
    exact hedge c hc d hd (fun h => hab (congrArg f h)) i
  · obtain ⟨x, hx⟩ := hTpc.nonempty
    refine ⟨x, hTP hx, fun z hz => ?_⟩
    obtain ⟨a, ha⟩ := mem_iUnion.mp hz
    obtain ⟨has, hza⟩ := mem_iUnion.mp ha
    obtain ⟨c, hcs, rfl⟩ := Finset.mem_image.mp has
    have hp : 0 < r' c := (hr c).trans (hr' c hcs).1
    have hc : c.val ∈ openSquare c.val (r' c) := fun i => by simpa using hp
    exact ((hTpc.joinedIn x hx c.val c.property).mono hTP).trans
      (((isPathConnected_openSquare c.val hp).joinedIn c.val hc z hza).mono (fun _ h =>
        mem_iUnion.mpr ⟨f c, mem_iUnion.mpr ⟨Finset.mem_image_of_mem f hcs, h⟩⟩))
  · intro z hz
    obtain ⟨c, hc⟩ := mem_iUnion.mp hz
    obtain ⟨_, hzc⟩ := mem_iUnion.mp hc
    exact hrU c hzc

end Mo510489
