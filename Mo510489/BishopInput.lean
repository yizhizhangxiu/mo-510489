import Mo510489.Compactness
import Mo510489.Exhaustion
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Quantitative inputs from the polygonal decomposition

The construction on the medial axis and the chord-arc-to-uniform-domain
theorem are external geometric inputs. This file states the required data
and proves their downstream Euclidean and length estimates.
-/

namespace Mo510489

open Set Filter Metric
open scoped Topology NNReal BigOperators InnerProductSpace
open OMA.S_mo_510489

/-- A bounded open domain with a simple, piecewise straight boundary.
Each partition segment is traversed by a continuous injective loop. -/
def JordanPolygon (P : Set Plane) : Prop :=
  IsOpen P ∧ Bornology.IsBounded P ∧ OMA.S_mo_510489.IsSimplyConnected P ∧
    ∃ (γ : Curve) (m : ℕ) (t : Fin (m + 1) → ℝ),
      3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ContinuousOn γ interval ∧ InjOn γ (Ico 0 1) ∧ γ 0 = γ 1 ∧
      γ '' interval = frontier P ∧
      ∀ i : Fin m, MapsTo γ (Icc (t i.castSucc) (t i.succ))
        (segment ℝ (γ (t i.castSucc)) (γ (t i.succ)))

/-- Each relatively compact connected square union can be surrounded by
a Jordan polygon with closure inside the domain. -/
def JordanEnclosure (U : Set Plane) : Prop :=
  ∀ W : Set Plane, FiniteSquareUnion W → IsPathConnected W →
    IsCompact (closure W) → closure W ⊆ U →
    ∃ P : Set Plane, JordanPolygon P ∧ closure W ⊆ P ∧
      IsCompact (closure P) ∧ closure P ⊆ U

/-- Jordan enclosure allows the sequence of polygons to be chosen nested. -/
theorem exists_nested_jordan_polygons_of_enclosure {U : Set Plane}
    (hU : IsOpen U) (hs : OMA.S_mo_510489.IsSimplyConnected U) (enclose : JordanEnclosure U) :
    ∃ P : ℕ → Set Plane, (∀ n, JordanPolygon (P n) ∧ IsOpen (P n) ∧
      IsCompact (closure (P n))) ∧ (∀ n, closure (P n) ⊆ P (n + 1)) ∧ (⋃ n, P n) = U := by
  apply exists_nested_exhaustion_of_compact_refinement hU JordanPolygon
  intro K hK hKU
  obtain ⟨W, hW, hWpc, _, hKW, hWc, hWU⟩ :=
    exists_pathConnected_square_neighborhood hU
      (simplyConnected_of_registered hs).isPathConnected hK hKU
  obtain ⟨P, hP, hWP, hPc, hPU⟩ := enclose W hW hWpc hWc hWU
  exact ⟨P, hP, hP.1, hKW.trans (subset_closure.trans hWP), hPc, hPU⟩

def cutInterior (γ : Curve) : Set Plane := γ '' Ioo 0 1

def cutsMeeting (K : Set Plane) (C : Set Curve) : Set Curve :=
  {γ ∈ C | (K ∩ cutInterior γ).Nonempty}

def cutUnion (C : Set Curve) : Set Plane := ⋃ γ ∈ C, cutInterior γ

/-- Crosscuts are separated on any region with a common interior ball radius. -/
def CutSeparation (P : Set Plane) (C : Set Curve) (b : ℝ) : Prop :=
  ∀ γ ∈ C, ∀ η ∈ C, γ ≠ η → ∀ x ∈ cutInterior γ, ∀ y ∈ cutInterior η,
    ∀ r > 0, ball x r ⊆ P → ball y r ⊆ P → b * r ≤ dist x y

/-- The Euclidean separation estimate from a hyperbolic lower bound and a
short-chord upper bound in an interior disk. The latter is the input from
hyperbolic density comparison. -/
theorem cutSeparation_of_shortChord {P : Set Plane} {C : Set Curve}
    {ρ : Plane → Plane → ℝ} {η : ℝ}
    (hsep : ∀ γ ∈ C, ∀ σ ∈ C, γ ≠ σ → ∀ x ∈ cutInterior γ,
      ∀ y ∈ cutInterior σ, η ≤ ρ x y)
    (hshort : ∀ (x y : Plane) (r : ℝ), 0 < r → ball x r ⊆ P →
      dist x y < r / 2 → ρ x y ≤ 4 * dist x y / r) :
    CutSeparation P C (min (1 / 2) (η / 4)) := by
  intro γ hγ σ hσ hne x hx y hy r hr hball _
  by_cases h : dist x y < r / 2
  · have hle := (hsep γ hγ σ hσ hne x hx y hy).trans (hshort x y r hr hball h)
    have hprod := (le_div_iff₀ hr).mp hle
    have hmin := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (η / 4)) hr.le
    linarith
  · have hmin := mul_le_mul_of_nonneg_right (min_le_left (1 / 2) (η / 4)) hr.le
    linarith [le_of_not_gt h]

/-- An arc-length-normalized cigar path satisfies the uniform path condition.
The hypotheses spell out the length and boundary clearance estimates. -/
theorem uniformPath_of_arclength_cigar {G : Set Plane} {A L : ℝ≥0} (hA : 0 < A)
    {x y : Plane} {γ : Curve} (hγ : IsPath G x y γ)
    (hlip : LipschitzOnWith L γ interval) (hL : (L : ℝ) ≤ (A : ℝ) * dist x y)
    (hcigar : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∉ G,
      (L : ℝ) * min t (1 - t) ≤ (A : ℝ) * dist (γ t) z) :
    UniformPath G A x y := by
  have hdist := hlip.dist_le_mul _ (show (0 : ℝ) ∈ interval from ⟨le_rfl, zero_le_one⟩)
    _ (show (1 : ℝ) ∈ interval from ⟨zero_le_one, le_rfl⟩)
  rw [hγ.2.2.1, hγ.2.2.2, Real.dist_eq, zero_sub, abs_neg, abs_one, mul_one] at hdist
  refine ⟨γ, hγ, hlip.weaken (by exact_mod_cast hL), fun t ht z hz => ?_⟩
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hp : 0 ≤ min t (1 - t) := le_min ht.1.le (sub_nonneg.mpr ht.2.le)
  calc
    dist x y / (A : ℝ) * min t (1 - t) =
        (dist x y * min t (1 - t)) / (A : ℝ) := by ring
    _ ≤ dist (γ t) z := (div_le_iff₀ hA').mpr
      ((mul_le_mul_of_nonneg_right hdist hp).trans (by simpa [mul_comm] using hcigar t ht z hz))

/-- Quantitative support-disk geometry in Bishop's construction. The projection
of the cut tangent on the support radius equals the normalized sine of
the angle between the two tangents. -/
def BishopSupportedCut (P : Set Plane) (γ : Curve) (M κ : ℝ) : Prop :=
  ∃ S : EuclideanGeometry.Sphere Plane,
    ball S.center S.radius ⊆ P ∧ γ 0 ∈ S ∧ γ 1 ∈ S ∧
    MapsTo γ (Ioo 0 1) (ball S.center S.radius) ∧
    (MapsTo γ interval (segment ℝ (γ 0) (γ 1)) ∨
      ∃ T : EuclideanGeometry.Sphere Plane, ∀ t ∈ interval, γ t ∈ T) ∧
    LengthLE γ (M * dist (γ 0) (γ 1)) ∧
    ∃ v : Plane, v ≠ 0 ∧ HasDerivWithinAt γ v interval 0 ∧
      κ * ‖v‖ * S.radius ≤ |⟪v, γ 0 - S.center⟫_ℝ|

/-- The finite-domain geometric theorem needed from Bishop and the quantitative
uniform-domain characterization. The polygon has finitely many sides; this
formulation only needs local finiteness of its cuts, derived from separation. -/
def BishopPolygonInput : Prop :=
  ∃ (A : ℝ≥0) (b M κ : ℝ), 1 ≤ A ∧ 0 < b ∧ 0 < M ∧ 0 < κ ∧
    ∀ P : Set Plane, JordanPolygon P →
      ∃ C : Set Curve, (∀ γ ∈ C, IsCrosscut P γ ∧ BishopSupportedCut P γ M κ) ∧
        CutSeparation P C b ∧
        ∀ x y, (∃ γ : Curve, IsPath (remainder P C) x y γ) →
          UniformPath (remainder P C) A x y

/-- The length-to-chord estimate gives an endpoint gap directly from the
three-point partition, even when the curve is a circular arc. -/
theorem endpoint_separation_of_length_bound {γ : Curve} {M δ t : ℝ} (ht : t ∈ Ioo 0 1)
    (hM : 0 < M) (hL : LengthLE γ (M * dist (γ 0) (γ 1)))
    (h₀ : δ ≤ dist (γ t) (γ 0)) (h₁ : δ ≤ dist (γ t) (γ 1)) :
    2 * δ / M ≤ dist (γ 0) (γ 1) := by
  let s : Fin 3 → ℝ := ![0, t, 1]
  have hmono : StrictMono s := Fin.strictMono_iff_lt_succ.mpr (fun i => by
    fin_cases i
    · exact ht.1
    · exact ht.2)
  have hsum := hL 2 s hmono rfl rfl
  rw [Fin.sum_univ_two] at hsum
  change dist (γ 0) (γ t) + dist (γ t) (γ 1) ≤ _ at hsum
  rw [dist_comm (γ 0)] at hsum
  apply (div_le_iff₀ hM).mpr
  linarith

/-- A fixed compact set acquires a uniform interior ball radius in a nested
open exhaustion. This is independent of the geometry of the approximants. -/
theorem eventually_uniform_ball_clearance {U K : Set Plane} {P : ℕ → Set Plane}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hopen : ∀ n, IsOpen (P n)) (hmono : Monotone P) (hcover : U ⊆ ⋃ n, P n) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ x ∈ K, ball x r ⊆ P n := by
  obtain ⟨r, hr, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨r, hr, (eventually_subset_of_exhaustion hK.cthickening hsub hopen hmono hcover).mono ?_⟩
  exact fun _ hp _ hx => (ball_subset_thickening hx r).trans
    ((thickening_subset_cthickening r K).trans hp)

/-- A compact set meets a uniformly bounded number of separated cuts. The
bound is the number of balls in a fixed finite cover of the compact set. -/
theorem eventually_finite_cutsMeeting {U K : Set Plane} {P : ℕ → Set Plane}
    {C : ℕ → Set Curve} {b : ℝ} (hb : 0 < b)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hopen : ∀ n, IsOpen (P n)) (hmono : Monotone P) (hcover : U ⊆ ⋃ n, P n)
    (hsep : ∀ n, CutSeparation (P n) (C n) b) :
    ∃ N : ℕ, ∀ᶠ n in atTop, (cutsMeeting K (C n)).Finite ∧
      Nat.card (cutsMeeting K (C n)) ≤ N := by
  classical
  obtain ⟨r, hr, hball⟩ := eventually_uniform_ball_clearance hU hK hKU hopen hmono hcover
  have hbr : 0 < b * r := mul_pos hb hr
  let B (x : K) := ball x.val (b * r / 3)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover B (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by positivity)⟩)
  refine ⟨s.card, hball.mono fun n hn => ?_⟩
  let I := cutsMeeting K (C n)
  have hpoint (γ : I) : ∃ x ∈ K, x ∈ cutInterior γ.val := γ.property.2
  choose x hxK hxC using hpoint
  have hex (γ : I) : ∃ q : s, x γ ∈ B q.val := by
    rcases mem_iUnion.mp (hs (hxK γ)) with ⟨q, hq⟩
    rcases mem_iUnion.mp hq with ⟨hqs, hxq⟩
    exact ⟨⟨q, hqs⟩, hxq⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro γ σ he
    by_contra hne
    have hsep' := hsep n γ.val γ.property.1 σ.val σ.property.1
      (fun heq => hne (Subtype.ext heq)) (x γ) (hxC γ) (x σ) (hxC σ)
      r hr (hn _ (hxK γ)) (hn _ (hxK σ))
    have hγ := mem_ball.mp (hf γ)
    have hσ := mem_ball.mp (hf σ)
    rw [← he] at hσ
    have htri := dist_triangle_right (x γ) (x σ) (f γ).val.val
    linarith
  have : Finite I := Finite.of_injective f hinj
  exact ⟨Set.toFinite _, by simpa using Nat.card_le_card_of_injective f hinj⟩

end Mo510489
