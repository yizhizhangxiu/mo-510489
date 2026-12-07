import Mo510489.Compactness
import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# Boundary behavior of limiting support disks and crosscuts
-/

namespace Mo510489

open Set Metric Filter
open scoped Topology
open OMA.S_mo_510489

/-- Strictly interior points of the limiting disk eventually lie in the
approximating disks. -/
theorem ball_subset_of_tendsto_support_disks {U : Set Plane}
    {centers : ℕ → Plane} {radii : ℕ → ℝ} {c : Plane} {r : ℝ}
    (hc : Tendsto centers atTop (𝓝 c)) (hr : Tendsto radii atTop (𝓝 r))
    (hU : ∀ᶠ n in atTop, ball (centers n) (radii n) ⊆ U) :
    ball c r ⊆ U := by
  intro z hz
  have hdist : Tendsto (fun n => dist z (centers n)) atTop (𝓝 (dist z c)) :=
    tendsto_const_nhds.dist hc
  exact ((hU.and (hdist.eventually_lt hr (mem_ball.mp hz))).mono
    (fun _ ⟨hsub, hn⟩ => hsub (mem_ball.mpr hn))).exists.choose_spec

/-- Limits of boundary points of a nested open exhaustion are on the original
boundary. Compact containment prevents a boundary point flowing into the interior. -/
theorem frontier_of_tendsto_exhaustion {U : Set Plane} {P : ℕ → Set Plane}
    (hU : IsOpen U) (hP : ∀ n, IsOpen (P n)) (hmono : Monotone P)
    (hcover : U ⊆ ⋃ n, P n) (hsub : ∀ n, P n ⊆ U)
    {points : ℕ → Plane} {a : Plane} (ha : Tendsto points atTop (𝓝 a))
    (hboundary : ∀ᶠ n in atTop, points n ∈ frontier (P n)) :
    a ∈ frontier U := by
  rw [frontier, hU.interior_eq]
  refine ⟨isClosed_closure.mem_of_tendsto ha (hboundary.mono fun n hn =>
    closure_mono (hsub n) (frontier_subset_closure hn)), ?_⟩
  intro haU
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU a haU
  have hclosed : closedBall a (ε / 2) ⊆ U := fun _ hz =>
    hεU (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith)))
  have hevent := eventually_subset_of_exhaustion (isCompact_closedBall a (ε / 2))
    hclosed hP hmono hcover
  have hnear : ∀ᶠ n in atTop, points n ∈ ball a (ε / 2) :=
    ha.eventually (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  have hfalse : ∀ᶠ _ in (atTop : Filter ℕ), False := by
    filter_upwards [hevent, hnear, hboundary] with n hclosedP hn hbd
    exact (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr (hP n)) hbd)
      (hclosedP (ball_subset_closedBall hn))
  exact hfalse.exists.choose_spec

/-- A limiting arc inside a closed support disk is a crosscut when the
support circle touches the arc only at its two frontier endpoints. -/
theorem isCrosscut_of_limit_disk {U : Set Plane} {γ : Curve} {c : Plane} {r : ℝ}
    (hγ : ContinuousOn γ interval) (hinj : InjOn γ interval)
    (h0 : γ 0 ∈ frontier U) (h1 : γ 1 ∈ frontier U) (hball : ball c r ⊆ U)
    (hclosed : MapsTo γ interval (closedBall c r))
    (hcontact : ∀ t ∈ interval, γ t ∈ sphere c r → γ t = γ 0 ∨ γ t = γ 1) :
    IsCrosscut U γ := by
  refine ⟨hγ, hinj, h0, h1, fun t ht => hball (mem_ball.mpr ?_)⟩
  have ht' : t ∈ interval := mem_Icc_of_Ioo ht
  have hle := mem_closedBall.mp (hclosed ht')
  refine lt_of_le_of_ne hle (fun heq => ?_)
  rcases hcontact t ht' (mem_sphere.mpr heq) with h | h
  · exact (ne_of_gt ht.1) (hinj ht' ⟨le_rfl, zero_le_one⟩ h)
  · exact (ne_of_lt ht.2) (hinj ht' ⟨zero_le_one, le_rfl⟩ h)

/-- Two distinct circles in the plane with two shared endpoints have no
third point of contact, so a limiting circular arc is a crosscut. -/
theorem isCrosscut_of_limit_circular_arc {U : Set Plane} {γ : Curve}
    {S support : EuclideanGeometry.Sphere Plane} (hne : S ≠ support)
    (hγ : ContinuousOn γ interval) (hinj : InjOn γ interval)
    (h0 : γ 0 ∈ frontier U) (h1 : γ 1 ∈ frontier U)
    (hball : ball support.center support.radius ⊆ U)
    (hclosed : MapsTo γ interval (closedBall support.center support.radius))
    (hS : ∀ t ∈ interval, γ t ∈ S) (ha : γ 0 ∈ support) (hb : γ 1 ∈ support) :
    IsCrosscut U γ := by
  refine isCrosscut_of_limit_disk hγ hinj h0 h1 hball hclosed ?_
  have hmem0 : (0 : ℝ) ∈ interval := ⟨le_rfl, zero_le_one⟩
  have hmem1 : (1 : ℝ) ∈ interval := ⟨zero_le_one, le_rfl⟩
  have hab : γ 0 ≠ γ 1 := fun h => zero_ne_one (hinj hmem0 hmem1 h)
  intro t ht htS
  exact EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    (V := Plane) (by simp [Plane]) hne hab (hS 0 hmem0) (hS 1 hmem1) (hS t ht) ha hb htS

/-- A limiting straight segment is a crosscut since the open chord of a
Euclidean closed disk lies in its open interior. -/
theorem isCrosscut_of_limit_segment {U : Set Plane} {γ : Curve} {c : Plane} {r : ℝ}
    (hγ : ContinuousOn γ interval) (hinj : InjOn γ interval)
    (h0 : γ 0 ∈ frontier U) (h1 : γ 1 ∈ frontier U) (hball : ball c r ⊆ U)
    (ha : γ 0 ∈ closedBall c r) (hb : γ 1 ∈ closedBall c r)
    (hseg : MapsTo γ interval (segment ℝ (γ 0) (γ 1))) :
    IsCrosscut U γ := by
  have hmem0 : (0 : ℝ) ∈ interval := ⟨le_rfl, zero_le_one⟩
  have hmem1 : (1 : ℝ) ∈ interval := ⟨zero_le_one, le_rfl⟩
  have hab : γ 0 ≠ γ 1 := fun h => zero_ne_one (hinj hmem0 hmem1 h)
  refine ⟨hγ, hinj, h0, h1, fun t ht => hball (openSegment_subset_ball_of_ne ha hb hab ?_)⟩
  have ht' : t ∈ interval := mem_Icc_of_Ioo ht
  have hs := hseg ht'
  rw [← insert_endpoints_openSegment] at hs
  rcases mem_insert_iff.mp hs with h | hs
  · exact ((ne_of_gt ht.1) (hinj ht' hmem0 h)).elim
  rcases mem_insert_iff.mp hs with h | hs
  · exact ((ne_of_lt ht.2) (hinj ht' hmem1 h)).elim
  · exact hs

end Mo510489
