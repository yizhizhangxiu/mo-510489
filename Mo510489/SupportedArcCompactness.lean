import Mo510489.ArcParameters
import Mo510489.DiagonalCuts
import Mo510489.DiskBounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Geometric compactness for normalized Bishop cuts

A normalized cut carries its constant-speed parameters and its support
disk. The compactness theorem uses the length-to-chord bound for endpoint
separation and the endpoint angle bound to exclude the support circle.
-/

namespace Mo510489

open Set Filter Metric
open scoped Topology InnerProductSpace NNReal
open OMA.S_mo_510489

/-- The geometric data of a Bishop cut in constant-speed parametrization. -/
structure NormalizedCut (P : Set Plane) (γ : Curve) (M κ : ℝ) where
  params : ArcParameters
  center : Plane
  radius : ℝ
  parametrization : EqOn γ (planeTurningArc params) interval
  sweep : |params.2.2| ≤ 2 * Real.pi
  support : ball center radius ⊆ P
  contained : MapsTo γ interval (closedBall center radius)
  first_mem : γ 0 ∈ sphere center radius
  last_mem : γ 1 ∈ sphere center radius
  speed : ‖params.2.1‖ ≤ M * dist (γ 0) (γ 1)
  angle : κ * ‖params.2.1‖ * radius ≤
    |⟪Complex.orthonormalBasisOneI.repr params.2.1, γ 0 - center⟫_ℝ|

/-- The plane parametrization is Lipschitz with the norm of its initial
velocity, including at zero turn. -/
theorem lipschitzWith_planeTurningArc (p : ArcParameters) :
    LipschitzWith ‖p.2.1‖₊ (planeTurningArc p) := by
  have h : LipschitzOnWith ‖p.2.1‖₊ (turningArc p) (univ : Set ℝ) := by
    apply convex_univ.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t _ => (hasDerivAt_turningArc p t).hasDerivWithinAt)
    intro t _
    exact_mod_cast (show ‖p.2.1 * Complex.exp ((p.2.2 : ℂ) * Complex.I * (t : ℂ))‖ ≤
      ‖p.2.1‖ by rw [norm_mul, Complex.norm_exp]; simp [Complex.mul_re])
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [planeTurningArc, planeTurningArc, Complex.orthonormalBasisOneI.repr.isometry.dist_eq]
  exact h.dist_le_mul x (mem_univ x) y (mem_univ y)

/-- A parametrized cut satisfies the partition length bound as soon as its
initial speed satisfies the chord estimate. -/
theorem lengthLE_of_turningArc_speed {γ : Curve} {p : ArcParameters} {L : ℝ}
    (heq : EqOn γ (planeTurningArc p) interval) (hspeed : ‖p.2.1‖ ≤ L) :
    LengthLE γ L := by
  have hlip : LipschitzOnWith ‖p.2.1‖₊ γ interval := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [heq hx, heq hy]
    exact (lipschitzWith_planeTurningArc p).dist_le_mul x y
  exact fun n t ht h₀ h₁ => (length_le_of_lipschitz hlip n t ht h₀ h₁).trans hspeed

theorem NormalizedCut.length {P : Set Plane} {γ : Curve} {M κ : ℝ}
    (data : NormalizedCut P γ M κ) : LengthLE γ (M * dist (γ 0) (γ 1)) :=
  lengthLE_of_turningArc_speed data.parametrization data.speed

/-- The cut families on each polygon must be furnished in normalized
parametrization, in addition to the quantitative separation and path bounds. -/
def NormalizedBishopPolygonInput : Prop :=
  ∃ (A : ℝ≥0) (b M κ : ℝ), 1 ≤ A ∧ 0 < b ∧ 0 < M ∧ 0 < κ ∧
    ∀ P : Set Plane, JordanPolygon P →
      ∃ C : Set Curve, (∀ γ ∈ C, IsCrosscut P γ ∧ Nonempty (NormalizedCut P γ M κ)) ∧
        CutSeparation P C b ∧
        ∀ x y, (∃ γ : Curve, IsPath (remainder P C) x y γ) →
          UniformPath (remainder P C) A x y

private theorem isCrosscut_after_parameter_limit {U : Set Plane} {P : ℕ → Set Plane}
    (hU : IsOpen U) (hP : ∀ n, IsOpen (P n)) (hmono : Monotone P)
    (hcover : U ⊆ ⋃ n, P n) (hsub : ∀ n, P n ⊆ U)
    {M κ : ℝ} (hκ : 0 < κ) {f : ℕ → Curve}
    (v : ∀ n, NormalizedCut (P n) (f n) M κ) (hcross : ∀ n, IsCrosscut (P n) (f n))
    {p : ArcParameters} {c : Plane} {r : ℝ}
    (hp : Tendsto (fun n => (v n).params) atTop (𝓝 p))
    (hc : Tendsto (fun n => (v n).center) atTop (𝓝 c))
    (hr : Tendsto (fun n => (v n).radius) atTop (𝓝 r))
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ᶠ n in atTop, δ ≤ dist (f n 0) (f n 1)) :
    IsCrosscut U (planeTurningArc p) ∧ TendstoUniformlyOn f (planeTurningArc p) atTop interval := by
  let γ := planeTurningArc p
  have huni : TendstoUniformlyOn f γ atTop interval := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact (Metric.tendstoUniformlyOn_iff.mp (planeTurningArc_uniform_of_tendsto hp) ε hε).mono
      (fun n hn t ht => by rw [(v n).parametrization ht]; exact hn t ht)
  have h0i : (0 : ℝ) ∈ interval := ⟨le_rfl, zero_le_one⟩
  have h1i : (1 : ℝ) ∈ interval := ⟨zero_le_one, le_rfl⟩
  have hg0 := huni.tendsto_at h0i
  have hg1 := huni.tendsto_at h1i
  have hag : γ 0 ∈ frontier U := frontier_of_tendsto_exhaustion hU hP hmono hcover hsub hg0
    (Eventually.of_forall (fun n => (hcross n).2.2.1))
  have hbg : γ 1 ∈ frontier U := frontier_of_tendsto_exhaustion hU hP hmono hcover hsub hg1
    (Eventually.of_forall (fun n => (hcross n).2.2.2.1))
  have hsep := ge_of_tendsto (hg0.dist hg1) hgap
  have hab : γ 0 ≠ γ 1 := dist_pos.mp (hδ.trans_le hsep)
  have hball : ball c r ⊆ U := ball_subset_of_tendsto_support_disks hc hr
    (Eventually.of_forall (fun n => (v n).support.trans (hsub n)))
  have hclosed : MapsTo γ interval (closedBall c r) := by
    intro t ht
    exact mem_closedBall.mpr (le_of_tendsto_of_tendsto' ((huni.tendsto_at ht).dist hc) hr
      (fun n => mem_closedBall.mp ((v n).contained ht)))
  have hsa : γ 0 ∈ sphere c r := by
    apply mem_sphere.mpr
    refine tendsto_nhds_unique (hg0.dist hc) ?_
    convert hr using 1
    exact funext fun n => mem_sphere.mp (v n).first_mem
  have hsb : γ 1 ∈ sphere c r := by
    apply mem_sphere.mpr
    refine tendsto_nhds_unique (hg1.dist hc) ?_
    convert hr using 1
    exact funext fun n => mem_sphere.mp (v n).last_mem
  have hrpos : 0 < r := by
    have htri := dist_triangle_right (γ 0) (γ 1) c
    rw [mem_sphere.mp hsa, mem_sphere.mp hsb] at htri
    linarith
  have hw := le_of_tendsto_of_tendsto'
    (continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hp)).abs
    tendsto_const_nhds (fun n => (v n).sweep)
  have hvelocity : Tendsto (fun n => (v n).params.2.1) atTop (𝓝 p.2.1) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hp
  have hproj := Complex.orthonormalBasisOneI.repr.continuous.continuousAt.tendsto.comp hvelocity
  have hangle := le_of_tendsto_of_tendsto' ((tendsto_const_nhds.mul hvelocity.norm).mul hr)
    (hproj.inner (hg0.sub hc)).abs (fun n => (v n).angle)
  exact ⟨isCrosscut_planeTurningArc hκ hrpos hw hab hag hbg hball hclosed hsa hsb hangle, huni⟩

/-- From a sequence of normalized supported cuts meeting a compact set in
the domain, take a subsequence converging uniformly to a legal crosscut. -/
theorem exists_supportedCut_subsequence {U K : Set Plane} {P : ℕ → Set Plane}
    (hU : IsOpen U) (hhalf : ComplementMeetsOpenHalfPlanes U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hP : ∀ n, IsOpen (P n)) (hmono : Monotone P)
    (hcover : U ⊆ ⋃ n, P n) (hsub : ∀ n, P n ⊆ U)
    {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ) {f : ℕ → Curve}
    (v : ∀ n, NormalizedCut (P n) (f n) M κ) (hcross : ∀ n, IsCrosscut (P n) (f n))
    (hits : ∀ n, (K ∩ cutInterior (f n)).Nonempty) :
    ∃ (ns : ℕ → ℕ) (γ : Curve), StrictMono ns ∧ IsCrosscut U γ ∧
      TendstoUniformlyOn (f ∘ ns) γ atTop interval := by
  classical
  choose z hzK hzCut using hits
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  obtain ⟨R, hR, hRbound⟩ := radius_bound_of_complementMeetsOpenHalfPlanes hhalf hK.isBounded
  have hzClose (n : ℕ) : z n ∈ closedBall (v n).center (v n).radius := by
    obtain ⟨t, ht, htEq⟩ := hzCut n
    exact htEq ▸ (v n).contained (mem_Icc_of_Ioo ht)
  have hr (n : ℕ) : (v n).radius ≤ R :=
    hRbound _ _ ((v n).support.trans (hsub n)) ⟨z n, hzK n, hzClose n⟩
  have hc (n : ℕ) : ‖(v n).center‖ ≤ B + R := by
    have hd := norm_sub_norm_le (v n).center (z n)
    rw [← dist_eq_norm, dist_comm] at hd
    linarith [mem_closedBall.mp (hzClose n), hr n, hB _ (hzK n)]
  have hp0 (n : ℕ) : ‖(v n).params.1‖ ≤ B + 2 * R := by
    have hi := (v n).parametrization (show (0 : ℝ) ∈ interval from ⟨le_rfl, zero_le_one⟩)
    rw [planeTurningArc, turningArc_zero] at hi
    rw [← Complex.orthonormalBasisOneI.repr.norm_map, ← hi]
    have hd := norm_sub_norm_le (f n 0) (v n).center
    rw [← dist_eq_norm, mem_sphere.mp (v n).first_mem] at hd
    linarith [hc n, hr n]
  have hpv (n : ℕ) : ‖(v n).params.2.1‖ ≤ 2 * M * R := by
    have htri := dist_triangle_right (f n 0) (f n 1) (v n).center
    rw [mem_sphere.mp (v n).first_mem, mem_sphere.mp (v n).last_mem] at htri
    have hmul := mul_le_mul_of_nonneg_left (hr n) hM.le
    have hmul' := mul_le_mul_of_nonneg_left htri hM.le
    linarith [(v n).speed]
  obtain ⟨ε, hε, hclear⟩ := eventually_uniform_ball_clearance hU hK hKU hP hmono hcover
  have hend : ∀ᶠ n in atTop, 2 * ε / M ≤ dist (f n 0) (f n 1) := by
    filter_upwards [hclear] with n hn
    obtain ⟨t, ht, he⟩ := hzCut n
    have hb (w : Plane) (hw : w ∈ frontier (P n)) : ε ≤ dist (z n) w := by
      by_contra! hd
      have hm := hn (z n) (hzK n) (mem_ball.mpr (by rwa [dist_comm]))
      exact (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr (hP n)) hw) hm
    refine endpoint_separation_of_length_bound ht hM (v n).length ?_ ?_
    · rw [he]; exact hb _ (hcross n).2.2.1
    · rw [he]; exact hb _ (hcross n).2.2.2.1
  let S : Set (ArcParameters × Plane × ℝ) :=
    (closedBall (0 : ℂ) (B + 2 * R) ×ˢ
      (closedBall (0 : ℂ) (2 * M * R) ×ˢ Icc (-(2 * Real.pi)) (2 * Real.pi))) ×ˢ
      (closedBall (0 : Plane) (B + R) ×ˢ Icc (0 : ℝ) R)
  have hS : IsCompact S :=
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod isCompact_Icc)).prod
      ((isCompact_closedBall _ _).prod isCompact_Icc)
  let data (n : ℕ) : ArcParameters × Plane × ℝ := ((v n).params, (v n).center, (v n).radius)
  have hdata (n : ℕ) : data n ∈ S := by
    exact ⟨⟨by simpa [mem_closedBall] using hp0 n, by simpa [mem_closedBall] using hpv n,
      abs_le.mp (v n).sweep⟩, by simpa [mem_closedBall] using hc n,
      nonneg_of_mem_sphere (v n).first_mem, hr n⟩
  obtain ⟨⟨p, c, r⟩, _, ns, hns, hlim⟩ := hS.isSeqCompact hdata
  have hcover' : U ⊆ ⋃ n, P (ns n) := by
    intro w hw
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hw)
    exact mem_iUnion.mpr ⟨j, hmono (hns.id_le j) hj⟩
  change Tendsto (data ∘ ns) atTop (𝓝 (p, c, r)) at hlim
  have hp : Tendsto (fun n => (v (ns n)).params) atTop (𝓝 p) :=
    (continuous_fst.tendsto (p, c, r)).comp hlim
  have hc' : Tendsto (fun n => (v (ns n)).center) atTop (𝓝 c) :=
    ((continuous_fst.comp continuous_snd).tendsto (p, c, r)).comp hlim
  have hr' : Tendsto (fun n => (v (ns n)).radius) atTop (𝓝 r) :=
    ((continuous_snd.comp continuous_snd).tendsto (p, c, r)).comp hlim
  have h := isCrosscut_after_parameter_limit hU (fun n => hP (ns n))
    (hmono.comp hns.monotone) hcover' (fun n => hsub (ns n))
    hκ (fun n => v (ns n)) (fun n => hcross (ns n)) hp hc' hr'
    (div_pos (mul_pos (by norm_num) hε) hM) (hns.tendsto_atTop.eventually hend)
  exact ⟨ns, planeTurningArc p, hns, h.1, h.2⟩

/-- With the polygon enclosure and normalized Bishop constructions as
inputs, the analytic and limit arguments prove the exact statement. -/
theorem crosscutDecomposition_of_normalized_polygon_inputs
    (enclosure : ∀ U : Set Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U →
      ComplementMeetsOpenHalfPlanes U → JordanEnclosure U)
    (bishop : NormalizedBishopPolygonInput) : CrosscutDecomposition := by
  classical
  obtain ⟨A, b, M, κ, hA, hb, hM, hκ, finiteBishop⟩ := bishop
  apply crosscutDecomposition_of_halfPlane_restriction (A : ℝ) (by exact_mod_cast hA)
  intro U hU hs hhalf
  obtain ⟨P, hP, hnext, hUnion⟩ :=
    exists_nested_jordan_polygons_of_enclosure hU hs (enclosure U hU hs hhalf)
  choose C hcut hsep hpath using fun n => finiteBishop (P n) (hP n).1
  have hopen (n : ℕ) := (hP n).2.1
  have hmono : Monotone P := monotone_nat_of_le_succ fun n => subset_closure.trans (hnext n)
  have hsub (n : ℕ) : P n ⊆ U := hUnion ▸ subset_iUnion P n
  refine decomposes_of_singleCut_compactness (zero_lt_one.trans_le hA) hb hU
    hopen (fun n => (hP n).2.2) hnext hUnion hsep hpath ?_
  intro j ns hns f hf
  have hcover' : U ⊆ ⋃ n, P (ns n) := by
    intro w hw
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hUnion.ge hw)
    exact mem_iUnion.mpr ⟨k, hmono (hns.id_le k) hk⟩
  exact exists_supportedCut_subsequence hU hhalf (hP j).2.2
    ((hnext j).trans (hsub (j + 1))) (fun n => hopen (ns n))
    (hmono.comp hns.monotone) hcover' (fun n => hsub (ns n)) hM hκ
    (fun n => (hcut (ns n) (f n) (hf n).1).2.some)
    (fun n => (hcut (ns n) (f n) (hf n).1).1) (fun n => (hf n).2)

end Mo510489
