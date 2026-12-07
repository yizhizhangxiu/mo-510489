import Mo510489.Geometry
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.LocallyFinite

/-!
# Local convergence of cuts and compactness of paths

The two sequential conditions are the outputs needed from the geometric
diagonal extraction. The path limit itself uses Mathlib's Arzelà–Ascoli theorem.
-/

open Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction

namespace Mo510489

open OMA.S_mo_510489

/-- Interior limits of points on the approximating cuts belong to the limit cuts. -/
def NoStrayCutLimits (U S : Set Plane) (cuts : ℕ → Set Plane) : Prop :=
  ∀ (ns : ℕ → ℕ), StrictMono ns → ∀ (points : ℕ → Plane) (z : Plane),
    (∀ i, points i ∈ cuts (ns i)) → Tendsto points atTop (𝓝 z) → z ∈ U → z ∈ S

/-- A compact set in a nested open exhaustion eventually lies in one member. -/
theorem eventually_subset_of_exhaustion {Q U : Set Plane} (hQ : IsCompact Q)
    (hQU : Q ⊆ U) {P : ℕ → Set Plane} (hopen : ∀ n, IsOpen (P n))
    (hmono : Monotone P) (hcover : U ⊆ ⋃ n, P n) :
    ∀ᶠ n in atTop, Q ⊆ P n := by
  obtain ⟨n, hn⟩ := hQ.elim_directed_cover P hopen (hQU.trans hcover)
    (fun i j => ⟨max i j, hmono (le_max_left i j), hmono (le_max_right i j)⟩)
  exact (eventually_ge_atTop n).mono fun m hm => hn.trans (hmono hm)

/-- SAFE: no cuts can meet a fixed compact subset of the limit remainder
infinitely often, provided the cut sequence has no stray limits in the domain. -/
theorem eventually_subset_remainders {Q U S : Set Plane} (hQ : IsCompact Q)
    (hQU : Q ⊆ U \ S) {P cuts : ℕ → Set Plane}
    (hP : ∀ᶠ n in atTop, Q ⊆ P n)
    (no_stray : NoStrayCutLimits U S cuts) :
    ∀ᶠ n in atTop, Q ⊆ P n \ cuts n := by
  classical
  by_contra hSafe
  have hfreq : ∃ᶠ n in atTop, ∃ z ∈ Q, z ∈ cuts n := by
    change ¬ ∀ᶠ n in atTop, ¬ (∃ z ∈ Q, z ∈ cuts n)
    intro havoid
    apply hSafe
    filter_upwards [hP, havoid] with n hPn hn using
      fun z hz => ⟨hPn hz, fun h => hn ⟨z, hz, h⟩⟩
  obtain ⟨ns, hns, points_exist⟩ := extraction_of_frequently_atTop hfreq
  choose points hmem hcut using points_exist
  obtain ⟨z, hz, subseq, hsubseq, hlim⟩ := hQ.isSeqCompact hmem
  exact (hQU hz).2 (no_stray (ns ∘ subseq) (hns.comp hsubseq) (points ∘ subseq) z
    (fun i => hcut (subseq i)) hlim (hQU hz).1)

/-- A crosscut's open-interval image is relatively closed in its open domain. -/
theorem crosscut_interior_relClosed {U : Set Plane} (hU : IsOpen U)
    {γ : Curve} (hγ : IsCrosscut U γ) :
    IsClosed ((Subtype.val : U → Plane) ⁻¹' (γ '' Ioo 0 1)) := by
  have hdisjoint := disjoint_frontier_iff_isOpen.mpr hU
  have hclosed : IsClosed (γ '' interval) := (isCompact_Icc.image_of_continuousOn hγ.1).isClosed
  have heq : (Subtype.val : U → Plane) ⁻¹' (γ '' Ioo 0 1) =
      (Subtype.val : U → Plane) ⁻¹' (γ '' interval) := by
    ext z
    constructor
    · rintro ⟨t, ht, eq⟩
      exact ⟨t, mem_Icc_of_Ioo ht, eq⟩
    · rintro ⟨t, ht, eq⟩
      change t ∈ Icc (0 : ℝ) 1 at ht
      have h0 : t ≠ 0 := by
        rintro rfl
        have hx : γ 0 ∈ U := eq ▸ z.property
        exact (Set.disjoint_left.mp hdisjoint hγ.2.2.1) hx
      have h1 : t ≠ 1 := by
        rintro rfl
        have hx : γ 1 ∈ U := eq ▸ z.property
        exact (Set.disjoint_left.mp hdisjoint hγ.2.2.2.1) hx
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩, eq⟩
  rw [heq]
  exact hclosed.preimage continuous_subtype_val

/-- A family locally finite inside the domain has open remainder. -/
theorem isOpen_remainder_of_locallyFinite {U : Set Plane} (hU : IsOpen U)
    {cuts : Set Curve} (hcut : ∀ γ ∈ cuts, IsCrosscut U γ)
    (hloc : LocallyFinite
      (fun γ : cuts => (Subtype.val : U → Plane) ⁻¹' (γ.val '' Ioo 0 1))) :
    IsOpen (remainder U cuts) := by
  let removed : Set U := ⋃ γ : cuts, (Subtype.val : U → Plane) ⁻¹' (γ.val '' Ioo 0 1)
  have hc : IsClosed removed := hloc.isClosed_iUnion fun γ =>
    crosscut_interior_relClosed hU (hcut γ.val γ.property)
  have heq : (Subtype.val : U → Plane) '' removedᶜ = remainder U cuts := by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z.property, ?_⟩
      intro hm
      rcases mem_iUnion.mp hm with ⟨γ, hγ⟩
      rcases mem_iUnion.mp hγ with ⟨hc, hzγ⟩
      exact hz (mem_iUnion.mpr ⟨⟨γ, hc⟩, hzγ⟩)
    · rintro ⟨hz, hnot⟩
      refine ⟨⟨z, hz⟩, ?_, rfl⟩
      intro hz'
      rcases mem_iUnion.mp hz' with ⟨γ, hzγ⟩
      exact hnot (mem_iUnion.mpr ⟨γ.val, mem_iUnion.mpr ⟨γ.property, hzγ⟩⟩)
  rw [← heq]
  exact hU.isOpenMap_subtype_val _ hc.isOpen_compl

/-- The path length and clearance output (UP) of the polygonal input. -/
def UniformPath (G : Set Plane) (A : ℝ≥0) (x y : Plane) : Prop :=
  ∃ γ : Curve, IsPath G x y γ ∧
    LipschitzOnWith (A * ⟨dist x y, dist_nonneg⟩) γ interval ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∉ G,
      dist x y / (A : ℝ) * min t (1 - t) ≤ dist (γ t) z

private theorem exists_path_subsequence (γs : ℕ → Curve) (x : Plane) (K : ℝ≥0)
    (hγ : ∀ n, LipschitzOnWith K (γs n) interval) (h0 : ∀ n, γs n 0 = x) :
    ∃ (γ : Curve) (ns : ℕ → ℕ), StrictMono ns ∧ LipschitzOnWith K γ interval ∧
      ∀ t ∈ interval, Tendsto (fun n => γs (ns n) t) atTop (𝓝 (γ t)) := by
  classical
  have : CompactSpace interval := isCompact_iff_compactSpace.mp
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
  let paths : ℕ → interval →ᵇ Plane := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t => γs n t, (hγ n).continuousOn.domRestrict⟩
  have hpathsLip (n : ℕ) : LipschitzWith K (paths n) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    exact (hγ n).dist_le_mul _ s.property _ t.property
  have hrange : ∀ (f : interval →ᵇ Plane) (t : interval),
      f ∈ range paths → f t ∈ closedBall x K := by
    rintro _ t ⟨n, rfl⟩
    have ht : dist (t : ℝ) 0 ≤ 1 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
      exact t.property.2
    have h := (hγ n).dist_le_mul _ t.property _ (show (0 : ℝ) ∈ interval from ⟨le_rfl, zero_le_one⟩)
    rw [h0] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left ht K.2)
  have heq : Equicontinuous ((↑) : range paths → interval → Plane) :=
    (LipschitzWith.uniformEquicontinuous _ K (fun f => by
      obtain ⟨n, hn⟩ := f.property
      exact hn ▸ (hpathsLip n)) : UniformEquicontinuous ((↑) : range paths → interval → Plane)).equicontinuous
  have hcompact := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall x K) _
    hrange heq
  obtain ⟨g, _, ns, hns, hlim⟩ := hcompact.isSeqCompact
    (fun n => subset_closure (mem_range_self n))
  let clipped (t : ℝ) : interval := ⟨max 0 (min t 1), le_max_left _ _,
    max_le zero_le_one (min_le_right _ _)⟩
  let γ : Curve := fun t => g (clipped t)
  have clip_eq (t : ℝ) (ht : t ∈ interval) : clipped t = ⟨t, ht⟩ := by
    apply Subtype.ext
    exact (max_eq_right (le_min ht.1 zero_le_one)).trans (min_eq_left ht.2)
  have heval (t : ℝ) (ht : t ∈ interval) :
      Tendsto (fun n => γs (ns n) t) atTop (𝓝 (γ t)) := by
    have ev : Continuous (fun f : interval →ᵇ Plane => f ⟨t, ht⟩) :=
      (BoundedContinuousFunction.lipschitz_eval_const (⟨t, ht⟩ : interval)).continuous
    have hcomp : ((fun f : interval →ᵇ Plane => f ⟨t, ht⟩) ∘ (paths ∘ ns)) =
        (fun n => γs (ns n) t) := by
      funext n
      rfl
    change Tendsto _ atTop (𝓝 (g (clipped t)))
    rw [clip_eq t ht, ← hcomp]
    exact (ev.tendsto g).comp hlim
  refine ⟨γ, ns, hns, lipschitzOnWith_iff_dist_le_mul.mpr ?_, heval⟩
  intro s hs t ht
  exact le_of_tendsto ((heval s hs).dist (heval t ht)) <|
    Eventually.of_forall fun n => (hγ (ns n)).dist_le_mul _ hs _ ht

/-- The uniform paths survive in the limit when every forbidden point is
approximated by forbidden points of the exhausting sets. -/
theorem path_in_limit_of_uniformPaths {W : Set Plane} {G : ℕ → Set Plane}
    {A : ℝ≥0} (hA : 0 < A) {x y : Plane} (hx : x ∈ W) (hy : y ∈ W)
    (hpaths : ∀ n, UniformPath (G n) A x y)
    (obstacles : ∀ z ∉ W, ∃ p : ℕ → Plane,
      (∀ᶠ n in atTop, p n ∉ G n) ∧ Tendsto p atTop (𝓝 z)) :
    ∃ γ : Curve, IsPath W x y γ ∧ LengthLE γ ((A : ℝ) * dist x y) := by
  classical
  by_cases hxy : x = y
  · subst y
    refine ⟨fun _ => x, ⟨continuousOn_const, fun _ _ => hx, rfl, rfl⟩, ?_⟩
    intro n t _ _ _
    simp
  · choose γs hp hlip hgap using hpaths
    obtain ⟨γ, ns, hns, hγ, hlim⟩ := exists_path_subsequence γs x _ hlip
      (fun n => (hp n).2.2.1)
    have hn := hns.tendsto_atTop
    have h0 : γ 0 = x := by
      have ht := hlim 0 (show (0 : ℝ) ∈ interval from ⟨le_rfl, zero_le_one⟩)
      rw [show (fun n => γs (ns n) 0) = fun _ => x from funext fun n => (hp (ns n)).2.2.1] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have h1 : γ 1 = y := by
      have ht := hlim 1 (show (1 : ℝ) ∈ interval from ⟨zero_le_one, le_rfl⟩)
      rw [show (fun n => γs (ns n) 1) = fun _ => y from funext fun n => (hp (ns n)).2.2.2] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    refine ⟨γ, ⟨hγ.continuousOn, ?_, h0, h1⟩, length_le_of_lipschitz hγ⟩
    intro t ht
    by_cases ht0 : t = 0
    · simpa [ht0, h0] using hx
    by_cases ht1 : t = 1
    · simpa [ht1, h1] using hy
    change t ∈ Icc (0 : ℝ) 1 at ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    by_contra hz
    obtain ⟨p, havoid, hpLim⟩ := obstacles (γ t) hz
    have hdist := (hlim t ht).dist (hpLim.comp hn)
    have hbound := ge_of_tendsto hdist <| (hn.eventually havoid).mono fun n hpn =>
      hgap (ns n) t ht' (p (ns n)) hpn
    rw [dist_self] at hbound
    have hpositive : 0 < dist x y / (A : ℝ) * min t (1 - t) :=
      mul_pos (div_pos (dist_pos.mpr hxy) (by exact_mod_cast hA))
        (lt_min ht'.1 (sub_pos.mpr ht'.2))
    exact hpositive.not_ge hbound

/-- The limit remainder has quasiconvex path components when both directions
of local cut convergence and the uniform polygonal path estimate hold. -/
theorem componentsQuasiconvex_of_cut_exhaustion {U S : Set Plane}
    {P cuts : ℕ → Set Plane} {A : ℝ≥0} (hA : 0 < A)
    (hopen : ∀ n, IsOpen (P n)) (hmono : Monotone P)
    (hcover : U ⊆ ⋃ n, P n) (hsubset : ∀ n, P n ⊆ U)
    (no_stray : NoStrayCutLimits U S cuts)
    (recover : ∀ z ∈ S, ∃ p : ℕ → Plane,
      (∀ᶠ n in atTop, p n ∈ cuts n) ∧ Tendsto p atTop (𝓝 z))
    (uniform : ∀ n x y, (∃ γ : Curve, IsPath (P n \ cuts n) x y γ) →
      UniformPath (P n \ cuts n) A x y) :
    ComponentsQuasiconvex (U \ S) (A : ℝ) := by
  intro x hx y hy ⟨σ, hσ⟩ ε hε
  let Q := σ '' interval
  have hcompact : IsCompact Q := isCompact_Icc.image_of_continuousOn hσ.1
  have hQU : Q ⊆ U \ S := image_subset_iff.mpr hσ.2.1
  have hP := eventually_subset_of_exhaustion hcompact (fun _ hz => (hQU hz).1)
    hopen hmono hcover
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_subset_remainders hcompact hQU hP no_stray)
  have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id
  have hpaths (n : ℕ) : UniformPath (P (n + N) \ cuts (n + N)) A x y :=
    uniform (n + N) x y ⟨σ, hσ.1, fun t ht => hN _ (Nat.le_add_left N n) ⟨t, ht, rfl⟩,
      hσ.2.2⟩
  have hobstacles (z : Plane) (hz : z ∉ U \ S) : ∃ p : ℕ → Plane,
      (∀ᶠ n in atTop, p n ∉ P (n + N) \ cuts (n + N)) ∧ Tendsto p atTop (𝓝 z) := by
    by_cases hzS : z ∈ S
    · obtain ⟨p, hcut, hlim⟩ := recover z hzS
      exact ⟨fun n => p (n + N), (hshift.eventually hcut).mono fun _ hp hg => hg.2 hp,
        hlim.comp hshift⟩
    · have hzU : z ∉ U := fun h => hz ⟨h, hzS⟩
      exact ⟨fun _ => z, Eventually.of_forall fun n hg => hzU (hsubset (n + N) hg.1),
        tendsto_const_nhds⟩
  obtain ⟨γ, hγ, hlength⟩ := path_in_limit_of_uniformPaths hA hx hy hpaths hobstacles
  exact ⟨γ, hγ, fun n t hmono h0 h1 =>
    (hlength n t hmono h0 h1).trans (le_add_of_nonneg_right hε.le)⟩

/-- Assemble the limit crosscuts into the registered decomposition of a domain.
Local finiteness also supplies countability, since the open plane domain is
sigma-compact and each crosscut has a nonempty interior image. -/
theorem decomposes_of_cut_exhaustion {U : Set Plane} {C : Set Curve}
    {P cuts : ℕ → Set Plane} {A : ℝ≥0} (hA : 0 < A)
    (hU : IsOpen U) (hcross : ∀ γ ∈ C, IsCrosscut U γ)
    (hdisjoint : ∀ γ ∈ C, ∀ η ∈ C, γ ≠ η →
      Disjoint (γ '' Ioo 0 1) (η '' Ioo 0 1))
    (hloc : LocallyFinite
      (fun γ : C => (Subtype.val : U → Plane) ⁻¹' (γ.val '' Ioo 0 1)))
    (hopen : ∀ n, IsOpen (P n)) (hmono : Monotone P)
    (hcover : U ⊆ ⋃ n, P n) (hsubset : ∀ n, P n ⊆ U)
    (no_stray : NoStrayCutLimits U (⋃ γ ∈ C, γ '' Ioo 0 1) cuts)
    (recover : ∀ z ∈ (⋃ γ ∈ C, γ '' Ioo 0 1), ∃ p : ℕ → Plane,
      (∀ᶠ n in atTop, p n ∈ cuts n) ∧ Tendsto p atTop (𝓝 z))
    (uniform : ∀ n x y, (∃ γ : Curve, IsPath (P n \ cuts n) x y γ) →
      UniformPath (P n \ cuts n) A x y) :
    Decomposes U (A : ℝ) := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have hnonempty (γ : C) :
      ((Subtype.val : U → Plane) ⁻¹' (γ.val '' Ioo 0 1)).Nonempty := by
    have ht : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
    exact ⟨⟨γ.val (1 / 2), (hcross γ.val γ.property).2.2.2.2 ht⟩, ⟨1 / 2, ht, rfl⟩⟩
  have count : Countable C := Set.countable_univ_iff.mp (hloc.countable_univ hnonempty)
  refine ⟨C, count.to_set, hcross, hdisjoint, isOpen_remainder_of_locallyFinite hU hcross hloc, ?_⟩
  exact componentsQuasiconvex_of_cut_exhaustion hA hopen hmono hcover hsubset
    no_stray recover uniform

end Mo510489
