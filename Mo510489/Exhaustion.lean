import Mo510489.Complement
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Analysis.Convex.PathConnected

/-!
# Relatively compact planar exhaustions

Finite unions of axis-aligned open squares give a concrete inner
approximation. A separate refinement hypothesis yields Jordan polygons.
-/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 hiding IsSimplyConnected

/-- An open square in the two Euclidean coordinates. -/
def openSquare (c : Plane) (r : ℝ) : Set Plane :=
  {z | ∀ i : Fin 2, dist (z i) (c i) < r}

/-- The coordinate inequalities defining a square are strict. -/
theorem isOpen_openSquare (c : Plane) (r : ℝ) : IsOpen (openSquare c r) := by
  have heq : openSquare c r = ⋂ i : Fin 2, (fun z : Plane => z i) ⁻¹' ball (c i) r := by
    ext z
    simp [openSquare, mem_ball]
  rw [heq]
  exact isOpen_iInter_of_finite (fun i => isOpen_ball.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i))

private theorem mem_openSquare_self (c : Plane) {r : ℝ} (hr : 0 < r) :
    c ∈ openSquare c r := fun i => by simpa using hr

theorem openSquare_subset_closedBall (c : Plane) {r : ℝ} (hr : 0 < r) :
    openSquare c r ⊆ closedBall c (2 * r) := by
  intro z hz
  have h0 := hz 0
  have h1 := hz 1
  have h0sq := pow_le_pow_left₀ (dist_nonneg (x := z 0) (y := c 0)) h0.le 2
  have h1sq := pow_le_pow_left₀ (dist_nonneg (x := z 1) (y := c 1)) h1.le 2
  have hs : dist z c ^ 2 ≤ (2 * r) ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
    nlinarith [sq_nonneg r]
  exact mem_closedBall.mpr ((sq_le_sq₀ dist_nonneg (by positivity)).mp hs)

theorem isPathConnected_openSquare (c : Plane) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (openSquare c r) := by
  apply Convex.isPathConnected _ ⟨c, mem_openSquare_self c hr⟩
  intro z hz w hw a b ha hb hab i
  have hs := convex_ball (c i) r (show z i ∈ ball (c i) r from hz i)
    (show w i ∈ ball (c i) r from hw i) ha hb hab
  simpa only [PiLp.add_apply, PiLp.smul_apply, mem_ball] using hs

/-- A finite open union of axis-aligned squares. -/
def FiniteSquareUnion (P : Set Plane) : Prop :=
  ∃ s : Finset (Plane × ℝ), (∀ q ∈ s, 0 < q.2) ∧
    P = ⋃ q ∈ s, openSquare q.1 q.2

private theorem exists_finite_square_neighborhood {U K : Set Plane} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ s : Finset (Plane × ℝ), (∀ q ∈ s, q.1 ∈ K ∧ 0 < q.2) ∧
      K ⊆ (⋃ q ∈ s, openSquare q.1 q.2) ∧
      IsCompact (closure (⋃ q ∈ s, openSquare q.1 q.2)) ∧
      closure (⋃ q ∈ s, openSquare q.1 q.2) ⊆ U := by
  classical
  have hr (c : K) : ∃ r > 0, closedBall c.val (2 * r) ⊆ U := by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU c.val (hKU c.property)
    refine ⟨ε / 4, by positivity, fun _ hz => hεU (mem_ball.mpr ?_)⟩
    exact (mem_closedBall.mp hz).trans_lt (by linarith)
  choose r hrpos hrU using hr
  let boxes (c : K) := openSquare c.val (r c)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover boxes
    (fun c => isOpen_openSquare c.val (r c))
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_openSquare_self z (hrpos ⟨z, hz⟩)⟩)
  let f (c : K) : Plane × ℝ := (c.val, r c)
  let W := ⋃ q ∈ t.image f, openSquare q.1 q.2
  let C := ⋃ c ∈ t, closedBall c.val (2 * r c)
  have hcompact : IsCompact C := t.isCompact_biUnion (fun c _ => isCompact_closedBall _ _)
  have hWC : W ⊆ C := by
    intro z hz
    rcases mem_iUnion.mp hz with ⟨q, hq⟩
    rcases mem_iUnion.mp hq with ⟨hqt, hzq⟩
    rcases Finset.mem_image.mp hqt with ⟨c, hc, rfl⟩
    exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, openSquare_subset_closedBall _ (hrpos c) hzq⟩⟩
  have hcl : closure W ⊆ C := closure_minimal hWC hcompact.isClosed
  refine ⟨t.image f, ?_, ?_, hcompact.of_isClosed_subset isClosed_closure hcl, hcl.trans ?_⟩
  · intro q hq
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨c.property, hrpos c⟩
  · intro z hz
    rcases mem_iUnion.mp (ht hz) with ⟨c, hc⟩
    rcases mem_iUnion.mp hc with ⟨hct, hzc⟩
    exact mem_iUnion.mpr ⟨f c, mem_iUnion.mpr ⟨Finset.mem_image_of_mem f hct, hzc⟩⟩
  · intro z hz
    rcases mem_iUnion.mp hz with ⟨c, hc⟩
    rcases mem_iUnion.mp hc with ⟨_, hzc⟩
    exact hrU c hzc

/-- Take a compact subset of a path-connected open domain and attach finitely many
paths and closed balls to place it in a compact path-connected subset. -/
theorem exists_compact_pathConnected_superset {U K : Set Plane}
    (hU : IsOpen U) (hpc : IsPathConnected U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ T : Set Plane, K ⊆ T ∧ T ⊆ U ∧ IsCompact T ∧ IsPathConnected T := by
  classical
  obtain ⟨x, hx⟩ := hpc.nonempty
  have hlocal (z : K) : ∃ r > 0, closedBall z.val r ⊆ U := by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU z.val (hKU z.property)
    exact ⟨ε / 2, by positivity, fun _ hz => hεU (mem_ball.mpr
      ((mem_closedBall.mp hz).trans_lt (by linarith)))⟩
  choose r hr hball using hlocal
  have hJoin (z : K) : JoinedIn U x z.val := hpc.joinedIn x hx z.val (hKU z.property)
  choose path hpath using hJoin
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z : K => ball z.val (r z))
    (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr ⟨z, hz⟩)⟩)
  let part (z : K) : Set Plane := range (path z) ∪ closedBall z.val (r z)
  have : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected
      ⟨0, le_rfl, zero_le_one⟩)
  have hxpart (z : K) : x ∈ part z := Or.inl ⟨0, (path z).source⟩
  have hpartpc (z : K) : IsPathConnected (part z) :=
    (isPathConnected_range (path z).continuous).union
      ((convex_closedBall z.val (r z)).isPathConnected
        ⟨z.val, mem_closedBall_self (hr z).le⟩)
      ⟨z.val, ⟨1, (path z).target⟩, mem_closedBall_self (hr z).le⟩
  let T := {x} ∪ ⋃ z ∈ s, part z
  refine ⟨T, ?_, ?_, isCompact_singleton.union (s.isCompact_biUnion (fun z _ =>
    (isCompact_range (path z).continuous).union (isCompact_closedBall _ _))), ?_⟩
  · intro w hw
    rcases mem_iUnion.mp (hs hw) with ⟨z, hz⟩
    rcases mem_iUnion.mp hz with ⟨hzs, hwz⟩
    exact Or.inr (mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hzs, Or.inr (ball_subset_closedBall hwz)⟩⟩)
  · rintro w (hw | hw)
    · exact (mem_singleton_iff.mp hw).symm ▸ hx
    · rcases mem_iUnion.mp hw with ⟨z, hz⟩
      rcases mem_iUnion.mp hz with ⟨_, hwz⟩
      rcases hwz with ⟨t, rfl⟩ | hwz
      · exact hpath z t
      · exact hball z hwz
  · refine ⟨x, Or.inl rfl, ?_⟩
    rintro w (hw | hw)
    · have he : w = x := hw
      subst w
      exact JoinedIn.refl (Or.inl rfl)
    · rcases mem_iUnion.mp hw with ⟨z, hz⟩
      rcases mem_iUnion.mp hz with ⟨hzs, hwz⟩
      exact ((hpartpc z).joinedIn x (hxpart z) w hwz).mono
        (fun _ hp => Or.inr (mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hzs, hp⟩⟩))

/-- A relatively compact, path-connected finite square union around any given
compact subset. Every square center lies in a common path-connected subset. -/
theorem exists_pathConnected_square_neighborhood {U K : Set Plane}
    (hU : IsOpen U) (hpc : IsPathConnected U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ P : Set Plane, FiniteSquareUnion P ∧ IsPathConnected P ∧ IsOpen P ∧
      K ⊆ P ∧ IsCompact (closure P) ∧ closure P ⊆ U := by
  obtain ⟨T, hKT, hTU, hTc, hTpc⟩ := exists_compact_pathConnected_superset hU hpc hK hKU
  obtain ⟨s, hcenters, hTP, hcl, hclU⟩ := exists_finite_square_neighborhood hU hTc hTU
  let P := ⋃ q ∈ s, openSquare q.1 q.2
  refine ⟨P, ⟨s, fun q hq => (hcenters q hq).2, rfl⟩, ?_,
    isOpen_iUnion (fun q => isOpen_iUnion (fun _ => isOpen_openSquare q.1 q.2)),
    hKT.trans hTP, hcl, hclU⟩
  obtain ⟨x, hx⟩ := hTpc.nonempty
  refine ⟨x, hTP hx, fun y hy => ?_⟩
  rcases mem_iUnion.mp hy with ⟨q, hq⟩
  rcases mem_iUnion.mp hq with ⟨hqs, hyq⟩
  obtain ⟨hqT, hqr⟩ := hcenters q hqs
  exact ((hTpc.joinedIn x hx q.1 hqT).mono hTP).trans
    (((isPathConnected_openSquare q.1 hqr).joinedIn q.1
      (mem_openSquare_self _ hqr) y hyq).mono
      (fun _ hw => mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hqs, hw⟩⟩))

/-- A cofinal supply of relatively compact open refinements can be made into
a nested exhaustion. This handles the sequence bookkeeping for Jordan polygons. -/
theorem exists_nested_exhaustion_of_compact_refinement {U : Set Plane} (hU : IsOpen U)
    (Good : Set Plane → Prop)
    (refineK : ∀ K : Set Plane, IsCompact K → K ⊆ U →
      ∃ P : Set Plane, Good P ∧ IsOpen P ∧ K ⊆ P ∧
        IsCompact (closure P) ∧ closure P ⊆ U) :
    ∃ P : ℕ → Set Plane, (∀ n, Good (P n) ∧ IsOpen (P n) ∧ IsCompact (closure (P n))) ∧
      (∀ n, closure (P n) ⊆ P (n + 1)) ∧ (⋃ n, P n) = U := by
  classical
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let K (n : ℕ) : Set Plane := Subtype.val '' compactCovering U n
  have hKc (n : ℕ) : IsCompact (K n) :=
    (isCompact_compactCovering U n).image continuous_subtype_val
  have hKU (n : ℕ) : K n ⊆ U := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hKcover (x : Plane) (hx : x ∈ U) : ∃ n, x ∈ K n := by
    let z : U := ⟨x, hx⟩
    obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp (iUnion_compactCovering U) z
    exact ⟨n, z, hn, rfl⟩
  let State := {P : Set Plane // Good P ∧ IsOpen P ∧
    IsCompact (closure P) ∧ closure P ⊆ U}
  have hex (n : ℕ) (L : Set Plane) (hL : IsCompact L) (hLU : L ⊆ U) :
      ∃ p : State, K n ∪ L ⊆ p.val := by
    obtain ⟨P, hG, hPo, hsub, hPc, hPU⟩ :=
      refineK (K n ∪ L) ((hKc n).union hL) (union_subset (hKU n) hLU)
    exact ⟨⟨P, hG, hPo, hPc, hPU⟩, hsub⟩
  let state : ℕ → State := Nat.rec (Classical.choose (hex 0 ∅ isCompact_empty (empty_subset U)))
    (fun n p => Classical.choose (hex (n + 1) (closure p.val) p.property.2.2.1 p.property.2.2.2))
  have hnest (n : ℕ) : K (n + 1) ∪ closure (state n).val ⊆ (state (n + 1)).val :=
    Classical.choose_spec (hex (n + 1) (closure (state n).val)
      (state n).property.2.2.1 (state n).property.2.2.2)
  refine ⟨fun n => (state n).val, fun n => ⟨(state n).property.1, (state n).property.2.1,
    (state n).property.2.2.1⟩, fun n => subset_union_right.trans (hnest n), ?_⟩
  apply subset_antisymm
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact (state n).property.2.2.2 (subset_closure hn)
  · intro x hx
    obtain ⟨n, hn⟩ := hKcover x hx
    refine mem_iUnion.mpr ⟨n, ?_⟩
    cases n with
    | zero => exact (Classical.choose_spec (hex 0 ∅ isCompact_empty (empty_subset U))) (Or.inl hn)
    | succ n => exact hnest n (Or.inl hn)

/-- Every simply connected open domain has an inner exhaustion by
path-connected finite unions of open squares with compact closures. -/
theorem exists_nested_pathConnected_square_exhaustion {U : Set Plane}
    (hU : IsOpen U) (hs : OMA.S_mo_510489.IsSimplyConnected U) :
    ∃ P : ℕ → Set Plane, (∀ n, (FiniteSquareUnion (P n) ∧ IsPathConnected (P n)) ∧
      IsOpen (P n) ∧ IsCompact (closure (P n))) ∧
      (∀ n, closure (P n) ⊆ P (n + 1)) ∧ (⋃ n, P n) = U := by
  apply exists_nested_exhaustion_of_compact_refinement hU
    (fun P => FiniteSquareUnion P ∧ IsPathConnected P)
  intro K hK hKU
  obtain ⟨P, hsquares, hpath, ho, hsub, hc, hCU⟩ :=
    exists_pathConnected_square_neighborhood hU (simplyConnected_of_registered hs).isPathConnected hK hKU
  exact ⟨P, ⟨hsquares, hpath⟩, ho, hsub, hc, hCU⟩

end Mo510489
