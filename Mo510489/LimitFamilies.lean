import Mo510489.BishopInput
import Mathlib.Order.Filter.Finite

/-!
# Assembling limits of local finite lists

Each level lists the cuts meeting a neighborhood after diagonal extraction.
There is no compatibility requirement on labels across different levels.
-/

namespace Mo510489

open Set Filter Metric
open scoped Topology NNReal
open OMA.S_mo_510489

private def fullCutImage (γ : Curve) : Set Plane := γ '' interval

private theorem isClosed_fullCutImage {γ : Curve} (hγ : ContinuousOn γ interval) :
    IsClosed (fullCutImage γ) :=
  (isCompact_Icc.image_of_continuousOn hγ).isClosed

private theorem mem_cutInterior_of_mem_fullCutImage {U : Set Plane} (hU : IsOpen U)
    {γ : Curve} (hγ : IsCrosscut U γ) {z : Plane} (hz : z ∈ U)
    (hfull : z ∈ fullCutImage γ) : z ∈ cutInterior γ := by
  obtain ⟨t, ht, rfl⟩ := hfull
  have hdisj := Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hU)
  have h0 : t ≠ 0 := by rintro rfl; exact hdisj hγ.2.2.1 hz
  have h1 : t ≠ 1 := by rintro rfl; exact hdisj hγ.2.2.2.1 hz
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩, rfl⟩

/-- A limit of points lying frequently on uniformly convergent compact arcs
belongs to the full image of the limiting arc. -/
private theorem mem_fullCutImage_of_uniform_limit {ι : Type*} {l : Filter ι}
    {F : ι → Curve} {γ : Curve} (hu : TendstoUniformlyOn F γ l interval)
    (hγ : ContinuousOn γ interval) {p : ι → Plane} {z : Plane}
    (hp : Tendsto p l (𝓝 z)) (hmem : ∃ᶠ n in l, p n ∈ fullCutImage (F n)) :
    z ∈ fullCutImage γ := by
  rw [← (isClosed_fullCutImage hγ).closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have he := Metric.tendstoUniformlyOn_iff.mp hu (ε / 2) (by positivity)
  have hn := Metric.tendsto_nhds.mp hp (ε / 2) (by positivity)
  obtain ⟨n, ⟨t, ht, hpt⟩, hclose, hnear⟩ := (hmem.and_eventually (he.and hn)).exists
  refine ⟨γ t, ⟨t, ht, rfl⟩, ?_⟩
  have h₁ := hclose t ht
  have h₂ := dist_triangle (γ t) (p n) z
  rw [hpt] at h₁
  rw [dist_comm z]
  linarith

/-- Precomposition by an index map tending to the original filter preserves
uniform convergence of the parametrized curves. -/
theorem cut_uniform_after_tendsto {ι ι' : Type*} {l : Filter ι} {l' : Filter ι'}
    {F : ι → Curve} {γ : Curve} (hu : TendstoUniformlyOn F γ l interval)
    {ns : ι' → ι} (hn : Tendsto ns l' l) : TendstoUniformlyOn (F ∘ ns) γ l' interval :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    hn.eventually (Metric.tendstoUniformlyOn_iff.mp hu ε hε)

/-- Repeated equality of approximating geometric images forces equality of
the limiting geometric images, even for unrelated parameterizations. -/
private theorem fullCutImage_eq_of_frequently_eq {F G : ℕ → Curve} {γ σ : Curve}
    (hF : TendstoUniformlyOn F γ atTop interval) (hG : TendstoUniformlyOn G σ atTop interval)
    (hγ : ContinuousOn γ interval) (hσ : ContinuousOn σ interval)
    (heq : ∃ᶠ n in atTop, fullCutImage (F n) = fullCutImage (G n)) :
    fullCutImage γ = fullCutImage σ := by
  apply subset_antisymm
  · rintro z ⟨t, ht, rfl⟩
    exact mem_fullCutImage_of_uniform_limit hG hσ (hF.tendsto_at ht)
      (heq.mono fun n hn => hn ▸ mem_image_of_mem (F n) ht)
  · rintro z ⟨t, ht, rfl⟩
    exact mem_fullCutImage_of_uniform_limit hF hγ (hG.tendsto_at ht)
      (heq.mono fun n hn => hn.symm ▸ mem_image_of_mem (G n) ht)

/-- This data records the output of diagonal extraction, on the common
subsequence. The lists only have to cover each compact level eventually. -/
structure ConvergentCutLists (U : Set Plane) (C : ℕ → Set Curve) where
  region : ℕ → Set Plane
  neighborhood : ∀ z ∈ U, ∃ j, region j ∈ 𝓝 z
  count : ℕ → ℕ
  approx : (j : ℕ) → Fin (count j) → ℕ → Curve
  limit : (j : ℕ) → Fin (count j) → Curve
  valid : ∀ j i, IsCrosscut U (limit j i)
  convergence : ∀ j i, TendstoUniformlyOn (approx j i) (limit j i) atTop interval
  members : ∀ j, ∀ᶠ n in atTop, ∀ i, approx j i n ∈ C n
  complete : ∀ j, ∀ᶠ n in atTop, cutsMeeting (region j) (C n) ⊆ range (fun i => approx j i n)

namespace ConvergentCutLists

variable {U : Set Plane} {C : ℕ → Set Curve}

private def limitAt (L : ConvergentCutLists U C) (k : Σ j, Fin (L.count j)) : Curve :=
  L.limit k.1 k.2

private def limitImages (L : ConvergentCutLists U C) : Set (Set Plane) :=
  range (fullCutImage ∘ L.limitAt)

private noncomputable def chosenCut (L : ConvergentCutLists U C) (S : L.limitImages) : Curve :=
  L.limitAt (Classical.choose S.property)

private theorem fullCutImage_chosenCut (L : ConvergentCutLists U C) (S : L.limitImages) :
    fullCutImage (L.chosenCut S) = S.val := Classical.choose_spec S.property

/-- Retain one parameterization for each full geometric image. -/
noncomputable def cutFamily (L : ConvergentCutLists U C) : Set Curve :=
  range L.chosenCut

private theorem cutFamily_valid (L : ConvergentCutLists U C) (γ : Curve)
    (hγ : γ ∈ L.cutFamily) : IsCrosscut U γ := by
  obtain ⟨S, rfl⟩ := hγ
  exact L.valid _ _

private theorem image_inj (L : ConvergentCutLists U C) :
    InjOn fullCutImage L.cutFamily := by
  rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ h
  rw [L.fullCutImage_chosenCut, L.fullCutImage_chosenCut] at h
  exact congrArg L.chosenCut (Subtype.ext h)

private theorem exists_representative (L : ConvergentCutLists U C) (j : ℕ) (i : Fin (L.count j)) :
    ∃ γ ∈ L.cutFamily, fullCutImage (L.limit j i) = fullCutImage γ := by
  let S : L.limitImages := ⟨fullCutImage (L.limit j i), ⟨⟨j, i⟩, rfl⟩⟩
  exact ⟨L.chosenCut S, mem_range_self S, (L.fullCutImage_chosenCut S).symm⟩

/-- L1. The limit of points of the approximating cuts in the open domain
belongs to one of the finite list limits at a level containing a neighborhood. -/
theorem noStrayCutLimits (L : ConvergentCutLists U C) (hU : IsOpen U) :
    NoStrayCutLimits U (cutUnion L.cutFamily) (fun n => cutUnion (C n)) := by
  intro ns hns points z hpoints hp hz
  obtain ⟨j, hj⟩ := L.neighborhood z hz
  have he : ∀ᶠ n in atTop, ∃ i : Fin (L.count j),
      points n ∈ fullCutImage (L.approx j i (ns n)) := by
    filter_upwards [hp.eventually hj, hns.tendsto_atTop.eventually (L.complete j)] with n hk hcomplete
    obtain ⟨γ, hγ⟩ := mem_iUnion.mp (hpoints n)
    obtain ⟨hc, hpγ⟩ := mem_iUnion.mp hγ
    obtain ⟨i, hi⟩ := hcomplete (show γ ∈ cutsMeeting (L.region j) (C (ns n)) from
      ⟨hc, points n, hk, hpγ⟩)
    change L.approx j i (ns n) = γ at hi
    refine ⟨i, ?_⟩
    rw [hi]
    obtain ⟨t, ht, hpt⟩ := hpγ
    exact ⟨t, mem_Icc_of_Ioo ht, hpt⟩
  obtain ⟨i, hi⟩ := frequently_exists.mp he.frequently
  have hfull := mem_fullCutImage_of_uniform_limit
    (cut_uniform_after_tendsto (L.convergence j i) hns.tendsto_atTop) (L.valid j i).1 hp hi
  obtain ⟨γ, hγ, himg⟩ := L.exists_representative j i
  exact mem_iUnion.mpr ⟨γ, mem_iUnion.mpr
    ⟨hγ, mem_cutInterior_of_mem_fullCutImage hU (L.cutFamily_valid γ hγ) hz (himg ▸ hfull)⟩⟩

/-- L2. Fix the same interior parameter in a representing convergent list. -/
theorem recover_cutPoints (L : ConvergentCutLists U C) :
    ∀ z ∈ cutUnion L.cutFamily, ∃ p : ℕ → Plane,
      (∀ᶠ n in atTop, p n ∈ cutUnion (C n)) ∧ Tendsto p atTop (𝓝 z) := by
  intro z hz
  obtain ⟨γ, hγ⟩ := mem_iUnion.mp hz
  obtain ⟨⟨S, rfl⟩, t, ht, rfl⟩ := mem_iUnion.mp hγ
  let k : Σ j, Fin (L.count j) := Classical.choose S.property
  exact ⟨fun n => L.approx k.1 k.2 n t, (L.members k.1).mono fun n hn =>
    mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hn k.2, mem_image_of_mem _ ht⟩⟩,
    (L.convergence k.1 k.2).tendsto_at (mem_Icc_of_Ioo ht)⟩

private theorem cutImage_in_finite_list (L : ConvergentCutLists U C) (j : ℕ)
    {γ : Curve} (hγ : γ ∈ L.cutFamily) {z : Plane} (hz : z ∈ cutInterior γ)
    (hjn : L.region j ∈ 𝓝 z) :
    fullCutImage γ ∈ range (fun i => fullCutImage (L.limit j i)) := by
  obtain ⟨S, rfl⟩ := hγ
  obtain ⟨t, ht, rfl⟩ := hz
  let k : Σ j, Fin (L.count j) := Classical.choose S.property
  have htend := (L.convergence k.1 k.2).tendsto_at (mem_Icc_of_Ioo ht)
  have he : ∀ᶠ n in atTop, ∃ i : Fin (L.count j), L.approx j i n = L.approx k.1 k.2 n := by
    filter_upwards [htend.eventually hjn, L.members k.1, L.complete j] with n hnear hmem hcomp
    exact hcomp (show L.approx k.1 k.2 n ∈ cutsMeeting (L.region j) (C n) from
      ⟨hmem k.2, L.approx k.1 k.2 n t, hnear, mem_image_of_mem _ ht⟩)
  obtain ⟨i, hi⟩ := frequently_exists.mp he.frequently
  exact ⟨i, fullCutImage_eq_of_frequently_eq (L.convergence j i) (L.convergence k.1 k.2)
    (L.valid j i).1 (L.valid k.1 k.2).1 (hi.mono (fun _ h => congrArg fullCutImage h))⟩

/-- A neighborhood meets only the images belonging to its finite level list. -/
theorem locallyFinite_cutFamily (L : ConvergentCutLists U C) :
    LocallyFinite (fun γ : L.cutFamily =>
      (Subtype.val : U → Plane) ⁻¹' cutInterior γ.val) := by
  intro z
  obtain ⟨j, hj⟩ := L.neighborhood z.val z.property
  let V := (Subtype.val : U → Plane) ⁻¹' interior (L.region j)
  refine ⟨V, continuous_subtype_val.continuousAt.preimage_mem_nhds
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hj)), ?_⟩
  let f (γ : L.cutFamily) := fullCutImage γ.val
  have hf : Function.Injective f := fun γ σ h =>
    Subtype.ext (L.image_inj γ.property σ.property h)
  have hfinite : (range (fun i : Fin (L.count j) => fullCutImage (L.limit j i))).Finite :=
    finite_range _
  apply (hfinite.preimage hf.injOn).subset
  rintro γ ⟨p, hpγ, hpV⟩
  exact L.cutImage_in_finite_list j γ.property hpγ (mem_interior_iff_mem_nhds.mp hpV)

/-- The separation constant passes to the limiting family. Smaller disks
give compact neighborhoods inside the exhaustion even when the given
open disks reach all the way to the boundary. -/
theorem cutFamily_separation (L : ConvergentCutLists U C) {P : ℕ → Set Plane}
    {b : ℝ} (hb : 0 < b) (hmono : Monotone P) (hcover : U ⊆ ⋃ n, P n)
    (hP : ∀ n, IsOpen (P n)) (hsep : ∀ n, CutSeparation (P n) (C n) b) :
    CutSeparation U L.cutFamily b := by
  rintro γ ⟨S, rfl⟩ σ ⟨T, rfl⟩ hne x ⟨s, hs, rfl⟩ y ⟨t, ht, rfl⟩ r hr hballx hbally
  let k : Σ j, Fin (L.count j) := Classical.choose S.property
  let m : Σ j, Fin (L.count j) := Classical.choose T.property
  have hnot : ∀ᶠ n in atTop, L.approx k.1 k.2 n ≠ L.approx m.1 m.2 n := by
    by_contra h
    have heq : ∃ᶠ n in atTop, L.approx k.1 k.2 n = L.approx m.1 m.2 n := by
      simpa only [Filter.Frequently, not_not] using h
    have himg := fullCutImage_eq_of_frequently_eq (L.convergence k.1 k.2)
      (L.convergence m.1 m.2) (L.valid k.1 k.2).1 (L.valid m.1 m.2).1
      (heq.mono fun _ e => congrArg fullCutImage e)
    exact hne (L.image_inj (mem_range_self S) (mem_range_self T) himg)
  have hl := (L.convergence k.1 k.2).tendsto_at (mem_Icc_of_Ioo hs)
  have hm := (L.convergence m.1 m.2).tendsto_at (mem_Icc_of_Ioo ht)
  by_contra! h
  let d := dist (L.chosenCut S s) (L.chosenCut T t)
  have hd : d < b * r := h
  let ρ := (d / b + r) / 2
  have hd' : d / b < r := (div_lt_iff₀ hb).mpr (by simpa [mul_comm] using hd)
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [div_nonneg (show 0 ≤ d from dist_nonneg) hb.le]
  have hρr : ρ < r := by dsimp [ρ]; linarith
  have hstay {u : ℕ → Plane} {z : Plane} (hu : Tendsto u atTop (𝓝 z))
      (hz : ball z r ⊆ U) : ∀ᶠ n in atTop, ball (u n) ρ ⊆ P n := by
    let R := (r + ρ) / 2
    have hR : R < r := by dsimp [R]; linarith
    have hδ : 0 < R - ρ := by dsimp [R]; linarith
    have hc : closedBall z R ⊆ U := fun w hw =>
      hz (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt hR))
    have hK := eventually_subset_of_exhaustion (isCompact_closedBall z R) hc hP hmono hcover
    filter_upwards [hK, Metric.tendsto_nhds.mp hu _ hδ] with n hPn hun
    intro w hw
    apply hPn
    rw [mem_closedBall]
    have hdist := dist_triangle w (u n) z
    have hw' := mem_ball.mp hw
    linarith
  have he : ∀ᶠ n in atTop, b * ρ ≤ dist (L.approx k.1 k.2 n s) (L.approx m.1 m.2 n t) := by
    filter_upwards [hnot, L.members k.1, L.members m.1, hstay hl hballx, hstay hm hbally]
      with n hne' hkl hml hnl hnm
    exact hsep n _ (hkl k.2) _ (hml m.2) hne' _ (mem_image_of_mem _ hs)
      _ (mem_image_of_mem _ ht) ρ hρ hnl hnm
  have hlim : b * ρ ≤ d := ge_of_tendsto (hl.dist hm) he
  have hρd : d / b < ρ := by dsimp [ρ]; linarith
  exact (not_lt_of_ge hlim) (by simpa [mul_comm] using (div_lt_iff₀ hb).mp hρd)

/-- Separation on interior disks makes the limiting cuts disjoint. -/
theorem cutFamily_disjoint (L : ConvergentCutLists U C) {P : ℕ → Set Plane}
    {b : ℝ} (hb : 0 < b) (hU : IsOpen U) (hP : ∀ n, IsOpen (P n))
    (hmono : Monotone P) (hcover : U ⊆ ⋃ n, P n) (hsep : ∀ n, CutSeparation (P n) (C n) b) :
    ∀ γ ∈ L.cutFamily, ∀ σ ∈ L.cutFamily, γ ≠ σ → Disjoint (cutInterior γ) (cutInterior σ) := by
  intro γ hγ σ hσ hne
  apply disjoint_left.mpr
  intro z hzγ hzσ
  obtain ⟨t, ht, rfl⟩ := hzγ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (γ t) ((L.cutFamily_valid γ hγ).2.2.2.2 ht)
  have h := L.cutFamily_separation hb hmono hcover hP hsep γ hγ σ hσ hne
    _ (mem_image_of_mem γ ht) _ hzσ r hr hball hball
  rw [dist_self] at h
  exact (mul_pos hb hr).not_ge h

/-- With the convergent lists supplied, the registered decomposition follows.
This uses L1, L2, and the normalized paths from the same cut families. -/
theorem decomposes (L : ConvergentCutLists U C) {P : ℕ → Set Plane}
    {b : ℝ} {A : ℝ≥0} (hb : 0 < b) (hA : 0 < A) (hU : IsOpen U)
    (hP : ∀ n, IsOpen (P n)) (hmono : Monotone P) (hcover : U ⊆ ⋃ n, P n)
    (hsub : ∀ n, P n ⊆ U) (hsep : ∀ n, CutSeparation (P n) (C n) b)
    (hpath : ∀ n x y, (∃ γ : Curve, IsPath (remainder (P n) (C n)) x y γ) →
      UniformPath (remainder (P n) (C n)) A x y) : Decomposes U (A : ℝ) :=
  decomposes_of_cut_exhaustion hA hU L.cutFamily_valid
    (L.cutFamily_disjoint hb hU hP hmono hcover hsep) L.locallyFinite_cutFamily
    hP hmono hcover hsub (L.noStrayCutLimits hU) L.recover_cutPoints hpath

end ConvergentCutLists

end Mo510489
