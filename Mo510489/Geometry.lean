import OMAStatements.S_mo_510489Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic

/-!
# Crosscut geometry and transfer

These lemmas use the registered definitions. The final transfer lemma isolates
the geometric inputs needed for the reduction to domains with no half-plane.
-/

open Set
open scoped BigOperators NNReal

namespace Mo510489

open OMA.S_mo_510489

private theorem sum_partition_sub (n : ℕ) (t : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (t i.succ - t i.castSucc)) = t (Fin.last n) - t 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have ht := ih (fun i => t i.succ)
    simp only [Fin.succ_last] at ht
    simp only [Fin.castSucc_zero, Fin.castSucc_succ]
    rw [ht]
    ring

/-- The registered polygonal-partition length bound follows from an interval Lipschitz bound. -/
theorem length_le_of_lipschitz {γ : Curve} {K : ℝ≥0}
    (h : LipschitzOnWith K γ interval) : LengthLE γ K := by
  intro n t hmono ht0 ht1
  have hmem (i : Fin (n + 1)) : t i ∈ interval := by
    exact ⟨ht0 ▸ hmono.monotone (Fin.zero_le i),
      ht1 ▸ hmono.monotone (Fin.le_last i)⟩
  calc
    (∑ i : Fin n, dist (γ (t i.castSucc)) (γ (t i.succ))) ≤
        ∑ i : Fin n, (K : ℝ) * (t i.succ - t i.castSucc) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := hmono (Fin.castSucc_lt_succ (i := i))
      simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hi.le), neg_sub] using
        h.dist_le_mul _ (hmem i.castSucc) _ (hmem i.succ)
    _ = K := by rw [← Finset.mul_sum, sum_partition_sub, ht0, ht1]; ring

/-- Lipschitz maps multiply the registered upper length bound. -/
theorem length_le_comp {f : Plane → Plane} {K : ℝ≥0} (hf : LipschitzWith K f)
    {γ : Curve} {b : ℝ} (hγ : LengthLE γ b) :
    LengthLE (f ∘ γ) ((K : ℝ) * b) := by
  intro n t hmono ht0 ht1
  calc
    (∑ i : Fin n, dist ((f ∘ γ) (t i.castSucc)) ((f ∘ γ) (t i.succ))) ≤
        ∑ i : Fin n, (K : ℝ) * dist (γ (t i.castSucc)) (γ (t i.succ)) :=
      Finset.sum_le_sum fun i _ => hf.dist_le_mul _ _
    _ ≤ (K : ℝ) * b := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hγ n t hmono ht0 ht1) K.2

theorem isPath_map {f : Plane → Plane} (hf : Continuous f)
    {U : Set Plane} {x y : Plane} {γ : Curve} (h : IsPath U x y γ) :
    IsPath (f '' U) (f x) (f y) (f ∘ γ) :=
  ⟨hf.comp_continuousOn h.1, fun _ ht => ⟨γ _, h.2.1 ht, rfl⟩,
    congrArg f h.2.2.1, congrArg f h.2.2.2⟩

theorem crosscut_map (e : Plane ≃ₜ Plane)
    {U : Set Plane} {γ : Curve} (h : IsCrosscut U γ) :
    IsCrosscut (e '' U) (e ∘ γ) := by
  refine ⟨e.continuous.comp_continuousOn h.1, ?_, ?_, ?_, ?_⟩
  · exact fun _ hx _ hy eq => h.2.1 hx hy (e.injective eq)
  · rw [← e.image_frontier]
    exact ⟨γ 0, h.2.2.1, rfl⟩
  · rw [← e.image_frontier]
    exact ⟨γ 1, h.2.2.2.1, rfl⟩
  · exact fun _ ht => ⟨γ _, h.2.2.2.2 ht, rfl⟩

/-- Homeomorphisms preserve the based-loop definition used by this problem. -/
theorem simplyConnected_image (e : Plane ≃ₜ Plane) {U : Set Plane}
    (hU : IsSimplyConnected U) : IsSimplyConnected (e '' U) := by
  refine ⟨hU.1.image e, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨γ, hγ⟩ := hU.2.1 x hx y hy
    exact ⟨e ∘ γ, isPath_map e.continuous hγ⟩
  · rintro _ ⟨x, hx, rfl⟩ γ hγ
    have hback : IsPath U x x (e.symm ∘ γ) := by
      simpa [Set.image_image, Function.comp_def] using isPath_map e.symm.continuous hγ
    obtain ⟨H, hH, hHU, hh, hv⟩ := hU.2.2 x hx (e.symm ∘ γ) hback
    refine ⟨e ∘ H, e.continuous.comp_continuousOn hH,
      fun _ ht => ⟨H _, hHU ht, rfl⟩, ?_, ?_⟩
    · intro s hs
      obtain ⟨h0, h1⟩ := hh s hs
      exact ⟨by simp [h0], congrArg e h1⟩
    · intro t ht
      obtain ⟨h0, h1⟩ := hv t ht
      exact ⟨congrArg e h0, congrArg e h1⟩

/-- A common Lipschitz constant for a homeomorphism and its inverse squares
the quasiconvexity constant when the paths are transported. -/
theorem componentsQuasiconvex_image (e : Plane ≃ₜ Plane) {K : ℝ≥0}
    (hK : 0 < K) (he : LipschitzWith K e) (hi : LipschitzWith K e.symm)
    {U : Set Plane} {C : ℝ} (hC : 0 ≤ C) (hU : ComponentsQuasiconvex U C) :
    ComponentsQuasiconvex (e '' U) ((K : ℝ) ^ 2 * C) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨γ, hγ⟩ ε hε
  have hKreal : 0 < (K : ℝ) := by exact_mod_cast hK
  have hback : ∃ δ : Curve, IsPath U x y δ :=
    ⟨e.symm ∘ γ, by
      simpa [Set.image_image, Function.comp_def] using isPath_map e.symm.continuous hγ⟩
  obtain ⟨δ, hδ, hlen⟩ := hU x hx y hy hback (ε / K) (div_pos hε hKreal)
  refine ⟨e ∘ δ, isPath_map e.continuous hδ, ?_⟩
  have hb := length_le_comp he hlen
  have hdist := mul_le_mul_of_nonneg_left (hi.dist_le_mul (e x) (e y)) (mul_nonneg K.2 hC)
  simp only [e.symm_apply_apply] at hdist
  have hcancel : (K : ℝ) * (ε / K) = ε := by field_simp
  intro n t hmono ht0 ht1
  refine (hb n t hmono ht0 ht1).trans ?_
  rw [mul_add, hcancel]
  calc
    (K : ℝ) * (C * dist x y) + ε ≤ (K : ℝ) * C * ((K : ℝ) * dist (e x) (e y)) + ε := by
      rw [← mul_assoc]
      exact add_le_add_left hdist ε
    _ = _ := by ring

/-- The remainder of an image decomposition is the image of the original remainder. -/
theorem remainder_image (e : Plane ≃ₜ Plane) (U : Set Plane) (cuts : Set Curve) :
    remainder (e '' U) ((fun γ : Curve => e ∘ γ) '' cuts) = e '' remainder U cuts := by
  have hUnion :
      (⋃ δ ∈ (fun γ : Curve => e ∘ γ) '' cuts, δ '' Ioo (0 : ℝ) 1) =
        e '' (⋃ γ ∈ cuts, γ '' Ioo (0 : ℝ) 1) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · rintro ⟨δ, ⟨γ, hγ, rfl⟩, t, ht, rfl⟩
      exact ⟨γ t, ⟨γ, hγ, t, ht, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨γ, hγ, t, ht, rfl⟩, rfl⟩
      exact ⟨e ∘ γ, ⟨γ, hγ, rfl⟩, t, ht, rfl⟩
  unfold remainder
  rw [hUnion, Set.image_sdiff e.injective]

/-- A decomposition of one domain with a specified quasiconvexity constant. -/
def Decomposes (U : Set Plane) (C : ℝ) : Prop :=
  ∃ cuts : Set Curve,
    cuts.Countable ∧ (∀ γ ∈ cuts, IsCrosscut U γ) ∧
    (∀ γ ∈ cuts, ∀ δ ∈ cuts, γ ≠ δ → Disjoint (γ '' Ioo 0 1) (δ '' Ioo 0 1)) ∧
    IsOpen (remainder U cuts) ∧ ComponentsQuasiconvex (remainder U cuts) C

theorem decomposes_image (e : Plane ≃ₜ Plane) {K : ℝ≥0}
    (hK : 0 < K) (he : LipschitzWith K e) (hi : LipschitzWith K e.symm)
    {U : Set Plane} {C : ℝ} (hC : 0 ≤ C) (hU : Decomposes U C) :
    Decomposes (e '' U) ((K : ℝ) ^ 2 * C) := by
  obtain ⟨cuts, hcount, hcut, hdisj, hopen, hquasi⟩ := hU
  refine ⟨(fun γ : Curve => e ∘ γ) '' cuts, hcount.image _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact crosscut_map e (hcut γ hγ)
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨δ, hδ, rfl⟩ hne
    have hγδ : γ ≠ δ := fun h => hne (congrArg (fun g : Curve => e ∘ g) h)
    simpa only [Set.image_comp] using disjoint_image_of_injective e.injective (hdisj γ hγ δ hδ hγδ)
  · rw [remainder_image]
    exact e.isOpenMap _ hopen
  · rw [remainder_image]
    exact componentsQuasiconvex_image e hK he hi hC hquasi

/-- Convex open domains need no cuts. -/
theorem decomposes_convex {U : Set Plane} (ho : IsOpen U) (hc : Convex ℝ U) :
    Decomposes U 1 := by
  refine ⟨∅, countable_empty, by simp, by simp, ?_, ?_⟩
  · simpa [remainder] using ho
  · have hr : remainder U ∅ = U := by simp [remainder]
    rw [hr]
    intro x hx y hy _ ε hε
    let γ : Curve := fun t => x + t • (y - x)
    refine ⟨γ, ⟨(continuous_const.add (continuous_id.smul continuous_const)).continuousOn,
      ?_, by simp [γ], by simp [γ]⟩, ?_⟩
    · intro t ht
      have h := hc hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
      convert h using 1
      dsimp [γ]
      module
    · let K : ℝ≥0 := ⟨dist x y, dist_nonneg⟩
      have hγ : LipschitzOnWith K γ interval := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro s _ t _
        have h : γ s - γ t = (s - t) • (y - x) := by
          dsimp [γ]
          module
        rw [dist_eq_norm, h, norm_smul, ← dist_eq_norm y x, dist_comm y x, Real.dist_eq]
        change |s - t| * dist x y ≤ dist x y * |s - t|
        exact le_of_eq (mul_comm _ _)
      have hb := length_le_of_lipschitz hγ
      intro n t ht h0 h1
      exact (hb n t ht h0 h1).trans (by change dist x y ≤ 1 * dist x y + ε; linarith)

/-- The exact registered goal follows from the bounded-geometry result and a
bi-Lipschitz normalization into its domain of applicability. -/
theorem crosscutDecomposition_of_normalization
    (Good : Set Plane → Prop) (A : ℝ) (hA : 1 ≤ A)
    (restricted : ∀ V : Set Plane, IsOpen V → IsSimplyConnected V → Good V → Decomposes V A)
    (normalize : ∀ U : Set Plane, IsOpen U → IsSimplyConnected U →
      U ≠ univ → ∃ e : Plane ≃ₜ Plane,
        LipschitzWith 2 e ∧ LipschitzWith 2 e.symm ∧ Good (e '' U)) :
    CrosscutDecomposition := by
  refine ⟨4 * A, by linarith, ?_⟩
  intro U ho hs
  change Decomposes U (4 * A)
  by_cases hU : U = univ
  · subst U
    obtain ⟨cuts, hcount, hcut, hdisj, hopen, hq⟩ := decomposes_convex isOpen_univ convex_univ
    refine ⟨cuts, hcount, hcut, hdisj, hopen, ?_⟩
    intro x hx y hy hpath ε hε
    obtain ⟨γ, hγ, hl⟩ := hq x hx y hy hpath ε hε
    refine ⟨γ, hγ, ?_⟩
    intro n t ht h0 h1
    have hc : (1 : ℝ) ≤ 4 * A := by linarith
    exact (hl n t ht h0 h1).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hc dist_nonneg) ε)
  · obtain ⟨e, he, hi, hg⟩ := normalize U ho hs hU
    have h := restricted (e '' U) (e.isOpenMap _ ho) (simplyConnected_image e hs) hg
    have result := decomposes_image e.symm (K := 2) (by norm_num) hi
      (by simpa using he) (by linarith : 0 ≤ A) h
    simpa [Set.image_image, Function.comp_def, show (2 : ℝ) ^ 2 = 4 by norm_num] using result

end Mo510489
