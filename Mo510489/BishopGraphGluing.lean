import Mo510489.BishopCrescentGraphs
import Mathlib.Analysis.Real.Cardinality

/-! # Assembling the Lipschitz estimates along a continuous lower graph -/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489 (interval)

private theorem nonincreasing_of_locally_strict_drop {g : ℝ → ℝ} {E : Set ℝ}
    (hc : E.Countable) (hg : ContinuousOn g interval)
    (hlocal : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ E →
      ∃ d > 0, ∀ s ∈ interval, s < t → t - s < d → g t < g s) :
    AntitoneOn g interval := by
  intro x hx y hy hxy
  by_contra! h
  have hlt : x < y := lt_of_le_of_ne hxy (fun he => h.ne (congrArg g he))
  have hsub : Icc x y ⊆ interval := Icc_subset_Icc hx.1 hy.2
  apply h.not_ge
  apply (Cardinal.Real.Ioo_countable_iff).mp
  apply (hc.image g).mono
  intro v hv
  obtain ⟨u,hu,hgu⟩ := intermediate_value_Icc hxy (hg.mono hsub)
    (show v ∈ Icc (g x) (g y) from ⟨hv.1.le,hv.2.le⟩)
  let U := Icc x y ∩ g ⁻¹' {v}
  have hU : IsCompact U := isCompact_Icc.of_isClosed_subset
    ((hg.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    inter_subset_left
  obtain ⟨t,ht,hmin⟩ := hU.exists_isLeast ⟨u,hu,hgu⟩
  have hxt : x < t := lt_of_le_of_ne ht.1.1 (fun he => hv.1.ne (he ▸ ht.2))
  have hty : t < y := lt_of_le_of_ne ht.1.2 (fun he => hv.2.ne' (he ▸ ht.2))
  refine ⟨t,?_,ht.2⟩
  by_contra htE
  obtain ⟨d,hd,H⟩ := hlocal t ⟨hx.1.trans_lt hxt,hty.trans_le hy.2⟩ htE
  let s := max x (t - d/2)
  have hxs : x ≤ s := le_max_left _ _
  have hst : s < t := max_lt hxt (by linarith)
  have hnear : t-s < d := by
    have hle : t-d/2 ≤ s := le_max_right _ _
    linarith
  have hsI := hsub ⟨hxs,hst.le.trans ht.1.2⟩
  have hgt : v < g s := (show g t = v from ht.2) ▸ H s hsI hst hnear
  obtain ⟨w,hw,hew⟩ := intermediate_value_Icc hxs
    (hg.mono (Icc_subset_Icc hx.1 hsI.2)) (show v ∈ Icc (g x) (g s) from ⟨hv.1.le,hgt.le⟩)
  exact (hw.2.trans_lt hst).not_ge (hmin (show w ∈ U from ⟨⟨hw.1,hw.2.trans (hst.le.trans ht.1.2)⟩,hew⟩))

private theorem upper_growth_of_backward_slope {K : ℝ≥0} {E : Set ℝ} (hE : E.Countable)
    {f : ℝ → ℝ} (hf : ContinuousOn f interval)
    (hh : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ E → ∃ d > 0,
      ∀ s ∈ interval, s < t → t-s < d → f t-f s ≤ (K:ℝ)*(t-s))
    {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval) (hxy : x ≤ y) :
    f y-f x ≤ (K:ℝ)*(y-x) := by
  by_contra! he
  have hdist : 0 < y-x := by
    apply sub_pos.mpr (lt_of_le_of_ne hxy _)
    rintro rfl
    simp at he
  have hratio := (lt_div_iff₀ hdist).mpr he
  obtain ⟨k,hK,hk⟩ := exists_between hratio
  let g := fun s : ℝ => f s-k*s
  have hg : ContinuousOn g interval := hf.sub ((continuous_const.mul continuous_id).continuousOn)
  have H := nonincreasing_of_locally_strict_drop (g := g) hE hg (by
    intro t ht hte
    obtain ⟨d,hd,H⟩ := hh t ht hte
    refine ⟨d,hd,?_⟩
    intro s hs hst hd'
    have hle := H s hs hst hd'
    have hmul := mul_lt_mul_of_pos_right hK (sub_pos.mpr hst)
    dsimp only [g]
    linarith)
  exact not_le_of_gt (by dsimp only [g]; linarith [(lt_div_iff₀ hdist).mp hk]) (H hx hy hxy)

/-- A continuous graph with a uniform backward slope bound off a countable
exceptional set is globally Lipschitz. The first point hitting an intermediate
level of a graph tilted by a steeper line would have to be exceptional. -/
theorem LipschitzOnWith_of_countable_exceptional_slopes {K : ℝ≥0} {f : ℝ → ℝ}
    {E : Set ℝ} (hE : E.Countable) (hf : ContinuousOn f interval)
    (hloc : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ E → ∃ d > 0,
      ∀ s ∈ interval, s < t → t-s < d → |f t-f s| ≤ (K:ℝ)*(t-s)) :
    LipschitzOnWith K f interval := by
  have habs {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval) (hxy : x ≤ y) :
      |f y-f x| ≤ (K:ℝ)*(y-x) := by
    apply abs_le.mpr
    refine ⟨?_,upper_growth_of_backward_slope (K := K) hE hf (fun t ht he => ?_) hx hy hxy⟩
    · have h := upper_growth_of_backward_slope (K := K) hE (f := -f) hf.neg (fun t ht he => by
        obtain ⟨d,hd,H⟩ := hloc t ht he
        refine ⟨d,hd,?_⟩
        intro s hs hst hd'
        exact (abs_le.mp (H s hs hst hd')).1 |> fun h => by
          change -f t - -f s ≤ _
          linarith) hx hy hxy
      change -f y - -f x ≤ _ at h
      linarith
    · obtain ⟨d,hd,H⟩ := hloc t ht he
      exact ⟨d,hd,fun s hs hst hd' => (abs_le.mp (H s hs hst hd')).2⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rcases le_total x y with h|h
  · rw [dist_comm (f x) (f y),dist_comm x y,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact habs hx hy h
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact habs hy hx h


/-- For a lower boundary graph, the local comparison curves can all support
the graph from above, as happens for the lower sides of disks inside the
piece. Centered upper support with uniform slope still gives both global
Lipschitz inequalities by reversing the interval for one of them. -/
theorem LipschitzOnWith_of_upper_support_graphs {K : ℝ≥0} {f : ℝ → ℝ} {E : Set ℝ}
    (hE : E.Countable) (hf : ContinuousOn f interval)
    (hsupport : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ E → ∃ d > 0, ∃ g : ℝ → ℝ, g t = f t ∧
      LipschitzOnWith K g (Icc (t-d) (t+d)) ∧
      ∀ s ∈ interval, |s-t| < d → f s ≤ g s) :
    LipschitzOnWith K f interval := by
  have hlocal (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hte : t ∉ E) :
      ∃ d > 0, ∀ s ∈ interval, |s-t| < d → f s-f t ≤ (K:ℝ)*|s-t| := by
    obtain ⟨d,hd,g,he,hg,hcmp⟩ := hsupport t ht hte
    refine ⟨d,hd,fun s hs hsd => ?_⟩
    have hnear : s ∈ Icc (t-d) (t+d) := by
      obtain ⟨hl,hr⟩ := abs_lt.mp hsd
      exact ⟨by linarith,by linarith⟩
    have hcenter : t ∈ Icc (t-d) (t+d) := ⟨by linarith,by linarith⟩
    have h := hg.dist_le_mul s hnear t hcenter
    rw [Real.dist_eq,Real.dist_eq,he] at h
    exact (sub_le_sub_right (hcmp s hs hsd) _).trans ((le_abs_self _).trans h)
  let R := fun t : ℝ => 1-t
  have hR : MapsTo R interval interval := fun t ht => ⟨sub_nonneg.mpr ht.2,by linarith [ht.1]⟩
  have hRo : MapsTo R (Ioo (0:ℝ) 1) (Ioo 0 1) := fun t ht =>
    ⟨sub_pos.mpr ht.2,by linarith [ht.1]⟩
  have hback : Function.Injective R := fun x y h => by dsimp only [R] at h; linarith
  have h₁ : ∀ x ∈ interval, ∀ y ∈ interval, x ≤ y → f x-f y ≤ (K:ℝ)*(y-x) := by
    intro x hx y hy hxy
    have h := upper_growth_of_backward_slope (K := K) hE (f := -f) hf.neg (by
      intro t ht hte
      obtain ⟨d,hd,H⟩ := hlocal t ht hte
      refine ⟨d,hd,fun s hs hst hn => ?_⟩
      have he : |s-t| = t-s := by rw [abs_of_nonpos (sub_nonpos.mpr hst.le)]; ring
      have hh := H s hs (he.symm ▸ hn)
      rw [he] at hh
      change -f t - -f s ≤ _
      linarith) hx hy hxy
    change -f y - -f x ≤ _ at h
    linarith
  have h₂ : ∀ x ∈ interval, ∀ y ∈ interval, x ≤ y → f y-f x ≤ (K:ℝ)*(y-x) := by
    intro x hx y hy hxy
    have hRh : ContinuousOn (fun t => -f (R t)) interval :=
      (hf.comp (continuous_const.sub continuous_id).continuousOn hR).neg
    have hRord : R y ≤ R x := by dsimp only [R]; linarith
    have h := upper_growth_of_backward_slope (K := K) (hE.preimage hback) hRh (by
      intro t ht hte
      obtain ⟨d,hd,H⟩ := hlocal (R t) (hRo ht) hte
      refine ⟨d,hd,fun s hs hst hn => ?_⟩
      have he : |R s-R t| = t-s := by
        rw [show R s-R t = t-s by dsimp only [R]; ring,abs_of_pos (sub_pos.mpr hst)]
      have hh := H (R s) (hR hs) (he.symm ▸ hn)
      rw [he] at hh
      linarith) (hR hy) (hR hx) hRord
    have hRR (t : ℝ) : R (R t) = t := by dsimp only [R]; ring
    change -f (R (R x)) - -f (R (R y)) ≤ (K:ℝ)*(R x-R y) at h
    rw [hRR,hRR,show R x-R y = y-x by dsimp only [R]; ring] at h
    linarith
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rcases le_total x y with h|h
  · rw [dist_comm (f x) (f y),dist_comm x y,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_le.mpr ⟨by linarith [h₁ x hx y hy h],h₂ x hx y hy h⟩
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_le.mpr ⟨by linarith [h₁ y hy x hx h],h₂ y hy x hx h⟩

end Mo510489
