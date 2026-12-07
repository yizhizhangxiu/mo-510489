import Mo510489.BishopInput
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Uniform paths in model domains

A chord in the unit disk can approach its boundary at both ends.
Shrinking each point of the chord radially at a rate proportional to its
parameter distance from the nearer endpoint gives a uniform path.
-/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489

/-- A radially contracted chord supplies a uniform path with constant two
for all endpoints of the open unit disk. -/
theorem uniformPath_unitDisk {x y : Plane} (hx : x ∈ ball (0 : Plane) 1)
    (hy : y ∈ ball (0 : Plane) 1) : UniformPath (ball 0 1) 2 x y := by
  let d := dist x y
  let m (t : ℝ) := min t (1 - t)
  let k (t : ℝ) := 1 - (d / 2) * m t
  let p : ℝ → Plane := AffineMap.lineMap x y
  let γ : Curve := fun t => k t • p t
  have hd : 0 ≤ d := dist_nonneg
  have hd₂ : d ≤ 2 := by
    have := dist_triangle x 0 y
    rw [dist_zero_right, dist_zero_left] at this
    dsimp [d]
    linarith [mem_ball_zero_iff.mp hx, mem_ball_zero_iff.mp hy]
  have hp (t : ℝ) (ht : t ∈ interval) : ‖p t‖ < 1 :=
    mem_ball_zero_iff.mp ((convex_ball (0 : Plane) 1).mapsTo_lineMap hx hy ht)
  have hk (t : ℝ) (ht : t ∈ interval) : 0 ≤ k t ∧ k t ≤ 1 := by
    have hm₀ : 0 ≤ m t := le_min ht.1 (sub_nonneg.mpr ht.2)
    have hm₁ : m t ≤ 1 := (min_le_left _ _).trans ht.2
    have := mul_le_mul_of_nonneg_left hm₁ (show 0 ≤ d / 2 by positivity)
    dsimp [k]
    constructor <;> nlinarith [mul_nonneg hd hm₀]
  have hmn : LipschitzWith 1 m := by
    have hrev : LipschitzWith 1 (fun t : ℝ => 1 - t) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
        show (1 - s) - (1 - t) = -(s - t) by ring, abs_neg]
    simpa [m, Function.id_def] using LipschitzWith.id.min hrev
  have hkdist (s t : ℝ) : |k s - k t| ≤ d / 2 * dist s t := by
    have h := hmn.dist_le_mul s t
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
    rw [show k s - k t = -(d / 2) * (m s - m t) by dsimp [k]; ring, abs_mul,
      abs_neg, abs_of_nonneg (show 0 ≤ d / 2 by positivity)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hlip : LipschitzOnWith (2 * ⟨dist x y, dist_nonneg⟩) γ interval := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have h₁ := dist_smul_le (k s) (p s) (p t)
    rw [Real.norm_eq_abs, abs_of_nonneg (hk _ hs).1] at h₁
    have h₂ : dist (k s • p t) (k t • p t) ≤ d / 2 * dist s t := calc
      _ = |k s - k t| * ‖p t‖ := by rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ |k s - k t| := mul_le_of_le_one_right (abs_nonneg _) (hp _ ht).le
      _ ≤ _ := hkdist s t
    have h₃ := mul_le_of_le_one_left (dist_nonneg (x := p s) (y := p t)) (hk _ hs).2
    have hchord : dist (p s) (p t) = dist s t * d := dist_lineMap_lineMap _ _ _ _
    change dist (k s • p s) (k t • p t) ≤ 2 * d * dist s t
    nlinarith [dist_triangle (k s • p s) (k s • p t) (k t • p t),
      mul_nonneg hd (dist_nonneg (x := s) (y := t))]
  have hγnorm (t : ℝ) (ht : t ∈ interval) : ‖γ t‖ = k t * ‖p t‖ := by
    change ‖k t • p t‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk _ ht).1]
  refine ⟨γ, ⟨hlip.continuousOn, ?_, ?_, ?_⟩, hlip, ?_⟩
  · intro t ht
    apply mem_ball_zero_iff.mpr
    rw [hγnorm t ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hk _ ht).2).trans_lt (hp _ ht)
  · simp [γ, k, m, p]
  · simp [γ, k, m, p]
  · intro t ht z hz
    have ht' : t ∈ interval := ⟨ht.1.le, ht.2.le⟩
    have hγ : ‖γ t‖ ≤ k t := by
      rw [hγnorm _ ht']
      exact mul_le_of_le_one_right (hk t ht').1 (hp _ ht').le
    have hz' : 1 ≤ ‖z‖ := le_of_not_gt (fun h => hz (mem_ball_zero_iff.mpr h))
    have htri := dist_triangle z (γ t) 0
    rw [dist_zero_right, dist_zero_right, dist_comm z] at htri
    change d / 2 * m t ≤ _
    dsimp only [k] at hγ
    linarith

/-- An ambient bi-Lipschitz change of coordinates preserves uniform paths.
The multiplier is the product of the forward and inverse Lipschitz bounds,
so changes of scale alone have no effect on the resulting constant. -/
theorem uniformPath_image_bilipschitz (e : Plane ≃ₜ Plane) {G : Set Plane}
    {A L K : ℝ≥0} (hA : 0 < A) (hL : 0 < L) (hK : 0 < K)
    (he : LipschitzWith L e) (hi : LipschitzWith K e.symm)
    {x y : Plane} (hp : UniformPath G A x y) :
    UniformPath (e '' G) (A * L * K) (e x) (e y) := by
  obtain ⟨γ, hγ, hlip, hclear⟩ := hp
  have hi' (u v : Plane) : dist u v ≤ (K : ℝ) * dist (e u) (e v) := by
    simpa only [e.symm_apply_apply] using hi.dist_le_mul (e u) (e v)
  refine ⟨fun t => e (γ t), ⟨e.continuous.comp_continuousOn hγ.1, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun t ht => mem_image_of_mem e (hγ.2.1 ht)
  · exact congrArg e hγ.2.2.1
  · exact congrArg e hγ.2.2.2
  · apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have h₁ := he.dist_le_mul (γ s) (γ t)
    have h₂ := hlip.dist_le_mul s hs t ht
    change dist (γ s) (γ t) ≤ (A : ℝ) * dist x y * dist s t at h₂
    change dist (e (γ s)) (e (γ t)) ≤ (A : ℝ) * L * K * dist (e x) (e y) * dist s t
    calc
      _ ≤ (L : ℝ) * ((A : ℝ) * dist x y * dist s t) := h₁.trans
        (mul_le_mul_of_nonneg_left h₂ L.coe_nonneg)
      _ ≤ (L : ℝ) * ((A : ℝ) * ((K : ℝ) * dist (e x) (e y)) * dist s t) := by
        gcongr
        exact hi' x y
      _ = _ := by ring
  · intro t ht z hz
    have hz' : e.symm z ∉ G := fun h => hz ⟨_, h, e.apply_symm_apply _⟩
    have ht₀ : 0 ≤ min t (1 - t) := le_min ht.1.le (sub_nonneg.mpr ht.2.le)
    have ha : 0 < (A : ℝ) := by exact_mod_cast hA
    have hl : 0 < (L : ℝ) := by exact_mod_cast hL
    have hk : 0 < (K : ℝ) := by exact_mod_cast hK
    have hbound := (hclear t ht (e.symm z) hz').trans
      (show dist (γ t) (e.symm z) ≤ (K : ℝ) * dist (e (γ t)) z by
        simpa only [e.apply_symm_apply] using hi' (γ t) (e.symm z))
    rw [div_mul_eq_mul_div] at hbound
    have hmul := (div_le_iff₀ ha).mp hbound
    change dist (e x) (e y) / ((A : ℝ) * L * K) * min t (1 - t) ≤ _
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (mul_pos ha hl) hk)]
    calc
      _ ≤ ((L : ℝ) * dist x y) * min t (1 - t) :=
        mul_le_mul_of_nonneg_right (he.dist_le_mul x y) ht₀
      _ = (L : ℝ) * (dist x y * min t (1 - t)) := by ring
      _ ≤ (L : ℝ) * ((K : ℝ) * dist (e (γ t)) z * A) :=
        mul_le_mul_of_nonneg_left hmul hl.le
      _ = _ := by ring

/-- In every ambient bi-Lipschitz image of the disk, all pairs of points
have uniform paths with the same quantitative bound. -/
theorem uniformPath_bilipschitz_disk (e : Plane ≃ₜ Plane) {L K : ℝ≥0}
    (hL : 0 < L) (hK : 0 < K) (he : LipschitzWith L e) (hi : LipschitzWith K e.symm)
    {x y : Plane} (hx : x ∈ e '' ball (0 : Plane) 1) (hy : y ∈ e '' ball (0 : Plane) 1) :
    UniformPath (e '' ball 0 1) (2 * L * K) x y := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  exact uniformPath_image_bilipschitz e (by norm_num) hL hK he hi (uniformPath_unitDisk hx hy)

end Mo510489