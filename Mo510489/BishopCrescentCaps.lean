import Mo510489.BishopCrescentGraphs

/-!
# The gap between two fixed circular caps

The upper arcs of circles through (0,0) and (1,0), with centers
(1/2,-c), have heights bounded below and above on the scale of the
distance to the nearer vertex. Two distinct fixed caps supply the lower
width bound used for normalized graph pieces.
-/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489

noncomputable def circularCapHeight (c s : ℝ) : ℝ :=
  Real.sqrt (c ^ 2 + s * (1 - s)) - c

/-- The graph of the cap lies on the circle with the two stated endpoints. -/
theorem circularCapHeight_circle {s : ℝ} (hs : s ∈ interval) (c : ℝ) :
    (s - 1 / 2) ^ 2 + (circularCapHeight c s + c) ^ 2 = c ^ 2 + 1 / 4 := by
  have hu : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  rw [circularCapHeight, sub_add_cancel, Real.sq_sqrt (by positivity)]
  ring

/-- A lower bound for the gap of two circular arcs sharing both endpoints.
It has linear decay at each vertex. -/
theorem circularCapHeight_sub_lower {a b s : ℝ} (ha : 0 < a) (hab : a < b)
    (hs : s ∈ interval) :
    (b - a) / (2 * (2 * b + 1) ^ 2) * tentWidth s ≤
      circularCapHeight a s - circularCapHeight b s := by
  let u := s * (1 - s)
  have hu : 0 ≤ u := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have hu' : u ≤ 1 / 4 := by dsimp [u]; nlinarith [sq_nonneg (s - 1 / 2)]
  have ht : 0 ≤ tentWidth s := le_min hs.1 (sub_nonneg.mpr hs.2)
  have hUt : tentWidth s ≤ 2 * u := by
    dsimp [tentWidth,u]
    by_cases h : s ≤ 1 - s
    · rw [min_eq_left h]
      nlinarith [mul_nonneg hs.1 (show 0 ≤ 1 - 2*s by linarith)]
    · rw [min_eq_right (le_of_lt (not_le.mp h))]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ 2*s - 1 by linarith)]
  let D (c : ℝ) := Real.sqrt (c ^ 2 + u) + c
  have hDa : 0 < D a := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) ha
  have hDb : 0 < D b := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (ha.trans hab)
  have hid (c : ℝ) (hd : 0 < D c) : circularCapHeight c s = u / D c := by
    apply (eq_div_iff hd.ne').mpr
    dsimp [circularCapHeight,D]
    nlinarith [Real.sq_sqrt (show 0 ≤ c^2 + u by positivity)]
  have hsum : D a + (b-a) ≤ D b := by
    have hle := Real.sqrt_le_sqrt (show a ^ 2 + u ≤ b ^ 2 + u by nlinarith)
    dsimp [D]
    linarith
  have hBound (c : ℝ) (hc : 0 ≤ c) (hcb : c ≤ b) : D c ≤ 2*b+1 := by
    have hr : Real.sqrt (c ^ 2 + u) ≤ c + 1 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ c^2+u by positivity), Real.sqrt_nonneg (c^2+u)]
    dsimp [D]
    linarith
  have hp : D a * D b ≤ (2*b+1)^2 := by
    rw [pow_two]
    exact mul_le_mul (hBound a ha.le hab.le) (hBound b (ha.trans hab).le le_rfl) hDb.le (by linarith)
  have he : 0 < 2 * (2*b+1)^2 := by positivity [ha.trans hab]
  rw [hid a hDa, hid b hDb, show u / D a - u / D b = u * (D b - D a) / (D a * D b) by
    field_simp]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ he (mul_pos hDa hDb)]
  calc
    _ ≤ ((b - a) * (2*u)) * (2*b + 1)^2 := by
      gcongr
    _ ≤ (u * (D b - D a)) * (2*(2*b+1)^2) := by
      have h := mul_le_mul_of_nonneg_left (show b-a ≤ D b - D a by linarith) hu
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (2*b+1))]

/-- Endpoint vanishing and a Lipschitz width give the matching upper bound
without any information about derivatives at either tip. -/
theorem width_le_tentWidth {w : ℝ → ℝ} {W : ℝ≥0} (hw : LipschitzOnWith W w interval)
    (h₀ : w 0 = 0) (h₁ : w 1 = 0) {s : ℝ} (hs : s ∈ interval) :
    w s ≤ (W:ℝ) * tentWidth s := by
  have H₀ := hw.dist_le_mul s hs 0 (show (0:ℝ) ∈ interval from ⟨le_rfl,zero_le_one⟩)
  have H₁ := hw.dist_le_mul s hs 1 (show (1:ℝ) ∈ interval from ⟨zero_le_one,le_rfl⟩)
  rw [h₀, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at H₀
  rw [h₁, Real.dist_eq, sub_zero, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)] at H₁
  dsimp [tentWidth]
  by_cases h : s ≤ 1 - s
  · rw [min_eq_left h]
    exact (le_abs_self _).trans H₀
  · rw [min_eq_right (le_of_lt (not_le.mp h))]
    exact (le_abs_self _).trans H₁

/-- Uniform paths for all normalized graph domains squeezed apart by the
same circular lens. Only the slopes and the fixed pair of cap centers enter
the common constant, not the shape of the lower boundary. -/
theorem uniformPath_constant_of_circular_cap_gap {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (F W : ℝ≥0) : ∃ A : ℝ≥0, 1 ≤ A ∧ ∀ f w : ℝ → ℝ,
      LipschitzOnWith F f interval → LipschitzOnWith W w interval →
      w 0 = 0 → w 1 = 0 →
      (∀ s ∈ interval, circularCapHeight a s - circularCapHeight b s ≤ w s) →
      ∀ x ∈ graphBand (Ioo 0 1) f w, ∀ y ∈ graphBand (Ioo 0 1) f w,
        UniformPath (graphBand (Ioo 0 1) f w) A x y := by
  have hq : 0 < (b-a) / (2 * (2*b+1)^2) := by positivity [sub_pos.mpr hab, ha.trans hab]
  let q : ℝ≥0 := ⟨_,hq.le⟩
  have hq' : 0 < q := by exact_mod_cast hq
  refine ⟨16 * (1 + F + W + 2 * W) * (2 + (1 + F + W) / q), ?_, ?_⟩
  · have h₁ : (1:ℝ≥0) ≤ 1 + F + W + 2 * W := by linarith [(show (0:ℝ≥0) ≤ F from bot_le), (show (0:ℝ≥0) ≤ W from bot_le)]
    have h₂ : (1:ℝ≥0) ≤ 2 + (1 + F + W) / q := by linarith [(show (0:ℝ≥0) ≤ (1 + F + W) / q from bot_le)]
    calc
      1 = 1 * 1 * (1:ℝ≥0) := by ring
      _ ≤ _ := by
        gcongr
        norm_num
  · intro f w hf hw h₀ h₁ hgap x hx y hy
    apply uniformPath_graphCrescent hf hw hq' _ hx hy
    intro s hs
    exact ⟨(circularCapHeight_sub_lower ha hab hs).trans (hgap s hs),
      width_le_tentWidth hw h₀ h₁ hs⟩

/-- Formulation directly in terms of the two boundary graphs. Common tips
and containment of the fixed lens give all width hypotheses. -/
theorem uniformPath_constant_of_graphs_and_lens {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (F H : ℝ≥0) : ∃ A : ℝ≥0, 1 ≤ A ∧ ∀ f h : ℝ → ℝ,
      LipschitzOnWith F f interval → LipschitzOnWith H h interval →
      h 0 = f 0 → h 1 = f 1 →
      (∀ s ∈ interval, circularCapHeight a s - circularCapHeight b s ≤ h s - f s) →
      ∀ x ∈ graphBand (Ioo 0 1) f (h-f), ∀ y ∈ graphBand (Ioo 0 1) f (h-f),
        UniformPath (graphBand (Ioo 0 1) f (h-f)) A x y := by
  obtain ⟨A,hA,hpath⟩ := uniformPath_constant_of_circular_cap_gap ha hab F (H + F)
  refine ⟨A,hA,?_⟩
  intro f h hf hh h₀ h₁ hgap
  apply hpath f (h-f) hf _ (by simp [h₀]) (by simp [h₁]) hgap
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have hf' := hf.dist_le_mul s hs t ht
  have hh' := hh.dist_le_mul s hs t ht
  simp only [Real.dist_eq] at hf' hh' ⊢
  change |(h s - f s) - (h t - f t)| ≤ _
  rw [show (h s - f s) - (h t - f t) = (h s - h t) - (f s - f t) by ring, NNReal.coe_add, add_mul]
  exact (abs_sub ..).trans (add_le_add hh' hf')

/-- The circle equation bounds the slope of the upper cap, including its
endpoints. -/
theorem circularCapHeight_lipschitz {c : ℝ} (hc : 0 < c) :
    LipschitzOnWith ⟨(2*c)⁻¹, by positivity⟩ (circularCapHeight c) interval := by
  let r (s : ℝ) := Real.sqrt (c^2 + s * (1-s))
  have hsq (s : ℝ) (hs : s ∈ interval) : (r s)^2 = c^2 + s * (1-s) :=
    Real.sq_sqrt (add_nonneg (sq_nonneg c) (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)))
  have hr (s : ℝ) (hs : s ∈ interval) : c ≤ r s := by
    have hn : 0 ≤ r s := Real.sqrt_nonneg _
    nlinarith [hsq s hs, mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have h₁ : |1 - s - t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2,ht.2],by linarith [hs.1,ht.1]⟩
  have h₂ : (r s - r t) * (r s + r t) = (s - t) * (1-s-t) := by
    nlinarith [hsq s hs, hsq t ht]
  have h₃ := congrArg abs h₂
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ r s + r t by linarith [hr s hs, hr t ht])] at h₃
  change |(r s - c) - (r t - c)| ≤ (2*c)⁻¹ * |s - t|
  rw [show (r s - c) - (r t - c) = r s - r t by ring, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  calc
    _ ≤ |r s - r t| * (r s + r t) :=
      mul_le_mul_of_nonneg_left (by linarith [hr s hs, hr t ht]) (abs_nonneg _)
    _ = _ := h₃
    _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) h₁

/-- A normalized Bishop-type model with circular top and Lipschitz bottom
under a second fixed circular cap has a uniform path constant depending only
on the two cap centers and the slope bound of the bottom. -/
theorem uniformPath_constant_of_circular_top {a b : ℝ} (ha : 0 < a) (hab : a < b) (F : ℝ≥0) :
    ∃ A : ℝ≥0, 1 ≤ A ∧ ∀ f : ℝ → ℝ, LipschitzOnWith F f interval →
      f 0 = 0 → f 1 = 0 → (∀ s ∈ interval, f s ≤ circularCapHeight b s) →
      let V := graphBand (Ioo 0 1) f (circularCapHeight a - f)
      ∀ x ∈ V, ∀ y ∈ V, UniformPath V A x y := by
  obtain ⟨A,hA,H⟩ := uniformPath_constant_of_graphs_and_lens ha hab F ⟨(2*a)⁻¹, by positivity⟩
  refine ⟨A,hA,?_⟩
  intro f hf h₀ h₁ hcap
  apply H f (circularCapHeight a) hf (circularCapHeight_lipschitz ha)
  · simp [circularCapHeight, h₀, Real.sqrt_sq ha.le]
  · simp [circularCapHeight, h₁, Real.sqrt_sq ha.le]
  · intro s hs
    linarith [hcap s hs]

end Mo510489