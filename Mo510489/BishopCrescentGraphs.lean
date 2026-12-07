import Mo510489.BishopUniformModel

/-!
# Vertical coordinates for normalized graph crescents

The standard comparison region is the triangle above the interval (0,1)
and below min(s,1-s). The coordinate in each vertical fiber is its fractional
height. It can vary rapidly near either vertex, but its product with the
fiber width satisfies a uniform Lipschitz estimate up to the endpoints.
-/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489

/-- The point at fraction a of the height h above the lower graph f. -/
noncomputable def graphFiber (f h : ℝ → ℝ) (s a : ℝ) : Plane :=
  Complex.orthonormalBasisOneI.repr ⟨s, f s + a * h s⟩

private theorem graphFiber_dist_bounds (f h : ℝ → ℝ) (s a t b : ℝ) :
    let D := dist (graphFiber f h s a) (graphFiber f h t b)
    let V := |(f s + a * h s) - (f t + b * h t)|
    |s - t| ≤ D ∧ V ≤ D ∧ D ≤ |s - t| + V := by
  let z : ℂ := ⟨s, f s + a * h s⟩
  let w : ℂ := ⟨t, f t + b * h t⟩
  dsimp only [graphFiber]
  rw [Complex.orthonormalBasisOneI.repr.isometry.dist_eq, dist_eq_norm]
  exact ⟨Complex.abs_re_le_norm (z - w), Complex.abs_im_le_norm (z - w),
    Complex.norm_le_abs_re_add_abs_im (z - w)⟩

private theorem fiber_vertical_bound (f h : ℝ → ℝ) {s a t b : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hh : 0 ≤ h t) :
    |(f s + a * h s) - (f t + b * h t)| ≤
      |f s - f t| + |h s - h t| + |a - b| * h t := by
  calc
    _ = |(f s - f t + a * (h s - h t)) + (a - b) * h t| := by congr 1; ring
    _ ≤ |f s - f t| + |a| * |h s - h t| + |a - b| * h t := by
      exact (abs_add_le ..).trans (by rw [abs_mul, abs_of_nonneg hh]; gcongr; simpa [abs_mul] using abs_add_le (f s - f t) (a * (h s - h t)))
    _ ≤ _ := by rw [abs_of_nonneg ha.1]; gcongr; exact mul_le_of_le_one_left (abs_nonneg _) ha.2

private theorem scaled_fiber_difference (f h : ℝ → ℝ) {s a t b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h t) :
    |a - b| * h t ≤
      |(f s + a * h s) - (f t + b * h t)| + |f s - f t| + |h s - h t| := by
  let V := (f s + a * h s) - (f t + b * h t)
  calc
    _ = |(a - b) * h t| := by rw [abs_mul, abs_of_nonneg hh]
    _ = |(V - (f s - f t)) - a * (h s - h t)| := by
      congr 1
      dsimp [V]
      ring
    _ ≤ |V| + |f s - f t| + |a| * |h s - h t| :=
      (abs_sub ..).trans (by rw [abs_mul]; gcongr; exact abs_sub ..)
    _ ≤ _ := by rw [abs_of_nonneg ha.1]; gcongr; exact mul_le_of_le_one_left (abs_nonneg _) ha.2

/-- Comparing the widths of two graph bands bounds the distortion of the
map that keeps horizontal coordinate and fractional height. This estimate
also covers points on opposite boundary graphs and their common tips. -/
theorem graphFiber_dist_le {f h g k : ℝ → ℝ} {F H G K : ℝ≥0} {Q : ℝ}
    (hf : LipschitzOnWith F f interval) (hh : LipschitzOnWith H h interval)
    (hg : LipschitzOnWith G g interval) (hk : LipschitzOnWith K k interval)
    (hQ : 0 ≤ Q) (hwidth : ∀ s ∈ interval, 0 ≤ h s ∧ 0 ≤ k s ∧ h s ≤ Q * k s)
    {s t a b : ℝ} (hs : s ∈ interval) (ht : t ∈ interval) (ha : a ∈ interval) :
    dist (graphFiber f h s a) (graphFiber f h t b) ≤
      (1 + (F:ℝ) + H + Q * (1 + G + K)) * dist (graphFiber g k s a) (graphFiber g k t b) := by
  let D := dist (graphFiber g k s a) (graphFiber g k t b)
  have hsrc := graphFiber_dist_bounds g k s a t b
  have hdst := graphFiber_dist_bounds f h s a t b
  have hsD : |s - t| ≤ D := hsrc.1
  have hL {u : ℝ → ℝ} {L : ℝ≥0} (hu : LipschitzOnWith L u interval) :
      |u s - u t| ≤ (L : ℝ) * D :=
    (show |u s - u t| ≤ (L : ℝ) * |s - t| by simpa only [Real.dist_eq] using hu.dist_le_mul s hs t ht).trans
      (mul_le_mul_of_nonneg_left hsD L.coe_nonneg)
  have hw := hwidth t ht
  have hdiff : |a - b| * k t ≤ (1 + (G:ℝ) + K) * D := by
    have h := scaled_fiber_difference g k (s := s) (t := t) (b := b) ha hw.2.1
    have hv := hsrc.2.1
    change _ ≤ D at hv
    linarith [hL hg, hL hk]
  have hpart : |a - b| * h t ≤ Q * ((1 + (G:ℝ) + K) * D) := calc
    _ ≤ |a - b| * (Q * k t) := mul_le_mul_of_nonneg_left hw.2.2 (abs_nonneg _)
    _ = Q * (|a - b| * k t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiff hQ
  change _ ≤ _ * D
  have hv := fiber_vertical_bound f h (s := s) (t := t) (b := b) ha hw.1
  linarith [hdst.2.2, hL hf, hL hh]

/-- The standard triangular width. -/
def tentWidth (s : ℝ) : ℝ := min s (1 - s)

private theorem tentWidth_lipschitz : LipschitzWith 1 tentWidth := by
  have hr : LipschitzWith 1 (fun s : ℝ => 1 - s) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
      show (1 - s) - (1 - t) = -(s - t) by ring, abs_neg]
  change LipschitzWith 1 (fun s : ℝ => min s (1 - s))
  simpa [Function.id_def] using LipschitzWith.id.min hr

/-- A single coordinate correspondence works on the closed graph strip and
on its interior. The constants depend on the slopes and relative widths,
and do not involve the smallest vertical fiber near a vertex. -/
theorem graphFiber_tent_bilipschitz {f w : ℝ → ℝ} {F W : ℝ≥0} {q Q : ℝ}
    (hf : LipschitzOnWith F f interval) (hw : LipschitzOnWith W w interval)
    (hq : 0 < q) (hQ : 0 ≤ Q)
    (width : ∀ s ∈ interval, q * tentWidth s ≤ w s ∧ w s ≤ Q * tentWidth s)
    {s t a b : ℝ} (hs : s ∈ interval) (ht : t ∈ interval) (ha : a ∈ interval) :
    let dt := dist (graphFiber 0 tentWidth s a) (graphFiber 0 tentWidth t b)
    let dw := dist (graphFiber f w s a) (graphFiber f w t b)
    dw ≤ (1 + (F:ℝ) + W + 2 * Q) * dt ∧
      dt ≤ (2 + (1 + (F:ℝ) + W) / q) * dw := by
  have htt (s : ℝ) (hs : s ∈ interval) : 0 ≤ tentWidth s :=
    le_min hs.1 (sub_nonneg.mpr hs.2)
  have hww (s : ℝ) (hs : s ∈ interval) : 0 ≤ w s :=
    (mul_nonneg hq.le (htt s hs)).trans (width s hs).1
  have h₀ : LipschitzOnWith 0 (0 : ℝ → ℝ) interval := (LipschitzWith.const (0:ℝ)).lipschitzOnWith
  have h₁ := graphFiber_dist_le (b := b) hf hw h₀ tentWidth_lipschitz.lipschitzOnWith hQ
    (fun s hs => ⟨hww s hs, htt s hs, (width s hs).2⟩) hs ht ha
  have h₂ := graphFiber_dist_le (b := b) h₀ tentWidth_lipschitz.lipschitzOnWith hf hw
    (inv_nonneg.mpr hq.le) (fun s hs => ⟨htt s hs, hww s hs, by
      rw [← div_eq_inv_mul, le_div_iff₀ hq, mul_comm]
      exact (width s hs).1⟩) hs ht ha
  constructor
  · convert h₁ using 1
    push_cast
    ring
  · convert h₂ using 1
    push_cast
    ring

/-- A graph band with both coordinates ranging over J. Taking J=(0,1)
gives the open band, while J=[0,1] also includes the boundary and tips. -/
def graphBand (J : Set ℝ) (f w : ℝ → ℝ) : Set Plane :=
  {z | ∃ s ∈ J, ∃ a ∈ J, graphFiber f w s a = z}

open Classical in
private noncomputable def chooseGraphMap (J : Set ℝ) (f w g k : ℝ → ℝ) (z : Plane) : Plane :=
  if hz : z ∈ graphBand J f w then
    graphFiber g k hz.choose (hz.choose_spec.2.choose)
  else z

/-- A bijective bi-Lipschitz correspondence of the *closed* normalized
bands that also matches their interiors. No value of the fractional height
is singled out at a tip; all choices give the same point in the target. -/
theorem exists_bilipschitz_graphBand_map {f w : ℝ → ℝ} {F W : ℝ≥0} {q Q : ℝ}
    (hf : LipschitzOnWith F f interval) (hw : LipschitzOnWith W w interval)
    (hq : 0 < q) (hQ : 0 ≤ Q)
    (width : ∀ s ∈ interval, q * tentWidth s ≤ w s ∧ w s ≤ Q * tentWidth s) :
    ∃ T : Plane → Plane, BijOn T (graphBand interval 0 tentWidth) (graphBand interval f w) ∧
      T '' graphBand (Ioo 0 1) 0 tentWidth = graphBand (Ioo 0 1) f w ∧
      ∀ x ∈ graphBand interval 0 tentWidth, ∀ y ∈ graphBand interval 0 tentWidth,
        dist (T x) (T y) ≤ (1 + (F:ℝ) + W + 2 * Q) * dist x y ∧
          dist x y ≤ (2 + (1 + (F:ℝ) + W) / q) * dist (T x) (T y) := by
  classical
  let T := chooseGraphMap interval 0 tentWidth f w
  have hT {s a : ℝ} (hs : s ∈ interval) (ha : a ∈ interval) :
      T (graphFiber 0 tentWidth s a) = graphFiber f w s a := by
    let z := graphFiber 0 tentWidth s a
    have hz : z ∈ graphBand interval 0 tentWidth := ⟨s, hs, a, ha, rfl⟩
    let u := hz.choose
    let b := hz.choose_spec.2.choose
    have hub : graphFiber 0 tentWidth u b = z := hz.choose_spec.2.choose_spec.2
    have hh := (graphFiber_tent_bilipschitz (b := a) hf hw hq hQ width
      hz.choose_spec.1 hs hz.choose_spec.2.choose_spec.1).1
    change dist (graphFiber f w u b) _ ≤ _ * dist (graphFiber 0 tentWidth u b) z at hh
    rw [hub, dist_self, mul_zero, dist_le_zero] at hh
    change chooseGraphMap interval 0 tentWidth f w z = _
    simpa only [chooseGraphMap, dif_pos hz] using hh
  have hdist (x : Plane) (hx : x ∈ graphBand interval 0 tentWidth)
      (y : Plane) (hy : y ∈ graphBand interval 0 tentWidth) :
      dist (T x) (T y) ≤ (1 + (F:ℝ) + W + 2 * Q) * dist x y ∧
      dist x y ≤ (2 + (1 + (F:ℝ) + W) / q) * dist (T x) (T y) := by
    obtain ⟨s, hs, a, ha, rfl⟩ := hx
    obtain ⟨t, ht, b, hb, rfl⟩ := hy
    rw [hT hs ha, hT ht hb]
    exact graphFiber_tent_bilipschitz hf hw hq hQ width hs ht ha
  have hmaps (J : Set ℝ) (hJ : J ⊆ interval) :
      T '' graphBand J 0 tentWidth = graphBand J f w := by
    ext z
    constructor
    · rintro ⟨_, ⟨s, hs, a, ha, rfl⟩, rfl⟩
      exact ⟨s, hs, a, ha, (hT (hJ hs) (hJ ha)).symm⟩
    · rintro ⟨s, hs, a, ha, rfl⟩
      exact ⟨_, ⟨s, hs, a, ha, rfl⟩, hT (hJ hs) (hJ ha)⟩
  refine ⟨T, ⟨?_, ?_, ?_⟩, hmaps _ Ioo_subset_Icc_self, hdist⟩
  · exact mapsTo_iff_image_subset.mpr (hmaps _ Subset.rfl).le
  · intro x hx y hy hxy
    have hh := (hdist x hx y hy).2
    simpa only [hxy, dist_self, mul_zero, dist_le_zero] using hh
  · exact (hmaps _ Subset.rfl).ge

/-- Uniform paths transfer through a bi-Lipschitz map on a closed model
even if the map has no prescribed values outside. A nearest frontier point
of the target controls the distance to every point of its complement. -/
theorem uniformPath_of_closed_model {U V D E : Set Plane} {T : Plane → Plane}
    (hU : U ⊆ D) (hV : IsOpen V) (hE : IsClosed E) (hT : BijOn T D E)
    (himage : T '' U = V) {A L K : ℝ≥0} (hA : 0 < A) (hL : 0 < L) (hK : 0 < K)
    (hLip : LipschitzOnWith L T D)
    (hInv : ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ (K:ℝ) * dist (T x) (T y))
    {x y : Plane} (hp : UniformPath U A x y) :
    UniformPath V (A * L * K) (T x) (T y) := by
  obtain ⟨γ, hγ, hlip, hclear⟩ := hp
  have hm : MapsTo T U V := mapsTo_iff_image_subset.mpr himage.le
  have hmD : MapsTo γ interval D := fun t ht => hU (hγ.2.1 ht)
  have hx : x ∈ D := hγ.2.2.1 ▸ hmD (show (0:ℝ) ∈ interval from ⟨le_rfl, zero_le_one⟩)
  have hy : y ∈ D := hγ.2.2.2 ▸ hmD (show (1:ℝ) ∈ interval from ⟨zero_le_one, le_rfl⟩)
  have hVE : V ⊆ E := by rw [← himage]; exact (image_mono hU).trans hT.1.image_subset
  refine ⟨T ∘ γ, ⟨hLip.continuousOn.comp hγ.1 hmD, hm.comp hγ.2.1,
    congrArg T hγ.2.2.1, congrArg T hγ.2.2.2⟩, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have h₁ := hLip.dist_le_mul _ (hmD hs) _ (hmD ht)
    have h₂ := hlip.dist_le_mul s hs t ht
    change dist (γ s) (γ t) ≤ (A : ℝ) * dist x y * dist s t at h₂
    change dist (T (γ s)) (T (γ t)) ≤ (A : ℝ) * L * K * dist (T x) (T y) * dist s t
    calc
      _ ≤ (L : ℝ) * ((A : ℝ) * dist x y * dist s t) := h₁.trans
        (mul_le_mul_of_nonneg_left h₂ L.coe_nonneg)
      _ ≤ (L : ℝ) * ((A : ℝ) * ((K : ℝ) * dist (T x) (T y)) * dist s t) := by
        gcongr
        exact hInv x hx y hy
      _ = _ := by ring
  · intro t ht z hz
    have ht' : t ∈ interval := ⟨ht.1.le, ht.2.le⟩
    have hpV := hm (hγ.2.1 ht')
    obtain ⟨w, hw, hwd⟩ := exists_mem_frontier_infDist_compl_eq_dist hpV
      (show V ≠ univ by intro h; exact hz (h ▸ mem_univ _))
    have hwE := (hE.closure_subset_iff.mpr hVE) (frontier_subset_closure hw)
    obtain ⟨u, hu, rfl⟩ := hT.2.2 hwE
    have huU : u ∉ U := fun h => hw.2 (hV.interior_eq.symm ▸ hm h)
    have hdist : dist (T (γ t)) (T u) ≤ dist (T (γ t)) z := hwd ▸
      (infDist_le_dist_of_mem (show z ∈ Vᶜ from hz))
    have hbound := (hclear t ht u huU).trans ((hInv _ (hmD ht') _ hu).trans
      (mul_le_mul_of_nonneg_left hdist K.coe_nonneg))
    have ht₀ : 0 ≤ min t (1 - t) := le_min ht.1.le (sub_nonneg.mpr ht.2.le)
    have ha : 0 < (A : ℝ) := by exact_mod_cast hA
    have hl : 0 < (L : ℝ) := by exact_mod_cast hL
    have hk : 0 < (K : ℝ) := by exact_mod_cast hK
    rw [div_mul_eq_mul_div] at hbound
    have hmul := (div_le_iff₀ ha).mp hbound
    change dist (T x) (T y) / ((A : ℝ) * L * K) * min t (1 - t) ≤ dist (T (γ t)) z
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (mul_pos ha hl) hk)]
    calc
      _ ≤ ((L : ℝ) * dist x y) * min t (1 - t) :=
        mul_le_mul_of_nonneg_right (hLip.dist_le_mul x hx y hy) ht₀
      _ = (L : ℝ) * (dist x y * min t (1 - t)) := by ring
      _ ≤ (L : ℝ) * ((K : ℝ) * dist (T (γ t)) z * A) :=
        mul_le_mul_of_nonneg_left hmul hl.le
      _ = _ := by ring

/-- A convex domain in a unit ball containing the concentric ball of radius
2/A has uniform paths of constant A. The path contracts the endpoint chord
toward the common ball center. -/
theorem uniformPath_convex_between_balls {G : Set Plane} {c x y : Plane} {A : ℝ≥0}
    (hA : (2:ℝ≥0) ≤ A) (hconv : Convex ℝ G) (hinner : ball c (2 / (A:ℝ)) ⊆ G)
    (houter : G ⊆ ball c 1) (hx : x ∈ G) (hy : y ∈ G) : UniformPath G A x y := by
  have ha : (2:ℝ) ≤ A := by exact_mod_cast hA
  have ha₀ : 0 < (A:ℝ) := by linarith
  let d := dist x y
  let k (t : ℝ) := 1 - d / 2 * tentWidth t
  let p : ℝ → Plane := AffineMap.lineMap x y
  let γ (t : ℝ) := AffineMap.lineMap c (p t) (k t)
  have hd : 0 ≤ d := dist_nonneg
  have hd₂ : d ≤ 2 := by
    have := dist_triangle_right x y c
    dsimp [d]
    linarith [mem_ball.mp (houter hx), mem_ball.mp (houter hy)]
  have hm₀ {t : ℝ} (ht : t ∈ interval) : 0 ≤ tentWidth t :=
    le_min ht.1 (sub_nonneg.mpr ht.2)
  have hk {t : ℝ} (ht : t ∈ interval) : k t ∈ interval := by
    have h₁ : tentWidth t ≤ 1 := (min_le_left _ _).trans ht.2
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ d / 2 by positivity)
    change 0 ≤ 1 - d / 2 * tentWidth t ∧ 1 - d / 2 * tentWidth t ≤ 1
    constructor <;> nlinarith [mul_nonneg hd (hm₀ ht)]
  have hp {t : ℝ} (ht : t ∈ interval) : p t ∈ G := hconv.mapsTo_lineMap hx hy ht
  have hc : c ∈ G := hinner (mem_ball_self (by positivity))
  have hkdist (s t : ℝ) : dist (k s) (k t) ≤ d / 2 * dist s t := by
    have h := tentWidth_lipschitz.dist_le_mul s t
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
    rw [Real.dist_eq, show k s - k t = -(d / 2) * (tentWidth s - tentWidth t) by dsimp [k]; ring,
      abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ d / 2 by positivity)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hlip : LipschitzOnWith (A * ⟨dist x y, dist_nonneg⟩) γ interval := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    let m := AffineMap.lineMap c (p t) (k s)
    have h₁ : dist (γ s) m ≤ dist (p s) (p t) := by
      change dist (AffineMap.lineMap c (p s) (k s)) (AffineMap.lineMap c (p t) (k s)) ≤ _
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, dist_add_left]
      exact (dist_smul_le ..).trans (by rw [Real.norm_eq_abs, abs_of_nonneg (hk hs).1]; exact mul_le_of_le_one_left dist_nonneg (hk hs).2)
    have h₂ : dist m (γ t) ≤ d / 2 * dist s t := by
      change dist (AffineMap.lineMap c (p t) (k s)) (AffineMap.lineMap c (p t) (k t)) ≤ _
      rw [dist_lineMap_lineMap]
      exact (mul_le_of_le_one_right dist_nonneg (by simpa only [dist_comm c] using (mem_ball.mp (houter (hp ht))).le)).trans (hkdist s t)
    have hchord : dist (p s) (p t) = dist s t * d := dist_lineMap_lineMap _ _ _ _
    change dist (γ s) (γ t) ≤ (A:ℝ) * d * dist s t
    have hb := mul_le_mul_of_nonneg_right ha (mul_nonneg hd (dist_nonneg (x := s) (y := t)))
    nlinarith [dist_triangle (γ s) m (γ t), mul_nonneg hd (dist_nonneg (x := s) (y := t))]
  refine ⟨γ, ⟨hlip.continuousOn, fun t ht => hconv.mapsTo_lineMap hc (hp ht) (hk ht), ?_, ?_⟩, hlip, ?_⟩
  · simp [γ, k, tentWidth, p]
  · simp [γ, k, tentWidth, p]
  · intro t ht z hz
    have ht' : t ∈ interval := ⟨ht.1.le, ht.2.le⟩
    have hcoef : d / (A:ℝ) * min t (1-t) = (2 / (A:ℝ)) * (1 - k t) := by
      dsimp [k, tentWidth]
      ring
    change d / (A:ℝ) * min t (1-t) ≤ _
    rw [hcoef]
    by_contra! hsmall
    have hpos : 0 < 1 - k t := by
      by_contra! hneg
      exact (not_lt_of_ge dist_nonneg) (hsmall.trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg))
    let u := c + (1 - k t)⁻¹ • (z - γ t)
    have hu : u ∈ G := by
      apply hinner
      rw [mem_ball, show dist u c = (1 - k t)⁻¹ * dist (γ t) z by
        rw [dist_comm (γ t), dist_eq_norm z, ← div_eq_inv_mul]
        dsimp [u]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), div_eq_inv_mul]]
      rwa [← div_eq_inv_mul, div_lt_iff₀ hpos]
    have he : AffineMap.lineMap u (p t) (k t) = z := by
      rw [AffineMap.lineMap_apply_module]
      change (1 - k t) • (c + (1 - k t)⁻¹ • (z - γ t)) + k t • p t = z
      rw [smul_add, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      change (1 - k t) • c + (z - AffineMap.lineMap c (p t) (k t)) + k t • p t = z
      rw [AffineMap.lineMap_apply_module]
      abel
    exact hz (he ▸ hconv.mapsTo_lineMap hu (hp ht') (hk ht'))

private noncomputable abbrev xy := Complex.orthonormalBasisOneI.repr.symm

private theorem mem_open_graphBand_iff {f w : ℝ → ℝ} (hw : ∀ s ∈ Ioo (0:ℝ) 1, 0 < w s)
    (z : Plane) : z ∈ graphBand (Ioo 0 1) f w ↔ (xy z).re ∈ Ioo 0 1 ∧
      f (xy z).re < (xy z).im ∧ (xy z).im < f (xy z).re + w (xy z).re := by
  constructor
  · rintro ⟨s, hs, a, ha, rfl⟩
    simp only [graphFiber, xy, LinearIsometryEquiv.symm_apply_apply]
    exact ⟨hs, by linarith [mul_pos ha.1 (hw s hs)],
      by linarith [mul_lt_mul_of_pos_right ha.2 (hw s hs)]⟩
  · rintro ⟨hs, hlo, hhi⟩
    let s := (xy z).re
    let v := (xy z).im
    have hws : 0 < w s := hw s hs
    refine ⟨s, hs, (v - f s) / w s, ⟨div_pos (sub_pos.mpr hlo) hws, (div_lt_one hws).mpr ?_⟩, ?_⟩
    · change v < f s + w s at hhi
      linarith
    · apply xy.injective
      rw [graphFiber, show xy = Complex.orthonormalBasisOneI.repr.symm from rfl,
        LinearIsometryEquiv.symm_apply_apply]
      apply Complex.ext
      · rfl
      · change f s + (v - f s) / w s * w s = v
        rw [div_mul_cancel₀ _ hws.ne']
        ring

private theorem tent_pos {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < tentWidth s :=
  lt_min hs.1 (sub_pos.mpr hs.2)

private theorem mem_triangle (z : Plane) : z ∈ graphBand (Ioo 0 1) 0 tentWidth ↔
    0 < (xy z).im ∧ (xy z).im < (xy z).re ∧ (xy z).im + (xy z).re < 1 := by
  rw [mem_open_graphBand_iff (fun _ hs => tent_pos hs)]
  simp only [Pi.zero_apply, zero_add, tentWidth, lt_min_iff, mem_Ioo]
  constructor <;> rintro ⟨h₁,h₂,h₃⟩
  · exact ⟨h₂,h₃.1,by linarith [h₃.2]⟩
  · exact ⟨⟨by linarith,by linarith⟩,h₁,h₂,by linarith⟩

/-- The reference triangle is open and convex, with concentric inner and
outer comparison disks of radii one eighth and one. -/
theorem tentTriangle_sandwich :
    let T := graphBand (Ioo 0 1) 0 tentWidth
    ∃ c : Plane, IsOpen T ∧ Convex ℝ T ∧ ball c (1/8) ⊆ T ∧ T ⊆ ball c 1 := by
  dsimp only
  let c : Plane := xy.symm ⟨1/2,1/4⟩
  let R := Complex.reCLM.comp xy.toContinuousLinearMap
  let I := Complex.imCLM.comp xy.toContinuousLinearMap
  have hset : graphBand (Ioo 0 1) 0 tentWidth =
      {z | 0 < I z} ∩ {z | (I - R) z < 0} ∩ {z | (I + R) z < 1} := by
    ext z
    rw [mem_triangle]
    change _ ↔ (0 < (xy z).im ∧ (xy z).im - (xy z).re < 0) ∧ (xy z).im + (xy z).re < 1
    simp only [sub_lt_zero, and_assoc]
  have hconv : Convex ℝ (graphBand (Ioo 0 1) 0 tentWidth) := by
    rw [hset]
    exact ((convex_halfSpace_gt I.toLinearMap.isLinear 0).inter
      (convex_halfSpace_lt (I - R).toLinearMap.isLinear 0)).inter
        (convex_halfSpace_lt (I + R).toLinearMap.isLinear 1)
  have hcoord (z : Plane) :
      |(xy z).re - 1 / 2| ≤ dist z c ∧ |(xy z).im - 1 / 4| ≤ dist z c ∧
      dist z c ≤ |(xy z).re - 1 / 2| + |(xy z).im - 1 / 4| := by
    rw [← xy.isometry.dist_eq z c, show xy c = ⟨1/2,1/4⟩ from xy.apply_symm_apply _, dist_eq_norm]
    let v : ℂ := xy z - ⟨1/2,1/4⟩
    exact ⟨Complex.abs_re_le_norm v, Complex.abs_im_le_norm v, Complex.norm_le_abs_re_add_abs_im v⟩
  refine ⟨c,?_,hconv,?_,?_⟩
  · rw [hset]
    exact ((isOpen_lt continuous_const I.continuous).inter
      (isOpen_lt (I-R).continuous continuous_const)).inter (isOpen_lt (I+R).continuous continuous_const)
  · intro z hz
    have hd : dist z c < 1 / 8 := hz
    obtain ⟨hr, hi, -⟩ := hcoord z
    rw [mem_triangle]
    have hr' := abs_lt.mp (hr.trans_lt hd)
    have hi' := abs_lt.mp (hi.trans_lt hd)
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro z hz
    obtain ⟨hi, hr, hs⟩ := (mem_triangle z).mp hz
    have h₁ : |(xy z).re - 1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have h₂ : |(xy z).im - 1/4| ≤ 1/4 := abs_le.mpr ⟨by linarith,by linarith⟩
    apply mem_ball.mpr
    linarith [(hcoord z).2.2]

/-- Uniform paths in the reference triangle. -/
theorem uniformPath_tentTriangle {x y : Plane}
    (hx : x ∈ graphBand (Ioo 0 1) 0 tentWidth) (hy : y ∈ graphBand (Ioo 0 1) 0 tentWidth) :
    UniformPath (graphBand (Ioo 0 1) 0 tentWidth) 16 x y := by
  obtain ⟨c,_,hconv,hin,hout⟩ := tentTriangle_sandwich
  exact uniformPath_convex_between_balls (c := c) (by norm_num) hconv (by convert hin using 2; norm_num)
    hout hx hy

private theorem isOpen_graphBand {f w : ℝ → ℝ} (hf : ContinuousOn f interval)
    (hw : ContinuousOn w interval) (hpos : ∀ s ∈ Ioo (0:ℝ) 1, 0 < w s) :
    IsOpen (graphBand (Ioo 0 1) f w) := by
  let r (z : Plane) := (xy z).re
  let i (z : Plane) := (xy z).im
  have hr : Continuous r := Complex.continuous_re.comp xy.continuous
  have hi : Continuous i := Complex.continuous_im.comp xy.continuous
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨hs,hlo,hhi⟩ := (mem_open_graphBand_iff hpos z).mp hz
  have hsr : interval ∈ nhds (r z) := Icc_mem_nhds hs.1 hs.2
  have hff : ContinuousAt (f ∘ r) z := (hf.continuousAt hsr).comp hr.continuousAt
  have hww : ContinuousAt (w ∘ r) z := (hw.continuousAt hsr).comp hr.continuousAt
  have hx := hr.continuousAt (isOpen_Ioo.mem_nhds hs)
  have hy := hff.eventually_lt (hi.continuousAt (x := z)) hlo
  have hv := (hi.continuousAt (x := z)).eventually_lt (hff.add hww) hhi
  filter_upwards [hx,hy,hv] with p hp ha hb
  exact (mem_open_graphBand_iff hpos p).mpr ⟨hp,ha,hb⟩

private theorem isCompact_closed_graphBand {f w : ℝ → ℝ} (hf : ContinuousOn f interval)
    (hw : ContinuousOn w interval) : IsCompact (graphBand interval f w) := by
  let B := interval ×ˢ interval
  have hf' : ContinuousOn (fun p : ℝ × ℝ => f p.1) B :=
    hf.comp continuous_fst.continuousOn (fun _ h => h.1)
  have hw' : ContinuousOn (fun p : ℝ × ℝ => w p.1) B :=
    hw.comp continuous_fst.continuousOn (fun _ h => h.1)
  have hcont : ContinuousOn (fun p : ℝ × ℝ => graphFiber f w p.1 p.2) B :=
    Complex.orthonormalBasisOneI.repr.continuous.comp_continuousOn
      (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        (continuous_fst.continuousOn.prodMk (hf'.add (continuous_snd.continuousOn.mul hw'))))
  have himg : (fun p : ℝ × ℝ => graphFiber f w p.1 p.2) '' B = graphBand interval f w := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1,hp.1,p.2,hp.2,rfl⟩
    · rintro ⟨s,hs,a,ha,rfl⟩
      exact ⟨(s,a),⟨hs,ha⟩,rfl⟩
  exact himg ▸ (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hcont

/-- The open graph crescent has uniform paths with a scale-free constant.
The lower graph and the width need only be Lipschitz on the base interval.
The two-sided tent estimate permits changes of slope arbitrarily close to
the common tips. -/
theorem uniformPath_graphCrescent {f w : ℝ → ℝ} {F W q Q : ℝ≥0}
    (hf : LipschitzOnWith F f interval) (hw : LipschitzOnWith W w interval) (hq : 0 < q)
    (width : ∀ s ∈ interval, (q:ℝ) * tentWidth s ≤ w s ∧ w s ≤ (Q:ℝ) * tentWidth s)
    {x y : Plane} (hx : x ∈ graphBand (Ioo 0 1) f w) (hy : y ∈ graphBand (Ioo 0 1) f w) :
    UniformPath (graphBand (Ioo 0 1) f w)
      (16 * (1 + F + W + 2 * Q) * (2 + (1 + F + W) / q)) x y := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  obtain ⟨T,hT,hmap,hd⟩ := exists_bilipschitz_graphBand_map hf hw hq' Q.coe_nonneg width
  rw [← hmap] at hx hy
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  have hpos (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 < w s :=
    (mul_pos hq' (tent_pos hs)).trans_le (width s ⟨hs.1.le,hs.2.le⟩).1
  refine uniformPath_of_closed_model ?_ (isOpen_graphBand hf.continuousOn hw.continuousOn hpos)
    (isCompact_closed_graphBand hf.continuousOn hw.continuousOn).isClosed hT hmap
    (by norm_num) (by positivity) (by positivity) ?_ ?_ (uniformPath_tentTriangle hu hv)
  · rintro z ⟨s,hs,a,ha,rfl⟩
    exact ⟨s,⟨hs.1.le,hs.2.le⟩,a,⟨ha.1.le,ha.2.le⟩,rfl⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa using (hd x hx y hy).1
  · intro x hx y hy
    simpa using (hd x hx y hy).2

end Mo510489