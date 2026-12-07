import Mo510489.BishopCrescentGraphs

/-!
# Ambient extension of normalized graph coordinates

At a fixed horizontal coordinate, the extension is affine between the graphs
and is a translation below and above them. Outside the endpoint interval it
uses the corresponding terminal fiber. Clamping onto the closed band gives
a Lipschitz bound which does not deteriorate at a vanishing fiber.
-/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489

private noncomputable abbrev basis := Complex.orthonormalBasisOneI.repr
private noncomputable abbrev px (z : Plane) := (basis.symm z).re
private noncomputable abbrev py (z : Plane) := (basis.symm z).im
private noncomputable abbrev pt (s t : ℝ) : Plane := basis ⟨s,t⟩

private theorem pt_x (s t : ℝ) : px (pt s t) = s := by simp only [px, pt, LinearIsometryEquiv.symm_apply_apply]
private theorem pt_y (s t : ℝ) : py (pt s t) = t := by simp only [py, pt, LinearIsometryEquiv.symm_apply_apply]

private theorem pt_dist (s u t v : ℝ) : dist (pt s u) (pt t v) ≤ |s - t| + |u - v| := by
  rw [pt, pt, basis.isometry.dist_eq, dist_eq_norm]
  exact Complex.norm_le_abs_re_add_abs_im ((⟨s,u⟩ : ℂ) - ⟨t,v⟩)

private theorem px_lip : LipschitzWith 1 px := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, ← basis.symm.isometry.dist_eq x y, dist_eq_norm, Real.norm_eq_abs, px, Complex.sub_re]
    using Complex.abs_re_le_norm (basis.symm x - basis.symm y)

private theorem py_lip : LipschitzWith 1 py := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, ← basis.symm.isometry.dist_eq x y, dist_eq_norm, Real.norm_eq_abs, py, Complex.sub_im]
    using Complex.abs_im_le_norm (basis.symm x - basis.symm y)

private def clip (t : ℝ) := max 0 (min 1 t)
private theorem clip_mem (t : ℝ) : clip t ∈ interval := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private theorem clip_of_mem {t : ℝ} (ht : t ∈ interval) : clip t = t := by
  rw [clip,min_eq_right ht.2,max_eq_right ht.1]
private theorem clip_lip : LipschitzWith 1 clip := by
  change LipschitzWith 1 (fun t : ℝ => max 0 (min 1 t))
  exact (LipschitzWith.id.const_min 1).const_max 0

private noncomputable def fraction (l w v : ℝ) := clip ((v-l)/w)

/-- Moving between two fibers keeps the fractional position inside and
the displacement from the nearest endpoint outside. -/
private noncomputable def move (l w g h v : ℝ) :=
  g + fraction l w v * h + (v - (l + fraction l w v * w))

private theorem fraction_move {l w g h v : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h)
    (he : w = 0 ↔ h = 0) :
    fraction g h (move l w g h v) = fraction l w v := by
  by_cases hw₀ : w = 0
  · simp [fraction,hw₀,he.mp hw₀]
  have hw' := lt_of_le_of_ne hw (Ne.symm hw₀)
  have hh' := lt_of_le_of_ne hh (fun h' => hw₀ (he.mpr h'.symm))
  by_cases hlo : v ≤ l
  · have hv : fraction l w v = 0 := by
      dsimp [fraction,clip]
      have hle : (v-l)/w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo) hw
      simp [min_eq_right (hle.trans zero_le_one),max_eq_left hle]
    rw [move,hv,zero_mul,zero_mul,add_zero,add_zero]
    have hle : (g + (v-l) - g)/h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh
    simp only [fraction,clip,min_eq_right (hle.trans zero_le_one),max_eq_left hle]
  · by_cases hhi : l+w ≤ v
    · have hle : 1 ≤ (v-l)/w := (le_div_iff₀ hw').mpr (by linarith)
      have hv : fraction l w v = 1 := by simp [fraction,clip,min_eq_left hle]
      rw [move,hv,one_mul,one_mul]
      have hle' : 1 ≤ (g + h + (v-(l+w)) - g)/h := (le_div_iff₀ hh').mpr (by linarith)
      simp [fraction,clip,min_eq_left hle']
    · have hm : (v-l)/w ∈ interval := ⟨div_nonneg (by linarith) hw, (div_le_one hw').mpr (by linarith)⟩
      have hv : fraction l w v = (v-l)/w := clip_of_mem hm
      rw [move,hv,div_mul_cancel₀ _ hw₀]
      have hzero : v - (l + (v-l)) = 0 := by ring
      rw [hzero,add_zero,fraction,add_sub_cancel_left,mul_div_cancel_right₀ _ hh'.ne']
      exact clip_of_mem hm

private theorem move_inverse {l w g h v : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h)
    (he : w = 0 ↔ h = 0) : move g h l w (move l w g h v) = v := by
  rw [move, fraction_move hw hh he, move]
  ring

private noncomputable def baseX (z : Plane) := clip (px z)
private noncomputable def fracAt (f w : ℝ → ℝ) (z : Plane) :=
  fraction (f (baseX z)) (w (baseX z)) (py z)
private noncomputable def retractBand (f w : ℝ → ℝ) (z : Plane) :=
  graphFiber f w (baseX z) (fracAt f w z)

/-- The explicit plane map. -/
noncomputable def extendGraphFibers (f w g h : ℝ → ℝ) (z : Plane) : Plane :=
  pt (px z) (move (f (baseX z)) (w (baseX z)) (g (baseX z)) (h (baseX z)) (py z))

private theorem extend_inverse {f w g h : ℝ → ℝ}
    (hwidth : ∀ s ∈ interval, 0 ≤ w s ∧ 0 ≤ h s ∧ (w s = 0 ↔ h s = 0)) (z : Plane) :
    extendGraphFibers g h f w (extendGraphFibers f w g h z) = z := by
  simp only [extendGraphFibers, baseX, pt_x, pt_y]
  rw [move_inverse (hwidth _ (clip_mem _)).1 (hwidth _ (clip_mem _)).2.1 (hwidth _ (clip_mem _)).2.2]
  exact basis.apply_symm_apply z

private theorem clamped_height {l w v : ℝ} (hw : 0 ≤ w) :
    l + fraction l w v * w = max l (min (l+w) v) := by
  by_cases hw₀ : w = 0
  · simp [hw₀]
  have hp := lt_of_le_of_ne hw (Ne.symm hw₀)
  by_cases hlo : v ≤ l
  · have hle : (v-l)/w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo) hw
    simp [fraction,clip,min_eq_right (hle.trans zero_le_one),max_eq_left hle,
      min_eq_right (show v ≤ l+w by linarith),max_eq_left hlo]
  · by_cases hhi : l+w ≤ v
    · have hle : 1 ≤ (v-l)/w := (le_div_iff₀ hp).mpr (by linarith)
      simp [fraction,clip,min_eq_left hle,min_eq_left hhi,max_eq_right (show l ≤ l+w by linarith)]
    · have hm : (v-l)/w ∈ interval :=
        ⟨div_nonneg (by linarith) hw,(div_le_one hp).mpr (by linarith)⟩
      rw [fraction,clip_of_mem hm,div_mul_cancel₀ _ hw₀,
        min_eq_right (by linarith),max_eq_right (by linarith)]
      ring

private theorem base_lip : LipschitzWith 1 baseX := by
  change LipschitzWith 1 (clip ∘ px)
  simpa only [one_mul] using clip_lip.comp px_lip

private theorem lip_on_base {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f interval) :
    LipschitzWith L (f ∘ baseX) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hb : dist (baseX x) (baseX y) ≤ dist x y := by simpa using base_lip.dist_le_mul x y
  exact (hf.dist_le_mul _ (clip_mem _) _ (clip_mem _)).trans (mul_le_mul_of_nonneg_left hb L.coe_nonneg)

private def projectionConstant (F W : ℝ≥0) : ℝ≥0 := 1 + max F (max (F + W) 1)

private theorem retract_lip {f w : ℝ → ℝ} {F W : ℝ≥0} (hf : LipschitzOnWith F f interval)
    (hw : LipschitzOnWith W w interval) (hpos : ∀ s ∈ interval, 0 ≤ w s) :
    LipschitzWith (projectionConstant F W) (retractBand f w) := by
  have hlo := lip_on_base hf
  have hhi := hlo.add (lip_on_base hw)
  have hcl := hlo.max (hhi.min py_lip)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx := clamped_height (l := f (baseX x)) (v := py x) (hpos (baseX x) (clip_mem (px x)))
  have hy := clamped_height (l := f (baseX y)) (v := py y) (hpos (baseX y) (clip_mem (px y)))
  have hb : |baseX x - baseX y| ≤ dist x y := by simpa [Real.dist_eq] using base_lip.dist_le_mul x y
  have hv := hcl.dist_le_mul x y
  have hd := pt_dist (baseX x) (f (baseX x) + fracAt f w x * w (baseX x))
    (baseX y) (f (baseX y) + fracAt f w y * w (baseX y))
  change dist (retractBand f w x) (retractBand f w y) ≤ _ at hd
  rw [fracAt,fracAt,hx,hy] at hd
  rw [Real.dist_eq] at hv
  dsimp only [Function.comp_apply] at hv
  change _ ≤ (1 + (max F (max (F + W) 1) : ℝ≥0) : ℝ) * dist x y
  linarith only [hd,hb,hv]

private theorem extend_diff (f w g h : ℝ → ℝ) (z : Plane) :
    extendGraphFibers f w g h z =
      graphFiber g h (baseX z) (fracAt f w z) + (z - retractBand f w z) := by
  apply basis.symm.injective
  rw [map_add,map_sub]
  simp only [extendGraphFibers, graphFiber, retractBand, pt, LinearIsometryEquiv.symm_apply_apply]
  apply Complex.ext
  · simp [px]
  · simp [move,fracAt,py]

private theorem extend_lip {f w g h : ℝ → ℝ} {F W B : ℝ≥0}
    (hf : LipschitzOnWith F f interval) (hw : LipschitzOnWith W w interval)
    (hpos : ∀ s ∈ interval, 0 ≤ w s)
    (hcore : ∀ s ∈ interval, ∀ t ∈ interval, ∀ a ∈ interval, ∀ b ∈ interval,
      dist (graphFiber g h s a) (graphFiber g h t b) ≤
      (B:ℝ) * dist (graphFiber f w s a) (graphFiber f w t b)) :
    LipschitzWith ((B+1) * projectionConstant F W + 1) (extendGraphFibers f w g h) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hr := (retract_lip hf hw hpos).dist_le_mul x y
  have hc := hcore (baseX x) (clip_mem _) (baseX y) (clip_mem _)
    (fracAt f w x) (clip_mem _) (fracAt f w y) (clip_mem _)
  change _ ≤ (B:ℝ) * dist (retractBand f w x) (retractBand f w y) at hc
  have hr' := dist_sub_sub_le x (retractBand f w x) y (retractBand f w y)
  rw [extend_diff,extend_diff]
  apply (dist_add_add_le ..).trans
  push_cast
  linarith only [hc,hr,hr',mul_le_mul_of_nonneg_left hr B.coe_nonneg]

private theorem extend_at_fiber {f w g h : ℝ → ℝ} {s a : ℝ} (hs : s ∈ interval)
    (ha : a ∈ interval) (h₀ : w s = 0 → h s = 0) :
    extendGraphFibers f w g h (graphFiber f w s a) = graphFiber g h s a := by
  change pt (px (pt s _)) (move (f (baseX (pt s _))) (w (baseX (pt s _)))
    (g (baseX (pt s _))) (h (baseX (pt s _))) (py (pt s _))) = pt s _
  simp only [baseX, pt_x, pt_y, clip_of_mem hs]
  by_cases hzero : w s = 0
  · simp [move, hzero, h₀ hzero]
  · have he : fraction (f s) (w s) (f s + a*w s) = a := by
      rw [fraction,add_sub_cancel_left,mul_div_cancel_right₀ _ hzero,clip_of_mem ha]
    rw [move,he,sub_self,add_zero]

/-- Normalized graph fiber coordinates extend to a bi-Lipschitz homeomorphism
of the entire plane. The global constants depend only on the slopes and
relative width bounds, including when the minimum width is zero. -/
theorem exists_ambient_bilipschitz_graphBand (F W q Q : ℝ≥0) (hq : 0 < q) :
    ∃ L K : ℝ≥0, 0 < L ∧ 0 < K ∧ ∀ f w : ℝ → ℝ,
      LipschitzOnWith F f interval → LipschitzOnWith W w interval →
      (∀ s ∈ interval, (q:ℝ) * tentWidth s ≤ w s ∧ w s ≤ (Q:ℝ) * tentWidth s) →
      ∃ e : Plane ≃ₜ Plane, LipschitzWith L e ∧ LipschitzWith K e.symm ∧
        (∀ s ∈ interval, ∀ a ∈ interval, e (graphFiber 0 tentWidth s a) = graphFiber f w s a) ∧
        ∀ J ⊆ interval, e '' graphBand J 0 tentWidth = graphBand J f w := by
  let B := 1 + F + W + 2*Q
  let N := 2 + (1+F+W)/q
  refine ⟨(B+1)*projectionConstant 0 1+1,(N+1)*projectionConstant F W+1,by positivity,by positivity,?_⟩
  intro f w hf hw hwidth
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have h₀ : LipschitzOnWith 0 (0 : ℝ → ℝ) interval := (LipschitzWith.const (0:ℝ)).lipschitzOnWith
  have ht : LipschitzOnWith 1 tentWidth interval := by
    have hr : LipschitzWith 1 (fun s : ℝ => 1-s) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq,
        show (1-s) - (1-t) = -(s-t) by ring, abs_neg]
    change LipschitzOnWith 1 (fun t : ℝ => min t (1-t)) interval
    simpa [Function.id_def] using (LipschitzWith.id.min hr).lipschitzOnWith (s := interval)
  have htip (s : ℝ) (hs : s ∈ interval) :
      0 ≤ tentWidth s ∧ 0 ≤ w s ∧ (tentWidth s = 0 ↔ w s = 0) := by
    have ht₀ : 0 ≤ tentWidth s := le_min hs.1 (sub_nonneg.mpr hs.2)
    have hw₀ := (mul_nonneg hq'.le ht₀).trans (hwidth s hs).1
    refine ⟨ht₀,hw₀,?_,?_⟩
    · intro h
      exact le_antisymm (by simpa [h] using (hwidth s hs).2) hw₀
    · intro h
      have hn : (q:ℝ)*tentWidth s ≤ 0 := h ▸ (hwidth s hs).1
      exact le_antisymm (nonpos_of_mul_nonpos_right hn hq') ht₀
  let T := extendGraphFibers 0 tentWidth f w
  let S := extendGraphFibers f w 0 tentWidth
  have hT : LipschitzWith ((B+1)*projectionConstant 0 1+1) T := by
    apply extend_lip h₀ ht (fun s hs => (htip s hs).1)
    intro s hs t ht' a ha b _
    simpa [B] using (graphFiber_tent_bilipschitz (b := b) hf hw hq' Q.coe_nonneg hwidth hs ht' ha).1
  have hS : LipschitzWith ((N+1)*projectionConstant F W+1) S := by
    apply extend_lip hf hw (fun s hs => (htip s hs).2.1)
    intro s hs t ht' a ha b _
    simpa [N] using (graphFiber_tent_bilipschitz (b := b) hf hw hq' Q.coe_nonneg hwidth hs ht' ha).2
  let e : Plane ≃ₜ Plane := {
    toFun := T
    invFun := S
    left_inv := extend_inverse htip
    right_inv := extend_inverse (fun s hs => ⟨(htip s hs).2.1,(htip s hs).1,(htip s hs).2.2.symm⟩)
    continuous_toFun := hT.continuous
    continuous_invFun := hS.continuous }
  have he (s : ℝ) (hs : s ∈ interval) (a : ℝ) (ha : a ∈ interval) :
      e (graphFiber 0 tentWidth s a) = graphFiber f w s a :=
    extend_at_fiber hs ha (htip s hs).2.2.mp
  refine ⟨e,hT,hS,he,?_⟩
  intro J hJ
  ext z
  constructor
  · rintro ⟨_,⟨s,hs,a,ha,rfl⟩,rfl⟩
    exact ⟨s,hs,a,ha,(he s (hJ hs) a (hJ ha)).symm⟩
  · rintro ⟨s,hs,a,ha,rfl⟩
    exact ⟨_,⟨s,hs,a,ha,rfl⟩,he s (hJ hs) a (hJ ha)⟩

end Mo510489