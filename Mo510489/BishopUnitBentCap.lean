import Mo510489.BishopBentPoleInvariance
import Mo510489.BishopNestedCharts

/-! # The directed unit-disk cut in coordinates along its contact chord -/

namespace Mo510489

open Complex Set Metric

noncomputable section

private def turn (t : ℝ) := Complex.exp ((t : ℂ)*I)
private def chordRatio (a b z : ℂ) := (z-a)/(b-z)

private theorem ratio_im {a b : ℝ} {z : ℂ} :
    (chordRatio a b z).im = (b-a)*z.im / Complex.normSq ((b:ℂ)-z) := by
  rw [chordRatio,Complex.div_im]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,zero_sub]
  ring

/-- The strictly positive multiplier also specifies the side of the chord. -/
private theorem mem_bent_iff_ray {a b η : ℝ} (hab : a < b) (hη : 0 < η)
    (hπ : η < Real.pi/2) (z : ℂ) :
    z ∈ halfPlaneBentArc a b η '' Ioo (0:ℝ) 1 ↔ ∃ l : ℝ, 0 < l ∧ chordRatio a b z = l * turn η := by
  let v := chordRatio a b z
  have hs := Real.sin_pos_of_pos_of_lt_pi hη (by linarith [Real.pi_pos])
  have hT : (turn η).re = Real.cos η := Complex.exp_ofReal_mul_I_re _
  have hI : (turn η).im = Real.sin η := Complex.exp_ofReal_mul_I_im _
  rw [mem_halfPlaneBentArc_image_iff hab hη hπ]
  constructor
  · rintro ⟨hz,he⟩
    have hne : (b:ℂ) ≠ z := fun h => hz.ne' (by rw [← h]; rfl)
    have hm : 0 < v.im := by
      rw [show v.im = _ from ratio_im]
      exact div_pos (mul_pos (sub_pos.mpr hab) hz) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne))
    refine ⟨v.im/Real.sin η,div_pos hm hs,Complex.ext ?_ ?_⟩
    · change v.re = _
      rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hT,zero_mul,sub_zero]
      change Real.cos η * v.im = Real.sin η * v.re at he
      field_simp [hs.ne']
      linarith
    · change v.im = _
      rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hI,zero_mul,add_zero]
      field_simp
  · rintro ⟨l,hl,he⟩
    have hu : 0 < (chordRatio a b z).im := by
      rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hI,zero_mul,add_zero]
      exact mul_pos hl hs
    refine ⟨?_,?_⟩
    · rw [ratio_im] at hu
      exact pos_of_mul_pos_right ((div_pos_iff.mp hu).resolve_right
        (fun h => (Complex.normSq_nonneg _).not_gt h.2) |>.1) (sub_nonneg.mpr hab.le)
    · change Real.cos η * (chordRatio a b z).im = Real.sin η * (chordRatio a b z).re
      rw [he,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,hI,hT]
      ring

private theorem ratio_under_bishop {x q A B z : ℂ} (hq : q ≠ x) (ha : A ≠ q) (hb : B ≠ q)
    (hz : z ≠ q) (hB : B ≠ z) :
    chordRatio (bishopMobius x q A) (bishopMobius x q B) (bishopMobius x q z) =
      chordRatio A B z * ((B-q)/(A-q)) := by
  have hsub {s t : ℂ} (hs : s ≠ q) (ht : t ≠ q) :
      bishopMobius x q s - bishopMobius x q t =
        (2*I*(q-x))*(s-t)/((s-q)*(t-q)) := by
    rw [bishopMobius_eq_inv hs,bishopMobius_eq_inv ht]
    field_simp [sub_ne_zero.mpr hs,sub_ne_zero.mpr ht]
    ring
  rw [chordRatio,hsub hz ha,hsub hb hz,chordRatio]
  field_simp [I_ne_zero,sub_ne_zero.mpr hq,sub_ne_zero.mpr ha,sub_ne_zero.mpr hb,
    sub_ne_zero.mpr hz,sub_ne_zero.mpr hB]

private theorem unit_contact_chart {c s : ℝ} (hc : 0 < c) (hcs : s^2+c^2=1) :
    bishopMobius 0 (-1) (⟨c,s⟩ : ℂ) = (s/(1+c) : ℝ) := by
  have hn : (⟨c,s⟩ : ℂ) - (-1) ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith
  have h1 : 1+c ≠ 0 := by positivity
  simp only [bishopMobius,sub_zero,← sub_eq_add_neg]
  rw [mul_div_assoc',Complex.ofReal_div,div_eq_div_iff hn (by exact_mod_cast h1)]
  apply Complex.ext
  · simp [Complex.mul_re,Complex.mul_im,add_comm]
  · simp only [Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.neg_re,
      Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im]
    nlinarith only [hcs]

/-- In the unit disk the far gap is centered at 1, the pole is -1 and the
two contacts are cos δ ± i sin δ. The coordinates -i(z-cos δ) put the lower
contact on the left. For 0<δ<α the actual cut changes to the upper circular
cap of angle α-δ over that real chord. -/
theorem unit_bent_cut_mem_chord_cap {δ α : ℝ} (hδ : 0 < δ) (hδα : δ < α)
    (hαπ : α < Real.pi/2) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    let k := Real.sin δ / (1+Real.cos δ)
    let u := halfPlaneBentArc (-k) k α t
    let z := bishopMobiusInverse 0 (-1) u
    (-I*(z-(Real.cos δ : ℂ))) ∈ halfPlaneBentArc (-Real.sin δ) (Real.sin δ) (α-δ) '' Ioo (0:ℝ) 1 := by
  intro k u z
  let c := Real.cos δ
  let s := Real.sin δ
  let A : ℂ := ⟨c,-s⟩
  let B : ℂ := ⟨c,s⟩
  let Z := -I*(z-(c:ℂ))
  have hα := hδ.trans hδα
  have hδπ := hδα.trans hαπ
  have hg := sub_pos.mpr hδα
  have hgπ : α-δ < Real.pi/2 := by linarith
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hδπ⟩
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hcs : s^2+c^2=1 := Real.sin_sq_add_cos_sq _
  have hk : 0 < k := div_pos hs (by dsimp only [c] at hc; positivity)
  have ha : A ≠ -1 := fun h => by have hh := congrArg Complex.re h; change c = -1 at hh; linarith
  have hb : B ≠ -1 := fun h => by have hh := congrArg Complex.re h; change c = -1 at hh; linarith
  have hA : bishopMobius 0 (-1) A = (-k:ℝ) := by
    simpa [A,k,c,s,neg_div] using unit_contact_chart (c := c) (s := -s) hc (by simpa using hcs)
  have hB : bishopMobius 0 (-1) B = (k:ℝ) := unit_contact_chart hc hcs
  have hup := halfPlaneBentArc_im_pos (show -k<k by linarith) hα hαπ ht
  change 0 < u.im at hup
  have hune : u ≠ -I := fun h => by rw [h] at hup; norm_num at hup
  have hz : z ≠ -1 := bishopMobiusInverse_ne_pole (by norm_num) hune
  have hMz : bishopMobius 0 (-1) z = u := bishopMobius_bishopMobiusInverse (by norm_num) hune
  have hBz : B ≠ z := by
    intro h
    have hh := hB.symm.trans ((congrArg (bishopMobius 0 (-1)) h).trans hMz)
    exact hup.ne' (by rw [← hh]; rfl)
  have hrot : (B-(-1))/(A-(-1)) = turn δ := by
    apply (div_eq_iff (sub_ne_zero.mpr ha)).mpr
    apply Complex.ext <;>
      simp [A,B,turn,Complex.mul_re,Complex.mul_im,c,s] <;> nlinarith only [Real.sin_sq_add_cos_sq δ]
  have hphys : chordRatio A B z = chordRatio (-s:ℝ) s Z := by
    have hbot : (s:ℂ)-Z = -I*(B-z) := by
      dsimp only [Z,B]; apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
    have htop : Z-((-s:ℝ):ℂ) = -I*(z-A) := by
      dsimp only [Z,A]; apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [chordRatio,chordRatio,htop,hbot]
    field_simp [I_ne_zero,sub_ne_zero.mpr hBz]
  have he := ratio_under_bishop (x:=0) (q:=(-1)) (by norm_num) ha hb hz hBz
  rw [hA,hB,hMz,hrot,hphys] at he
  obtain ⟨l,hl,hline⟩ := (mem_bent_iff_ray (show -k<k by linarith) hα hαπ u).mp (mem_image_of_mem _ ht)
  apply (mem_bent_iff_ray (show -s<s by linarith) hg hgπ Z).mpr
  refine ⟨l,hl,?_⟩
  apply mul_right_cancel₀ (Complex.exp_ne_zero ((δ:ℂ)*I))
  change chordRatio (-s:ℝ) s Z * turn δ = (l:ℂ)*turn (α-δ)*turn δ
  rw [← he,hline,mul_assoc]
  congr 1
  rw [turn,turn,turn,← Complex.exp_add]
  congr 1
  push_cast
  ring


/-- The chord-cap calculation in a disk of arbitrary center and radius,
with the pole opposite the midpoint of its directed short gap. -/
theorem rotated_bent_cut_mem_chord_cap {Y k w : ℂ} (hk : k ≠ 0)
    {δ α : ℝ} (hδ : 0 < δ) (hδα : δ < α) (hαπ : α < Real.pi/2)
    (hw : w ≠ Y-k) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hcut : let l := Real.sin δ / (1 + Real.cos δ)
      bishopMobius Y (Y-k) w = halfPlaneBentArc (-l) l α t) :
    (-I * ((w-Y)/k - (Real.cos δ : ℂ))) ∈
      halfPlaneBentArc (-Real.sin δ) (Real.sin δ) (α-δ) '' Ioo (0:ℝ) 1 := by
  let z := (w-Y)/k
  have hz : z ≠ -1 := by
    intro h
    have h' := (div_eq_iff hk).mp h
    exact hw (by linear_combination h')
  have hY : Y+k*0 = Y := by ring
  have hP : Y+k*(-1) = Y-k := by ring
  have hW : Y+k*z = w := by dsimp only [z]; field_simp; ring
  have he := bishopMobius_similarity Y k 0 (-1) z hk
  rw [hY,hP,hW,hcut] at he
  have hzinv := bishopMobiusInverse_bishopMobius (x := (0:ℂ)) (q := -1) (by norm_num) hz
  rw [← he] at hzinv
  simpa only [hzinv] using unit_bent_cut_mem_chord_cap hδ hδα hαπ ht



/-- The real coordinates of the two tips in the antipodal-pole chart of a
recentered and rotated support disk. -/
theorem rotated_gap_tip_coordinate {C k : ℂ} (hk : k ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi/2) :
    let s := Real.sin δ/(1+Real.cos δ)
    bishopMobius C (C-k) (C+k*exp ((-δ:ℂ)*I)) = (-s:ℝ) ∧
      bishopMobius C (C-k) (C+k*exp ((δ:ℂ)*I)) = (s:ℝ) := by
  intro s
  have hC : C+k*0 = C := by ring
  have hp : C+k*(-1) = C-k := by ring
  have hc : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hδπ⟩
  have hleft : exp ((-δ:ℂ)*I) = ⟨Real.cos δ,-Real.sin δ⟩ := by
    apply Complex.ext
    · rw [← Complex.ofReal_neg,Complex.exp_ofReal_mul_I_re,Real.cos_neg]
    · rw [← Complex.ofReal_neg,Complex.exp_ofReal_mul_I_im,Real.sin_neg]
  have hright : exp ((δ:ℂ)*I) = ⟨Real.cos δ,Real.sin δ⟩ := by
    apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  constructor
  · have h := bishopMobius_similarity C k 0 (-1) (exp ((-δ:ℂ)*I)) hk
    rw [hC,hp] at h
    rw [h]
    rw [hleft]
    simpa only [s,neg_div] using unit_contact_chart (s := -Real.sin δ) hc (by
      rw [neg_sq]; exact Real.sin_sq_add_cos_sq _)
  · have h := bishopMobius_similarity C k 0 (-1) (exp ((δ:ℂ)*I)) hk
    rw [hC,hp] at h
    rw [h,hright]
    exact unit_contact_chart hc (Real.sin_sq_add_cos_sq _)

/-- In the parent chart, an outward short gap on the lower half of the
child disk produces the upward cap over its tilted chord. -/
theorem lower_disk_bent_cut_in_rotated_cap {C w : ℂ} {r φ δ α : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hδα : δ < α) (hαπ : α < Real.pi/2) :
    let E := exp ((φ:ℂ)*I)
    let k := (r:ℂ)*(-I)*E
    let l := Real.sin δ/(1+Real.cos δ)
    let h := r*Real.sin δ
    let m := C+k*Real.cos δ
    ∀ t ∈ Ioo (0:ℝ) 1, w ≠ C-k →
      bishopMobius C (C-k) w = halfPlaneBentArc (-l) l α t →
      w ∈ (fun u => m+E*u) '' (halfPlaneBentArc (-h) h (α-δ) '' Ioo 0 1) := by
  intro E k l h m t ht hw hcut
  have hnon : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero hnon (neg_ne_zero.mpr I_ne_zero)) (Complex.exp_ne_zero _)
  obtain ⟨j,hj,he⟩ := rotated_bent_cut_mem_chord_cap hk hδ hδα hαπ hw ht hcut
  let v := halfPlaneBentArc (-Real.sin δ) (Real.sin δ) (α-δ) j
  have hv : v = -I*((w-C)/k-((Real.cos δ:ℝ):ℂ)) := he
  have hsolve : w = m + E * ((r:ℂ)*v) := by
    rw [hv]
    dsimp only [m,k]
    have hexp : E ≠ 0 := Complex.exp_ne_zero _
    field_simp [hnon,I_ne_zero,hexp]
    ring
  have hcap : (r:ℂ)*v = halfPlaneBentArc (-h) h (α-δ) j := by
    have he := halfPlaneBentArc_affine (-Real.sin δ) (Real.sin δ) (α-δ) j r 0
    simpa only [add_zero,mul_neg,Complex.ofReal_zero,h,v] using he.symm
  exact ⟨(r:ℂ)*v,⟨j,hj,hcap.symm⟩,hsolve.symm⟩



/-- For an outward short gap on the upper half of a child disk, both
contact endpoints at or below the real axis force the interior of its
actual bent cap to remain at or below the real axis. -/
theorem upper_disk_bent_cut_below {C w : ℂ} {r φ δ α : ℝ} (hr : 0 < r)
    (hcos : 0 ≤ Real.cos φ) (hδ : 0 < δ) (hδα : δ < α) (hαπ : α < Real.pi/2) :
    let E := exp ((φ:ℂ)*I)
    let k := (r:ℂ)*I*E
    let l := Real.sin δ/(1+Real.cos δ)
    let h := r*Real.sin δ
    let m := C+k*Real.cos δ
    m.im-h*Real.sin φ ≤ 0 → m.im+h*Real.sin φ ≤ 0 →
    ∀ t ∈ Ioo (0:ℝ) 1, w ≠ C-k →
      bishopMobius C (C-k) w = halfPlaneBentArc (-l) l α t → w.im ≤ 0 := by
  intro E k l h m ha hb t ht hw hcut
  have hnon : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero hnon I_ne_zero) (Complex.exp_ne_zero _)
  obtain ⟨j,hj,he⟩ := rotated_bent_cut_mem_chord_cap hk hδ hδα hαπ hw ht hcut
  let v := halfPlaneBentArc (-Real.sin δ) (Real.sin δ) (α-δ) j
  have hv : v = -I*((w-C)/k-((Real.cos δ:ℝ):ℂ)) := he
  have hsolve : w = m - E * ((r:ℂ)*v) := by
    rw [hv]
    dsimp only [m,k]
    have hexp : E ≠ 0 := Complex.exp_ne_zero _
    field_simp [hnon,Complex.I_ne_zero,hexp]
    ring
  have hs := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hpos : 0 < α-δ := sub_pos.mpr hδα
  have hlt : α-δ < Real.pi/2 := by linarith
  have hs' : -Real.sin δ < Real.sin δ := by linarith
  have hV := halfPlaneBentArc_inside_diameter_disk hs' hpos hlt hj
  have hnorm : ‖v‖ < Real.sin δ := by
    simpa [v,show (Real.sin δ - -Real.sin δ)/2 = Real.sin δ by ring] using mem_ball.mp hV
  have hvr := (Complex.abs_re_le_norm v).trans hnorm.le
  have hvi : 0 ≤ v.im := (halfPlaneBentArc_im_pos hs' hpos hlt hj).le
  have hmid : m.im ≤ -h*|Real.sin φ| := by
    rcases le_total 0 (Real.sin φ) with h₁|h₁
    · rw [abs_of_nonneg h₁]
      linarith
    · rw [abs_of_nonpos h₁]
      linarith
  have hvr' : -(r*v.re*Real.sin φ) ≤ h*|Real.sin φ| := calc
    _ ≤ |r*v.re*Real.sin φ| := neg_le_abs _
    _ = r * |v.re| * |Real.sin φ| := by rw [abs_mul,abs_mul,abs_of_pos hr]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvr hr.le) (abs_nonneg _)
  rw [hsolve]
  simp only [E,Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,zero_mul,sub_zero]
  nlinarith only [hmid,hvr',mul_nonneg hcos (mul_nonneg hr.le hvi)]


end

end Mo510489
