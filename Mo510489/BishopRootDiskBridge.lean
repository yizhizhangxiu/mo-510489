import Mo510489.BishopRootBranchCrescent

/-! R11: explicit root disk chart onto its physical support disk, and
vertical bridges from the two reference outer caps to the free circle.
Candidate source, not kernel checked here. -/
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e := Complex.orthonormalBasisOneI.repr

theorem rootExplicit_power₁₁ (X A : ℂ) (t : ℝ) (z : ℂ)
    (hd : (t:ℂ)*z+I ≠ 0) :
    ‖(t:ℂ)*z+I‖^2 - ‖(t:ℂ)*z+I-2*I*z‖^2 =
      4*(1/4-‖z-(1/2:ℂ)‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,show (2:ℂ).re = 2 by norm_num,
    show ((1/2:ℂ)).re = 1/2 by norm_num,show ((1/2:ℂ)).im = 0 by norm_num,
    show (2:ℂ).im = 0 by norm_num,sub_zero]
  ring

theorem rootExplicit_norm₁₁ (X A : ℂ) (t : ℝ) (z : ℂ)
    (hd : (t:ℂ)*z+I ≠ 0) :
    ‖rootExplicitComplex X A t z-X‖ =
      ‖A-X‖*(‖(t:ℂ)*z+I-2*I*z‖/‖(t:ℂ)*z+I‖) := by
  have he : rootExplicitComplex X A t z-X =
      (A-X)*(((t:ℂ)*z+I-2*I*z)/((t:ℂ)*z+I)) := by
    -- Treat the denominator as an arbitrary nonzero complex number.
    -- Clear exactly one denominator, without normalizing its expression.
    have hcancel (d : ℂ) (hd0 : d ≠ 0) :
        A-2*I*(A-X)*z/d-X = (A-X)*((d-2*I*z)/d) := by
      calc
        _ = ((A-X)*(d-2*I*z))/d := by
          apply (eq_div_iff hd0).mpr
          simp only [sub_mul, div_mul_cancel₀ _ hd0] <;> ring
        _ = _ := mul_div_assoc _ _ _
    rw [rootExplicit_eq_sub hd]
    exact hcancel _ hd
  rw [he,norm_mul,norm_div]

theorem rootExplicit_sphere₁₁ {X A : ℂ} (t : ℝ) {z : ℂ}
    (hz : z ∈ sphere (1/2:ℂ) (1/2)) :
    rootExplicitComplex X A t z ∈ sphere X ‖A-X‖ := by
  have hd := rootExplicit_den_ne t (mem_closedBall.mpr (mem_sphere.mp hz).le)
  have hn : ‖z-(1/2:ℂ)‖ = 1/2 := by simpa only [dist_eq_norm] using mem_sphere.mp hz
  have hp := rootExplicit_power₁₁ X A t z hd
  rw [hn] at hp
  have he : ‖(t:ℂ)*z+I-2*I*z‖ = ‖(t:ℂ)*z+I‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith only [hp]
  rw [mem_sphere,dist_eq_norm,rootExplicit_norm₁₁ X A t z hd,he,div_self (norm_ne_zero_iff.mpr hd),mul_one]

/-- Surjectivity on the open support disk, with the actual t from R3/R10. -/
theorem rootExplicit_disk_preimage₁₁ {X A w : ℂ} (hAX : A ≠ X) (t : ℝ)
    (hw : w ∈ ball X ‖A-X‖) :
    ∃ z ∈ ball (1/2:ℂ) (1/2), rootExplicitComplex X A t z = w := by
  have hwA : w ≠ A := by
    intro he
    rw [he,mem_ball,dist_eq_norm] at hw
    exact (lt_irrefl _ hw)
  let v := bishopMobius X A w
  have hv : 0 < v.im := (bishopMobius_im_pos_iff hwA).mpr (by simpa only [mem_ball,dist_eq_norm] using hw)
  let d := v+I-(t:ℂ)
  have hd : d ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp only [d,Complex.sub_im,Complex.add_im,Complex.I_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at hi
    linarith
  have hvi : v+I ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp only [Complex.add_im,Complex.I_im,Complex.zero_im] at hi
    linarith
  let z := I/d
  have hzden : (t:ℂ)*z+I = I*(v+I)/d := by
    dsimp only [z]
    field_simp [hd] <;> dsimp [d] <;> ring
  have hzden' : (t:ℂ)*z+I ≠ 0 := by
    rw [hzden]
    exact div_ne_zero (mul_ne_zero Complex.I_ne_zero hvi) hd
  have he : rootExplicitComplex X A t z = w := by
    rw [rootExplicit_eq_sub hzden',hzden]
    calc
      _ = bishopMobiusInverse X A v := by
        dsimp only [z,bishopMobiusInverse]
        field_simp [hd,hvi,Complex.I_ne_zero] <;> ring
      _ = w := bishopMobiusInverse_bishopMobius hAX hwA
  have hn := rootExplicit_norm₁₁ X A t z hzden'
  rw [he] at hn
  have hR : 0 < ‖A-X‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAX)
  have hratio : ‖(t:ℂ)*z+I-2*I*z‖/‖(t:ℂ)*z+I‖ < 1 := by
    apply (mul_lt_mul_iff_of_pos_left hR).mp
    rw [← hn,mul_one]
    simpa only [dist_eq_norm] using mem_ball.mp hw
  have hlt := (div_lt_one (norm_pos_iff.mpr hzden')).mp hratio
  have hsq := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hlt
  have hp := rootExplicit_power₁₁ X A t z hzden'
  have hzsq : ‖z-(1/2:ℂ)‖^2 < (1/2:ℝ)^2 := by nlinarith only [hp,hsq]
  exact ⟨z,by rw [mem_ball,dist_eq_norm]; exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hzsq,he⟩

theorem rootExplicit_injOn₁₁ {X A : ℂ} (hAX : A ≠ X) (t : ℝ) :
    InjOn (rootExplicitComplex X A t) (closedBall (1/2:ℂ) (1/2)) := by
  intro z hz w hw he
  have hd := rootExplicit_den_ne t hz
  have hd' := rootExplicit_den_ne t hw
  simp only [rootExplicitComplex] at he
  have h := (div_eq_div_iff hd hd').mp he
  have heq : (2*(A-X))*(z-w)=0 := by
    linear_combination h + 2*(A-X)*(z-w)*(Complex.I_sq : I^2 = -1)
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hAX)))

/-- Fixed real part, strict between the tips: the lens is exactly the
interval between its two reference circular cap graphs. -/
theorem rootLens_vertical_mem₁₁ {c u v : ℝ} (hc : 0 < c) (hu : u ∈ Ioo (0:ℝ) 1) :
    e (⟨u,v⟩:ℂ) ∈ rootLens c ↔ |v| < circularCapHeight c u := by
  have hp : 0 < circularCapHeight c u := by
    unfold circularCapHeight
    have hpos := mul_pos hu.1 (sub_pos.mpr hu.2)
    nlinarith [Real.sq_sqrt (show 0 ≤ c^2+u*(1-u) by positivity),Real.sqrt_nonneg (c^2+u*(1-u))]
  constructor
  · rintro ⟨s,hs,a,ha,he⟩
    change e (⟨s,-circularCapHeight c s+a*(circularCapHeight c s- -circularCapHeight c s)⟩:ℂ) = e (⟨u,v⟩:ℂ) at he
    have h := e.injective he
    have hsu : s=u := congrArg Complex.re h
    have hv : -circularCapHeight c s+a*(circularCapHeight c s- -circularCapHeight c s) = v := congrArg Complex.im h
    rw [hsu] at hv
    exact abs_lt.mpr ⟨by nlinarith [mul_pos ha.1 hp],by nlinarith [mul_pos (sub_pos.mpr ha.2) hp]⟩
  · intro hv
    have h := abs_lt.mp hv
    let a := (v+circularCapHeight c u)/(2*circularCapHeight c u)
    have hd : 0 < 2*circularCapHeight c u := by positivity
    refine ⟨u,hu,a,⟨div_pos (by linarith [h.1]) hd,?_⟩,?_⟩
    · dsimp only [a]
      exact (div_lt_one hd).mpr (by linarith [h.2])
    · apply congrArg e
      refine Complex.ext ?_ ?_
      · rfl
      · change -circularCapHeight c u+a*(circularCapHeight c u- -circularCapHeight c u) = v
        dsimp only [a]
        field_simp [hp.ne'] <;> ring

/-- A vertical segment in the reference closed disk, wholly outside both
root arcs, with a free-circle endpoint. The sign is chosen by the input. -/
theorem rootReference_outer_bridge₁₁ {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : z ∈ ball (1/2:ℂ) (1/2)) (hL : e z ∉ rootLens c)
    (hcut : ∀ u : Bool, e z ∉ cutInterior (rootLensArc c u)) :
    ∃ E : Set ℂ, IsPreconnected E ∧ z ∈ E ∧ E ⊆ closedBall (1/2:ℂ) (1/2) ∧
      (∀ w ∈ E, w.re ∈ Ioo (0:ℝ) 1 ∧ circularCapHeight c w.re < |w.im|) ∧
      ∃ p ∈ E, p ∈ sphere (1/2:ℂ) (1/2) := by
  let u := z.re
  let v := z.im
  have hn : ‖z-(1/2:ℂ)‖ < 1/2 := by simpa only [mem_ball,dist_eq_norm] using hz
  have hsq := (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mpr hn
  rw [Complex.sq_norm,Complex.normSq_apply] at hsq
  simp only [Complex.sub_re,Complex.sub_im,show ((1/2:ℂ)).re = 1/2 by norm_num,
    show ((1/2:ℂ)).im = 0 by norm_num,sub_zero] at hsq
  have hu : u ∈ Ioo (0:ℝ) 1 := by
    change 0 < z.re ∧ z.re < 1
    constructor <;> nlinarith [sq_nonneg z.im,sq_nonneg z.re,sq_nonneg (z.re-1)]
  let H := circularCapHeight c u
  have hH : 0 < H := by
    dsimp [H,circularCapHeight]
    have hpos := mul_pos hu.1 (sub_pos.mpr hu.2)
    nlinarith [Real.sq_sqrt (show 0 ≤ c^2+u*(1-u) by positivity),Real.sqrt_nonneg (c^2+u*(1-u))]
  have hv : H ≤ |v| := le_of_not_gt (fun h => hL ((rootLens_vertical_mem₁₁ hc hu).mpr h))
  have hv' : H < |v| := by
    refine lt_of_le_of_ne hv ?_
    intro he
    by_cases hv0 : 0 ≤ v
    · rw [abs_of_nonneg hv0] at he
      apply hcut true
      refine ⟨u,hu,?_⟩
      change e (⟨u,H⟩:ℂ) = e z
      apply congrArg e
      exact Complex.ext (show u = z.re from rfl) (show H = z.im from he)
    · rw [abs_of_neg (lt_of_not_ge hv0)] at he
      apply hcut false
      refine ⟨u,hu,?_⟩
      change e (⟨u,-H⟩:ℂ) = e z
      apply congrArg e
      refine Complex.ext ?_ ?_
      · rfl
      · change -H = v
        linarith only [he]
  let r := Real.sqrt (u*(1-u))
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos hu.1 (sub_pos.mpr hu.2))
  have hrsq : r^2 = u*(1-u) := Real.sq_sqrt (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le))
  have hvsq : v^2 < r^2 := by dsimp only [v,u] at hrsq ⊢; nlinarith only [hsq,hrsq]
  have hvr : |v| < r := (sq_lt_sq₀ (abs_nonneg _) hr.le).mp (by simpa only [sq_abs] using hvsq)
  let k : ℝ := if 0 ≤ v then 1 else -1
  have hk : |k| = 1 := by by_cases h : 0 ≤ v <;> simp [k,h]
  have hkv : k*|v|=v := by
    by_cases h : 0 ≤ v
    · simp [k,h,abs_of_nonneg h]
    · simp [k,h,abs_of_neg (lt_of_not_ge h)]
  let f (s : ℝ) : ℂ := ⟨u,k*s⟩
  let E := f '' Icc |v| r
  have hf : Continuous f := by
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk (continuous_const.mul continuous_id))
  have hfa (s : ℝ) (hs : s ∈ Icc |v| r) : |(f s).im| = s := by
    change |k*s|=s
    rw [abs_mul,hk,one_mul,abs_of_nonneg ((abs_nonneg _).trans hs.1)]
  have hnorm (s : ℝ) : ‖f s-(1/2:ℂ)‖^2 = (u-1/2)^2+(k*s)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [f,Complex.sub_re,Complex.sub_im,show ((1/2:ℂ)).re = 1/2 by norm_num,
      show ((1/2:ℂ)).im = 0 by norm_num,sub_zero]
    ring
  have hfz : f |v| = z := by
    refine Complex.ext ?_ ?_
    · rfl
    · exact hkv
  refine ⟨E,isPreconnected_Icc.image f hf.continuousOn,⟨|v|,⟨le_rfl,hvr.le⟩,hfz⟩,?_,?_,f r,⟨r,⟨hvr.le,le_rfl⟩,rfl⟩,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    rw [mem_closedBall,dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
    rw [hnorm]
    have hksq : (k*s)^2 = s^2 := by
      calc (k*s)^2 = |k*s|^2 := (sq_abs _).symm
        _ = s^2 := congrArg (fun x : ℝ => x^2) (hfa s hs)
    have hss := (sq_le_sq₀ ((abs_nonneg v).trans hs.1) hr.le).mpr hs.2
    rw [hksq]
    nlinarith only [hss,hrsq]
  · rintro _ ⟨s,hs,rfl⟩
    refine ⟨hu,?_⟩
    change H < |(f s).im|
    rw [hfa s hs]
    exact hv'.trans_le hs.1
  · rw [mem_sphere,dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
    rw [hnorm]
    have hksq : (k*r)^2 = r^2 := by
      calc (k*r)^2 = |k*r|^2 := (sq_abs _).symm
        _ = r^2 := congrArg (fun x : ℝ => x^2) (hfa r ⟨hvr.le,le_rfl⟩)
    rw [hksq]
    nlinarith only [hrsq]

end
end Mo510489
