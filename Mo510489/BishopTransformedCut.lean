import Mo510489.BishopBentCrosscuts

/-! # The supporting circle or segment of a cut in a second Bishop chart -/

namespace Mo510489

open Set Metric Complex
open OMA.S_mo_510489
open scoped ComplexConjugate

noncomputable section

private theorem sphere_or_segment_of_inverted_circle {u g : ℝ → ℂ} {A p G L : ℂ} {r : ℝ}
    (hr : 0 < r) (hL : L ≠ 0) (hc : ContinuousOn g interval) (hi : InjOn g interval)
    (hu : MapsTo u interval (sphere A r)) (hmiss : ∀ t ∈ interval, u t ≠ p)
    (hformula : ∀ t ∈ interval, g t = G+L/(u t-p)) :
    (∃ c : ℂ, ∃ R > 0, MapsTo g interval (sphere c R)) ∨
      MapsTo g interval (segment ℝ (g 0) (g 1)) := by
  let B := A-p
  let Δ := ‖B‖^2-r^2
  have hB {t : ℝ} (ht : t ∈ interval) : ‖(u t-p)-B‖ = r := by
    rw [show (u t-p)-B = u t-A by dsimp [B]; abel,← dist_eq_norm]
    exact mem_sphere.mp (hu ht)
  by_cases hz : Δ = 0
  · right
    have he : ‖B‖^2 = r^2 := sub_eq_zero.mp hz
    have hn : B ≠ 0 := by
      rintro h
      rw [h,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
      exact (sq_pos_of_pos hr).ne' he.symm
    apply mapsTo_segment_of_constant_re (k := B/L) (c := (B/L*G).re+1/2) (div_ne_zero hn hL) hc hi
    intro t ht
    have hne := sub_ne_zero.mpr (hmiss t ht)
    have hhalf := re_div_eq_half_of_circle_through_zero hne (by rw [hB ht,he])
    rw [hformula t ht,show B/L*(G+L/(u t-p)) = B/L*G+B/(u t-p) by field_simp [hL,hne],
      Complex.add_re,hhalf]
  · left
    refine ⟨G+L*(conj B/(Δ : ℂ)),‖L‖*(r/|Δ|),
      mul_pos (norm_pos_iff.mpr hL) (div_pos hr (abs_pos.mpr hz)),?_⟩
    intro t ht
    have hn := norm_inv_sub_circleCenter hr.le (sub_ne_zero.mpr (hmiss t ht)) (hB ht) hz
    rw [mem_sphere,dist_eq_norm,hformula t ht,
      show G+L/(u t-p)-(G+L*(conj B/(Δ : ℂ))) = L*((u t-p)⁻¹-conj B/(Δ : ℂ)) by
        rw [div_eq_mul_inv L]; ring,norm_mul,hn]

/-- A child's actual normalized bent cut lies on a Euclidean circle or on
the segment between its endpoints when viewed in any ancestor chart whose
pole misses the cut. The supporting circle is allowed to pass through that
pole; that case produces the segment alternative. -/
theorem bentCut_in_ancestor_chart_mapsTo_sphere_or_segment {x q X Q : ℂ} {a b α : ℝ}
    (hq : q ≠ x) (hQ : Q ≠ X) (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi/2) :
    let u := halfPlaneBentArc a b α
    let z := fun t => bishopMobiusInverse x q (u t)
    let g := fun t => bishopMobius X Q (z t)
    (∀ t ∈ interval, z t ≠ Q) →
    (∃ c : ℂ, ∃ R > 0, MapsTo g interval (sphere c R)) ∨
      MapsTo g interval (segment ℝ (g 0) (g 1)) := by
  intro u z g hmiss
  let K := 2*I*(Q-X)
  let C := 2*I*(q-x)
  let A := halfPlaneArcCenter a b α
  let r := arcRadius a b α
  have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (sub_ne_zero.mpr hq)
  have hK : K ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (sub_ne_zero.mpr hQ)
  have hr := arcRadius_pos hab hα hαπ
  have hus : MapsTo u interval (sphere A r) := fun t _ => halfPlaneBentArc_mem_sphere a b α t hr.le
  obtain ⟨hzc,hzi⟩ := inverse_halfPlaneBentArc_regular hq hab hα hαπ
  have hgc : ContinuousOn g interval := fun t ht =>
    ContinuousAt.comp_continuousWithinAt (f := z) (hasDerivAt_bishopMobius (x := X) (hmiss t ht)).continuousAt
      (hzc t ht)
  have hgi : InjOn g interval := by
    intro t ht s hs he
    have hh := congrArg (bishopMobiusInverse X Q) he
    change bishopMobiusInverse X Q (bishopMobius X Q (z t)) = bishopMobiusInverse X Q (bishopMobius X Q (z s)) at hh
    rw [bishopMobiusInverse_bishopMobius hQ (hmiss t ht),bishopMobiusInverse_bishopMobius hQ (hmiss s hs)] at hh
    exact hzi ht hs hh
  have hden (t : ℝ) (ht : t ∈ interval) : u t+I ≠ 0 := by
    intro he
    have hh := halfPlaneBentArc_im_nonneg hab hα hαπ ht
    change 0 ≤ (u t).im at hh
    rw [eq_neg_of_add_eq_zero_left he] at hh
    norm_num at hh
  have hbase (t : ℝ) (ht : t ∈ interval) : g t = -I-K/(q-C/(u t+I)-Q) := by
    change bishopMobius X Q (z t) = _
    rw [bishopMobius_eq_inv (hmiss t ht),div_eq_mul_inv K]
    rfl
  by_cases heq : q = Q
  · let k := K/C
    have hk : k ≠ 0 := div_ne_zero hK hC
    have hform (t : ℝ) (ht : t ∈ interval) : g t = -I+k*(u t+I) := by
      rw [hbase t ht,← heq]
      change -I-K/(q-C/(u t+I)-q) = -I+K/C*(u t+I)
      rw [show q-C/(u t+I)-q = -(C/(u t+I)) by abel]
      field_simp [hden t ht,hC]
      ring
    left
    refine ⟨-I+k*(A+I),‖k‖*r,mul_pos (norm_pos_iff.mpr hk) hr,?_⟩
    intro t ht
    have hu : ‖u t-A‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp (hus ht)
    rw [mem_sphere,dist_eq_norm,hform t ht,show -I+k*(u t+I)-(-I+k*(A+I)) = k*(u t-A) by ring,
      norm_mul,hu]
  · let d := q-Q
    let p := C/d-I
    let G := -I-K/d
    let L := -K*C/d^2
    have hd : d ≠ 0 := sub_ne_zero.mpr heq
    have hL : L ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hK) hC) (pow_ne_zero _ hd)
    have hdiff (t : ℝ) (ht : t ∈ interval) : d*(u t+I)-C ≠ 0 := by
      intro he
      apply hmiss t ht
      change q-C/(u t+I) = Q
      field_simp [hden t ht]
      dsimp only [d] at he
      linear_combination he
    have hup (t : ℝ) (ht : t ∈ interval) : u t ≠ p := by
      intro he; apply hdiff t ht
      rw [he]
      dsimp only [p]
      field_simp [hd]
      ring
    apply sphere_or_segment_of_inverted_circle (G := G) hr hL hgc hgi hus hup
    intro t ht
    rw [hbase t ht]
    have he : q-C/(u t+I)-Q = (d*(u t+I)-C)/(u t+I) := by
      dsimp only [d]; field_simp [hden t ht]; ring
    have he' : u t-p = (d*(u t+I)-C)/d := by dsimp only [p]; field_simp [hd]; ring
    rw [he,he']
    dsimp only [G,L]
    field_simp [hd,hdiff t ht,hden t ht]
    ring

/-- If a visible circle has a point below the real axis on its upper
semicircle with radial horizontal component smaller than r sin α, both
real intercepts exist and its angle there is strictly less than α. -/
theorem exists_smaller_crossing_angle_of_upper_contact {C z w : ℂ} {r α : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hz : z ∈ sphere C r) (hw : w ∈ sphere C r) (hvisible : 0 < w.im)
    (hbelow : z.im ≤ 0) (hupper : C.im ≤ z.im)
    (hslope : |(z-C).re| < r*Real.sin α) :
    ∃ a b β : ℝ, a < b ∧ 0 < β ∧ β < α ∧ halfPlaneArcCenter a b β = C ∧ arcRadius a b β = r := by
  have hz' : ‖z-C‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp hz
  have hw' : ‖w-C‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp hw
  have hcos := Real.cos_pos_of_mem_Ioo (show α ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],hαπ⟩)
  have hle := (le_abs_self (w-C).im).trans ((Complex.abs_im_le_norm (w-C)).trans_eq hw')
  rw [Complex.sub_im] at hle
  have hsin := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hs2 := (sq_lt_sq₀ (abs_nonneg (z-C).re) (mul_pos hr hsin).le).mpr hslope
  rw [sq_abs,mul_pow] at hs2
  have hn : (z-C).re^2+(z-C).im^2 = r^2 := by
    rw [pow_two,pow_two,← normSq_apply,← Complex.sq_norm,hz']
  have htrig := Real.sin_sq_add_cos_sq α
  have htrig' : r^2*Real.sin α^2+r^2*Real.cos α^2 = r^2 := by
    linear_combination r^2*htrig
  have hv : r*Real.cos α < z.im-C.im := by
    apply (sq_lt_sq₀ (mul_pos hr hcos).le (sub_nonneg.mpr hupper)).mp
    rw [mul_pow]; rw [Complex.sub_im] at hn
    linarith
  let u := -C.im/r
  have hcu : Real.cos α < u := (lt_div_iff₀ hr).mpr (by linarith [mul_comm r (Real.cos α)])
  have hu : u < 1 := (div_lt_iff₀ hr).mpr (by linarith)
  let β := Real.arccos u
  have hβ : 0 < β := Real.arccos_pos.mpr hu
  have hβα : β < α := by
    have h := Real.arccos_lt_arccos (Real.neg_one_le_cos α) hcu hu.le
    rwa [Real.arccos_cos hα.le (by linarith [Real.pi_pos])] at h
  have hβcos : Real.cos β = u := Real.cos_arccos ((Real.neg_one_le_cos α).trans hcu.le) hu.le
  have hβsin := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [Real.pi_pos])
  let a := C.re-r*Real.sin β
  let b := C.re+r*Real.sin β
  have hrad : arcRadius a b β = r := by dsimp [arcRadius,a,b]; field_simp [hβsin.ne']; ring
  refine ⟨a,b,β,by dsimp [a,b]; linarith [mul_pos hr hβsin],hβ,hβα,?_,hrad⟩
  apply Complex.ext
  · change (a+b)/2 = C.re
    dsimp [a,b]; ring
  · change -(arcRadius a b β*Real.cos β) = C.im
    rw [hrad,hβcos]
    dsimp [u]; field_simp [hr.ne']

/-- At a point of a differentiable circular arc, including either
endpoint, the absolute sine of the tangent is the horizontal component
of the unit radius. This applies directly to the normalized child cut. -/
theorem circular_tangent_sine_eq {g : ℝ → ℂ} {C v : ℂ} {r t : ℝ}
    (hr : 0 < r) (hv : v ≠ 0) (hs : MapsTo g interval (sphere C r))
    (ht : t ∈ interval) (hd : HasDerivAt g v t) :
    |v.im|/‖v‖ = |(g t-C).re|/r := by
  let p := g t-C
  let H := fun s : ℝ => (g s-C).re^2+(g s-C).im^2
  have he (s : ℝ) (hs' : s ∈ interval) : H s = r^2 := by
    change (g s-C).re^2+(g s-C).im^2 = r^2
    rw [pow_two,pow_two,← Complex.normSq_apply,← Complex.sq_norm,← dist_eq_norm,mem_sphere.mp (hs hs')]
  have hre : HasDerivAt (fun s => (g s-C).re) v.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd.sub_const C)
  have him : HasDerivAt (fun s => (g s-C).im) v.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd.sub_const C)
  have hD : HasDerivAt H (2*(p.re*v.re+p.im*v.im)) t := by
    convert! (hre.pow 2).add (him.pow 2) using 1
    dsimp [p]; ring
  have h₀ : HasDerivWithinAt H 0 interval t :=
    (hasDerivWithinAt_const t interval (r^2)).congr_of_mem he ht
  have horth := (hD.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)).symm.trans
    (h₀.derivWithin (uniqueDiffOn_Icc_zero_one t ht))
  have hor : p.re*v.re+p.im*v.im = 0 := by linarith only [horth]
  have hnorm : p.re^2+p.im^2 = r^2 := he t ht
  have hvnorm : ‖v‖^2 = v.re^2+v.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  apply (div_eq_div_iff (norm_ne_zero_iff.mpr hv) hr.ne').mpr
  apply (sq_eq_sq₀ (mul_nonneg (abs_nonneg _) hr.le) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,mul_pow,sq_abs,sq_abs,← hnorm,hvnorm]
  change v.im^2*(p.re^2+p.im^2) = p.re^2*(v.re^2+v.im^2)
  linear_combination (p.im*v.im-p.re*v.re)*hor

/-- The segment alternative never enters the upper half-plane if both
endpoints belong to the closed lower half-plane. -/
theorem im_nonpos_of_mapsTo_segment {g : ℝ → ℂ} (h₀ : (g 0).im ≤ 0) (h₁ : (g 1).im ≤ 0)
    (hs : MapsTo g interval (segment ℝ (g 0) (g 1))) :
    ∀ t ∈ interval, (g t).im ≤ 0 := by
  have hconv : Convex ℝ {z : ℂ | z.im ≤ 0} := convex_halfSpace_le Complex.imCLM.toLinearMap.isLinear 0
  exact fun _ ht => hconv.segment_subset h₀ h₁ (hs ht)

end

end Mo510489
