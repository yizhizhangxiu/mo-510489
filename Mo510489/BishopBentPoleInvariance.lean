import Mo510489.BishopAntichainCuts

/-! # The bent arc is independent of the incoming-gap pole -/

namespace Mo510489

open Set Metric Complex
open OMA.S_mo_510489

noncomputable section

/-- Real linear equation of the ray through angle α. Positivity of the
imaginary part distinguishes that ray from its negative. -/
private def tangentLine (α : ℝ) (u : ℂ) : Prop :=
  Real.cos α * u.im = Real.sin α * u.re

private def endpointRatio (a b w : ℂ) : ℂ := (w-a)/(b-w)

private theorem tangentLine_ratio_iff {a b α : ℝ} {w : ℂ} (hw : w ≠ (b : ℂ)) :
    tangentLine α (endpointRatio a b w) ↔
      Real.sin α * ((w.re-a)*(b-w.re)-w.im^2) = Real.cos α * (b-a)*w.im := by
  have hd : Complex.normSq ((b : ℂ)-w) ≠ 0 :=
    by rw [Complex.normSq_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw.symm))
  unfold tangentLine endpointRatio
  rw [Complex.div_re,Complex.div_im]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
    zero_sub]
  field_simp [hd]
  constructor <;> intro h <;> linarith only [h]

private theorem bentArc_equation {a b α : ℝ} (_hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi/2) (t : ℝ) :
    let w := halfPlaneBentArc a b α t
    Real.sin α * ((w.re-a)*(b-w.re)-w.im^2) = Real.cos α*(b-a)*w.im := by
  intro w
  let r := arcRadius a b α
  let u := α*(2*t-1)
  have hscale : 2*r*Real.sin α = b-a := by
    dsimp [r,arcRadius]
    field_simp [(Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])).ne']
  have hre : w.re = (a+b)/2+r*Real.sin u := rfl
  have him : w.im = r*(Real.cos u - Real.cos α) := rfl
  rw [hre,him]
  have hl : (a+b)/2 + r*Real.sin u - a = r*(Real.sin α+Real.sin u) := by linarith
  have hu : b-((a+b)/2 + r*Real.sin u) = r*(Real.sin α-Real.sin u) := by linarith
  rw [hl,hu,← hscale]
  have htrig : (Real.sin α+Real.sin u)*(Real.sin α-Real.sin u) -
      (Real.cos u-Real.cos α)^2 = 2*Real.cos α*(Real.cos u-Real.cos α) := by
    nlinarith only [Real.sin_sq_add_cos_sq α,Real.sin_sq_add_cos_sq u]
  linear_combination r^2 * Real.sin α * htrig

/-- The upper-half-plane circular arc is exactly the locus where the
endpoint ratio has angle α. In particular only the interior image is used. -/
theorem mem_halfPlaneBentArc_image_iff {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi/2) {w : ℂ} :
    w ∈ halfPlaneBentArc a b α '' Ioo (0 : ℝ) 1 ↔
      0 < w.im ∧ Real.cos α * ((w-(a:ℂ))/((b:ℂ)-w)).im =
        Real.sin α * ((w-(a:ℂ))/((b:ℂ)-w)).re := by
  have hn {z : ℂ} (hz : 0 < z.im) : z ≠ (b : ℂ) := by
    intro h
    rw [h,Complex.ofReal_im] at hz
    exact hz.false
  constructor
  · rintro ⟨t,ht,rfl⟩
    have him := halfPlaneBentArc_im_pos hab hα hαπ ht
    exact ⟨him,(tangentLine_ratio_iff (hn him)).mpr (bentArc_equation hab hα hαπ t)⟩
  rintro ⟨him,hline⟩
  have hw := (tangentLine_ratio_iff (hn him)).mp hline
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (show α ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],hαπ⟩)
  have hpos : 0 < (w.re-a)*(b-w.re) := by
    have h₁ : 0 < Real.cos α*(b-a)*w.im := by positivity
    have h₂ := pos_of_mul_pos_right (hw ▸ h₁) hs.le
    nlinarith only [h₂,sq_nonneg w.im]
  have hreal : a < w.re ∧ w.re < b := by
    rcases mul_pos_iff.mp hpos with h|h
    · exact ⟨by linarith [h.1],by linarith [h.2]⟩
    · linarith [h.1,h.2]
  obtain ⟨hl,hu⟩ := halfPlaneBentArc_start_end (a := a) (b := b) hα hαπ
  let f := halfPlaneBentArc a b α
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one
    (Complex.continuous_re.comp (halfPlaneBentArc_continuous a b α)).continuousOn
    (show w.re ∈ Icc (f 0).re (f 1).re by simpa [f,hl,hu] using And.intro hreal.1.le hreal.2.le)
  have ht' : t ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact lt_of_le_of_ne ht.1 (fun h => hreal.1.ne (by simpa [← h,hl] using he))
    · exact lt_of_le_of_ne ht.2 (fun h => hreal.2.ne' (by simpa [h,hu] using he))
  have htI := halfPlaneBentArc_im_pos hab hα hαπ ht'
  have hte := bentArc_equation hab hα hαπ t
  change (f t).re = w.re at he
  change Real.sin α * (((f t).re-a)*(b-(f t).re)-(f t).im^2) = _ at hte
  rw [he] at hte
  refine ⟨t,ht',Complex.ext he ?_⟩
  have hfac : ((f t).im-w.im)*(Real.sin α*((f t).im+w.im)+Real.cos α*(b-a)) = 0 := by
    linear_combination hw - hte
  have hsum : 0 < (f t).im + w.im := add_pos htI him
  have hnon : 0 < Real.sin α*((f t).im+w.im)+Real.cos α*(b-a) := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hnon.ne')

/-- The upper part of the supporting circle consists of exactly the
interior of the model arc, and its only real points are the two endpoints. -/
theorem halfPlaneArcCircle_real_or_visible {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi/2) {w : ℂ}
    (hw : w ∈ sphere (halfPlaneArcCenter a b α) (arcRadius a b α)) :
    (w.im = 0 → w.re ∈ ({a,b} : Set ℝ)) ∧
      (0 < w.im → w ∈ halfPlaneBentArc a b α '' Ioo (0 : ℝ) 1) := by
  let r := arcRadius a b α
  have hcov := mem_sphere.mp hw
  rw [dist_eq_norm] at hcov
  have hsq := congrArg (fun z : ℝ => z^2) hcov
  change ‖w-halfPlaneArcCenter a b α‖^2 = r^2 at hsq
  rw [Complex.sq_norm,Complex.normSq_apply] at hsq
  change (w.re-(a+b)/2)*(w.re-(a+b)/2) +
    (w.im-(-(r*Real.cos α)))*(w.im-(-(r*Real.cos α))) = r^2 at hsq
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hscale : 2*r*Real.sin α = b-a := by dsimp [r,arcRadius]; field_simp [hs.ne']
  have hid : (w.re-a)*(b-w.re)-w.im^2 = 2*r*Real.cos α*w.im := by
    have hh := congrArg (fun z : ℝ => z^2) hscale
    have hsc := congrArg (fun z : ℝ => r^2*z) (Real.sin_sq_add_cos_sq α)
    nlinarith only [hsq,hh,hsc]
  constructor
  · intro h
    rw [h] at hid
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,mul_zero] at hid
    exact (mul_eq_zero.mp hid).elim (fun he => Or.inl (sub_eq_zero.mp he))
      (fun he => Or.inr (sub_eq_zero.mp he).symm)
  · intro h
    have hn : w ≠ (b : ℂ) := fun he => h.ne' (by rw [he,Complex.ofReal_im])
    apply (mem_halfPlaneBentArc_image_iff hab hα hαπ).mpr
    refine ⟨h,(tangentLine_ratio_iff hn).mpr ?_⟩
    rw [hid,← hscale]
    ring

private theorem bishop_endpointRatio {x q A B z : ℂ} (hq : q ≠ x)
    (ha : A ≠ q) (hb : B ≠ q) (hz : z ≠ q) (hB : B ≠ z) :
    endpointRatio (bishopMobius x q A) (bishopMobius x q B) (bishopMobius x q z) =
      endpointRatio A B z * ((B-q)/(A-q)) := by
  have hsub {s t : ℂ} (hs : s ≠ q) (ht : t ≠ q) :
      bishopMobius x q s - bishopMobius x q t =
        (2*I*(q-x))*(s-t)/((s-q)*(t-q)) := by
    rw [bishopMobius_eq_inv hs,bishopMobius_eq_inv ht]
    field_simp [sub_ne_zero.mpr hs,sub_ne_zero.mpr ht]
    ring
  rw [endpointRatio,hsub hz ha,hsub hb hz,endpointRatio]
  field_simp [I_ne_zero,sub_ne_zero.mpr hq,sub_ne_zero.mpr ha,sub_ne_zero.mpr hb,
    sub_ne_zero.mpr hz,sub_ne_zero.mpr hB]

private theorem ratio_change_pole {x q s A B z : ℂ} (hq : q ≠ x) (hs : s ≠ x)
    (hqs : q ≠ s) (ha : A ≠ q) (hb : B ≠ q) (ha' : A ≠ s) (hb' : B ≠ s)
    (hz : z ≠ q) (hz' : z ≠ s) (hB : B ≠ z) :
    let T (p u : ℂ) := endpointRatio (bishopMobius x p A) (bishopMobius x p B) (bishopMobius x p u)
    T s z = -(T s q) * T q z := by
  dsimp only
  rw [bishop_endpointRatio hs ha' hb' hz' hB,bishop_endpointRatio hs ha' hb' hqs hb,
    bishop_endpointRatio hq ha hb hz hB]
  unfold endpointRatio
  field_simp [sub_ne_zero.mpr hB,sub_ne_zero.mpr ha',sub_ne_zero.mpr ha,sub_ne_zero.mpr hb]
  ring

private theorem cutInterior_bent_subset_change_pole {x q s A B : ℂ} {a b c d α : ℝ}
    (hq : q ≠ x) (hs : s ≠ x) (hcircle : ‖s-x‖ = ‖q-x‖)
    (ha : A ≠ q) (hb : B ≠ q) (ha' : A ≠ s) (hb' : B ≠ s)
    (hA : bishopMobius x q A = a) (hB : bishopMobius x q B = b)
    (hA' : bishopMobius x s A = c) (hB' : bishopMobius x s B = d)
    (hab : a < b) (hcd : c < d) (hα : 0 < α) (hαπ : α < Real.pi/2) :
    cutInterior (planeBentCrosscut x q a b α) ⊆ cutInterior (planeBentCrosscut x s c d α) := by
  by_cases hqs : q = s
  · subst s
    have he := Complex.ofReal_injective (hA.symm.trans hA')
    have he' := Complex.ofReal_injective (hB.symm.trans hB')
    subst c; subst d
    exact Subset.rfl
  rintro _ ⟨t,ht,rfl⟩
  let u := halfPlaneBentArc a b α t
  let z := bishopMobiusInverse x q u
  have hu := halfPlaneBentArc_im_pos hab hα hαπ ht
  have hreg : u ≠ -I := by intro he; change 0 < u.im at hu; rw [he] at hu; norm_num at hu
  have hzq : z ≠ q := bishopMobiusInverse_ne_pole hq hreg
  have hqz : bishopMobius x q z = u := bishopMobius_bishopMobiusInverse hq hreg
  have hint : ‖z-x‖ < ‖q-x‖ := (bishopMobius_im_pos_iff hzq).mp (hqz ▸ hu)
  have hzs : z ≠ s := fun h => (h ▸ hint).ne hcircle
  have hBz : B ≠ z := by
    intro he
    have him := congrArg Complex.im (hB.symm.trans (he ▸ hqz))
    exact hu.ne' (by simpa using him.symm)
  let v := bishopMobius x s z
  have hv : 0 < v.im := (bishopMobius_im_pos_iff hzs).mpr (hcircle.symm ▸ hint)
  have hline := ((mem_halfPlaneBentArc_image_iff hab hα hαπ).mp (mem_image_of_mem _ ht)).2
  change tangentLine α (endpointRatio a b u) at hline
  have htrans := ratio_change_pole hq hs hqs ha hb ha' hb' hzq hzs hBz
  dsimp only at htrans
  rw [hA,hB,hA',hB',hqz] at htrans
  let k := endpointRatio (c : ℂ) (d : ℂ) (bishopMobius x s q)
  have hk : k.im = 0 := by
    have hqr : (bishopMobius x s q).im = 0 := (bishopMobius_im_eq_zero_iff hqs).mpr hcircle.symm
    simp [k,endpointRatio,Complex.div_im,hqr]
  have hvl : tangentLine α (endpointRatio c d v) := by
    change endpointRatio c d v = -k * endpointRatio a b u at htrans
    rw [htrans]
    unfold tangentLine at hline ⊢
    simp only [Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.mul_re,hk,neg_zero,
      zero_mul,sub_zero,add_zero]
    linear_combination -k.re * hline
  obtain ⟨r,hr,her⟩ := (mem_halfPlaneBentArc_image_iff hcd hα hαπ).mpr ⟨hv,hvl⟩
  refine ⟨r,hr,?_⟩
  change Complex.orthonormalBasisOneI.repr (bishopMobiusInverse x s _) =
    Complex.orthonormalBasisOneI.repr z
  rw [her,show v = bishopMobius x s z from rfl,bishopMobiusInverse_bishopMobius hs hzs]

/-- The physical bent crosscut has the same interior image in two support
disk charts as long as the endpoints retain their order in both. -/
theorem cutInterior_planeBentCrosscut_eq_change_pole {x q s A B : ℂ} {a b c d α : ℝ}
    (hq : q ≠ x) (hs : s ≠ x) (hcircle : ‖s-x‖ = ‖q-x‖)
    (ha : A ≠ q) (hb : B ≠ q) (ha' : A ≠ s) (hb' : B ≠ s)
    (hA : bishopMobius x q A = a) (hB : bishopMobius x q B = b)
    (hA' : bishopMobius x s A = c) (hB' : bishopMobius x s B = d)
    (hab : a < b) (hcd : c < d) (hα : 0 < α) (hαπ : α < Real.pi/2) :
    cutInterior (planeBentCrosscut x q a b α) = cutInterior (planeBentCrosscut x s c d α) :=
  le_antisymm (cutInterior_bent_subset_change_pole hq hs hcircle ha hb ha' hb' hA hB hA' hB'
    hab hcd hα hαπ)
    (cutInterior_bent_subset_change_pole hs hq hcircle.symm ha' hb' ha hb hA' hB' hA hB
      hcd hab hα hαπ)

/-- A connected set of poles on the support circle that avoids both
endpoints preserves their order in every chart. The intervening set may
include any other boundary contacts. -/
theorem diskPole_order_constant {x A B q s : ℂ} {R : ℝ} {K : Set ℂ}
    (hR : 0 < R) (hA : A ∈ sphere x R) (hB : B ∈ sphere x R) (hne : A ≠ B)
    (hK : IsPreconnected K) (hcirc : K ⊆ sphere x R) (hAK : A ∉ K) (hBK : B ∉ K)
    (hq : q ∈ K) (hs : s ∈ K)
    (horder : (bishopMobius x q A).re < (bishopMobius x q B).re) :
    (bishopMobius x s A).re < (bishopMobius x s B).re := by
  let f (p : ℂ) := (bishopMobius x p B).re-(bishopMobius x p A).re
  have hn {p : ℂ} (hp : p ∈ K) : A ≠ p ∧ B ≠ p :=
    ⟨fun he => hAK (he ▸ hp),fun he => hBK (he ▸ hp)⟩
  have hfc : ContinuousOn f K := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    dsimp only [f,bishopMobius]
    fun_prop (disch := first | exact sub_ne_zero.mpr (hn hp).1 | exact sub_ne_zero.mpr (hn hp).2)
  have hneq (p : ℂ) (hp : p ∈ K) : f p ≠ 0 := by
    have hpR : ‖p-x‖ = R := by simpa only [dist_eq_norm] using mem_sphere.mp (hcirc hp)
    have hpn := sub_ne_zero.mp (norm_pos_iff.mp (hpR ▸ hR))
    have hzero {w : ℂ} (hw : w ∈ sphere x R) (hwp : w ≠ p) : (bishopMobius x p w).im = 0 := by
      apply (bishopMobius_im_eq_zero_iff hwp).mpr
      rw [hpR,← dist_eq_norm]
      exact mem_sphere.mp hw
    intro he
    have heq := Complex.ext (sub_eq_zero.mp he).symm ((hzero hA (hn hp).1).trans (hzero hB (hn hp).2).symm)
    have himg := congrArg (bishopMobiusInverse x p) heq
    rw [bishopMobiusInverse_bishopMobius hpn (hn hp).1,bishopMobiusInverse_bishopMobius hpn (hn hp).2] at himg
    exact hne himg
  by_contra! hle
  obtain ⟨p,hp,he⟩ := hK.intermediate_value hs hq hfc
    (show (0 : ℝ) ∈ Icc (f s) (f q) from ⟨sub_nonpos.mpr hle,sub_nonneg.mpr horder.le⟩)
  exact hneq p hp he

/-- On its support circle the chart maps the positively oriented tangent to
a strictly positive real vector. Its size is explicit. -/
theorem bishopMobiusDeriv_circle_tangent {x q z : ℂ} (hz : z ≠ q)
    (hs : ‖z-x‖ = ‖q-x‖) :
    bishopMobiusDeriv x q z * (I*(z-x)) =
      ((2*‖q-x‖^2/‖z-q‖^2 : ℝ) : ℂ) := by
  let a := z-x
  let b := q-x
  have hab : a-b ≠ 0 := by simpa [a,b] using sub_ne_zero.mpr hz
  have he : ‖a‖ = ‖b‖ := hs
  have hmul (v : ℂ) : ((‖v‖^2 : ℝ) : ℂ) = v * starRingEnd ℂ v := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hconj : a * starRingEnd ℂ a = b * starRingEnd ℂ b := by rw [← hmul,← hmul,he]
  have haux : a*b*(starRingEnd ℂ (a-b)) = -(a-b)*(b*starRingEnd ℂ b) := by
    rw [map_sub]
    linear_combination b*hconj
  change (2*I*b)/(z-q)^2 * (I*a) = _
  rw [show z-q = a-b by dsimp [a,b]; ring,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_ofNat,hmul,hmul]
  have hn := map_ne_zero (starRingEnd ℂ) |>.mpr hab
  change (2*I*b)/(a-b)^2 * (I*a) = 2*(b*starRingEnd ℂ b)/((a-b)*starRingEnd ℂ (a-b))
  rw [div_mul_eq_mul_div,div_eq_div_iff (pow_ne_zero 2 hab) (mul_ne_zero hab hn)]
  calc
    _ = (-2*(a-b))*(a*b*starRingEnd ℂ (a-b)) := by
      have hI := Complex.I_mul_I
      linear_combination 2*a*b*((a-b)*starRingEnd ℂ (a-b))*hI
    _ = _ := by rw [haux]; ring

/-- A single support-circle gap keeps its oriented endpoints in increasing
real order in every chart whose pole is outside the closed gap, even when
the two poles lie in different contact gaps of the same polygon. -/
theorem bishopMobius_re_strictMonoOn_rotated_gap {x m q : ℂ} {δ : ℝ}
    (hm : 0 < ‖m-x‖) (hq : ‖q-x‖ = ‖m-x‖)
    (hmiss : q ∉ supportCircleRotation x m '' Icc (-δ) δ) :
    StrictMonoOn (fun t => (bishopMobius x q (supportCircleRotation x m t)).re) (Icc (-δ) δ) := by
  let f := supportCircleRotation x m
  have hn (t : ℝ) (ht : t ∈ Icc (-δ) δ) : f t ≠ q := fun he => hmiss ⟨t,ht,he⟩
  have hr (t : ℝ) : ‖f t-x‖ = ‖q-x‖ := by
    simp [f,supportCircleRotation_apply,Complex.norm_exp,Complex.mul_re,hq]
  have hf (t : ℝ) : HasDerivAt f (I*(f t-x)) t := by
    have hcoe : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
      change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) t
      exact (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
    have he := (Complex.hasDerivAt_exp ((t : ℂ)*I)).comp t (hcoe.mul_const I)
    have h := (he.const_mul (m-x)).const_add x
    convert! h using 1
    · funext u
      simp [f,supportCircleRotation_apply]
    · simp [f,supportCircleRotation_apply]
      ring
  let g := fun t => (bishopMobius x q (f t)).re
  have hg (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
      HasDerivAt g (2*‖q-x‖^2/‖f t-q‖^2) t := by
    have h := hasDerivAt_bishopMobius_curve (x := x) (hf t) (hn t ht)
    rw [bishopMobiusDeriv_circle_tangent (hn t ht) (hr t)] at h
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
  intro t ht
  rw [(hg t (interior_subset ht)).deriv]
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos (hq ▸ hm)))
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hn t (interior_subset ht)))))

/-- Both poles avoiding the same closed gap give the identical physical
crosscut, with endpoints ordered by traversal of that gap. -/
theorem cutInterior_bent_eq_for_closed_gap {x m q s : ℂ} {δ α : ℝ}
    (hm : 0 < ‖m-x‖) (hδ : 0 < δ) (hq : ‖q-x‖ = ‖m-x‖) (hs : ‖s-x‖ = ‖m-x‖)
    (hmissq : q ∉ supportCircleRotation x m '' Icc (-δ) δ)
    (hmisss : s ∉ supportCircleRotation x m '' Icc (-δ) δ)
    (hα : 0 < α) (hαπ : α < Real.pi/2) :
    let A := supportCircleRotation x m (-δ)
    let B := supportCircleRotation x m δ
    let arc := fun p => planeBentCrosscut x p (bishopMobius x p A).re (bishopMobius x p B).re α
    cutInterior (arc q) = cutInterior (arc s) := by
  intro A B arc
  have hlt : -δ < δ := by linarith
  have hl := left_mem_Icc.mpr hlt.le
  have hu := right_mem_Icc.mpr hlt.le
  have hreal {p : ℂ} (hp : ‖p-x‖ = ‖m-x‖) (hmiss : p ∉ supportCircleRotation x m '' Icc (-δ) δ)
      {t : ℝ} (ht : t ∈ Icc (-δ) δ) : bishopMobius x p (supportCircleRotation x m t) =
      ((bishopMobius x p (supportCircleRotation x m t)).re : ℂ) := by
    refine Complex.ext (by rfl) ?_
    apply (bishopMobius_im_eq_zero_iff (fun he => hmiss ⟨t,ht,he⟩)).mpr
    simp [supportCircleRotation_apply,Complex.norm_exp,Complex.mul_re,hp]
  exact cutInterior_planeBentCrosscut_eq_change_pole (sub_ne_zero.mp (norm_pos_iff.mp (hq ▸ hm)))
    (sub_ne_zero.mp (norm_pos_iff.mp (hs ▸ hm))) (hs.trans hq.symm)
    (fun he => hmissq ⟨_,hl,he⟩) (fun he => hmissq ⟨_,hu,he⟩)
    (fun he => hmisss ⟨_,hl,he⟩) (fun he => hmisss ⟨_,hu,he⟩)
    (hreal hq hmissq hl) (hreal hq hmissq hu) (hreal hs hmisss hl) (hreal hs hmisss hu)
    (bishopMobius_re_strictMonoOn_rotated_gap hm hq hmissq hl hu hlt)
    (bishopMobius_re_strictMonoOn_rotated_gap hm hs hmisss hl hu hlt) hα hαπ

/-- Distinct near arcs have disjoint relative closures at every point of
the contact-free circle. Their closed arcs can share a contact endpoint. -/
theorem JordanPolygon.nearArc_disjoint_closure_other {P : Set Plane} (hp : JordanPolygon P)
    {x y z : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hz : z ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y) :
    Disjoint (medialNearArc hp hx hy hproper) (closure (medialNearArc hp hx hz hproper)) := by
  let S := sphere x (clearance P x) \ medialContacts P x
  obtain ⟨vy,_,hvy⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨vz,_,hvz⟩ := medialNearArc_spec hp hx hz hproper
  obtain ⟨⟨a,ha,hA⟩,_⟩ := overlapNearArc_spec hp.1 hproper hx vy
  obtain ⟨⟨b,hb,hB⟩,_⟩ := overlapNearArc_spec hp.1 hproper hx vz
  have hY : medialNearArc hp hx hy hproper = connectedComponentIn S a := hvy.symm.trans hA
  have hZ : medialNearArc hp hx hz hproper = connectedComponentIn S b := hvz.symm.trans hB
  apply disjoint_left.mpr
  intro w hw hcl
  rw [hY] at hw
  rw [hZ] at hcl
  have hpc : IsPreconnected (insert w (connectedComponentIn S b)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert ..) (insert_subset hcl subset_closure)
  have hwb := hpc.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hb))
    (insert_subset (connectedComponentIn_subset _ _ hw) (connectedComponentIn_subset S b)) (mem_insert ..)
  apply hdiff
  apply (medialNearArc_eq_iff_puncturedMedialComponent hp hx hy hz hproper).mp
  rw [hY,hZ]
  exact (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwb).symm

/-- Relate the fixed incoming cut pole to any safe normalization pole
chosen for the outgoing branch. Both recover exactly the same physical
angle-α top arc for the outgoing gap's two contact endpoints. -/
theorem JordanPolygon.incoming_bent_arc_eq_in_outgoing_chart {P : Set Plane}
    (hp : JordanPolygon P) {x y z q s : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hz : z ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y)
    (hq : q ∈ medialNearArc hp hx hy hproper)
    (hs : s ∈ sphere x (clearance P x)) (hsN : s ∉ closure (medialNearArc hp hx hz hproper))
    {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi/2) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ m ∈ sphere (e x) (clearance P x), ∃ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let arc := fun p => planeBentCrosscut (e x) (e p)
        (bishopMobius (e x) (e p) (f (-δ))).re (bishopMobius (e x) (e p) (f δ)).re α
      e '' medialNearArc hp hx hz hproper = f '' Ioo (-δ) δ ∧
        f (-δ) ∈ e '' medialContacts P x ∧ f δ ∈ e '' medialContacts P x ∧
        f (-δ) ≠ f δ ∧ cutInterior (arc q) = cutInterior (arc s) := by
  intro e
  let N := medialNearArc hp hx hz hproper
  obtain ⟨m,hm,δ,hδ,hN,hl,hu,hne,_⟩ := exists_medialNearArc_rotation hp hx hz hproper
  let f := supportCircleRotation (e x) m
  have hf : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have heI : closure (Ioo (-δ) δ) = Icc (-δ) δ := closure_Ioo (by linarith [hδ.1])
  have hcl : f '' Icc (-δ) δ ⊆ closure (e '' N) := by
    rw [show e '' N = f '' Ioo (-δ) δ from hN,← heI]
    exact image_closure_subset_closure_image hf
  have hmiss {p : Plane} (h : p ∉ closure N) : e p ∉ f '' Icc (-δ) δ := by
    intro hp'
    have he := image_closure_subset_closure_image e.symm.continuous (mem_image_of_mem e.symm (hcl hp'))
    rw [e.symm_apply_apply,← image_comp,e.symm_comp_self,image_id] at he
    exact h he
  have hqm := disjoint_left.mp (hp.nearArc_disjoint_closure_other hx hy hz hproper hdiff) hq
  obtain ⟨v,_,hv⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨a,_,hA⟩,_⟩ := overlapNearArc_spec hp.1 hproper hx v
  rw [← hv,hA] at hq
  have hqs := (connectedComponentIn_subset _ _ hq).1
  have hR {p : Plane} (hsph : p ∈ sphere x (clearance P x)) : ‖e p-e x‖ = ‖m-e x‖ := by
    rw [← dist_eq_norm,e.isometry.dist_eq,mem_sphere.mp hsph,← mem_sphere.mp hm,dist_eq_norm]
  have hmpos : 0 < ‖m-e x‖ := by
    rw [← dist_eq_norm,mem_sphere.mp hm]
    exact clearance_pos hp.1 hproper hx.1
  exact ⟨m,hm,δ,hδ,hN,hl,hu,hne,cutInterior_bent_eq_for_closed_gap hmpos hδ.1
    (hR hqs) (hR hs) (hmiss hqm) (hmiss hsN) hα hαπ⟩

/-- In any chart with a noncontact pole outside the closed outgoing near
arc, its two endpoints form one of the actual bounded contact gaps. -/
theorem boundedContactGap_of_rotated_nearArc {P : Set Plane} (hp : JordanPolygon P)
    {x z q : Plane} (hx : x ∈ medialAxis P) (hz : z ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hq : q ∈ sphere x (clearance P x) \ medialContacts P x)
    (hout : q ∉ closure (medialNearArc hp hx hz hproper)) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∀ m ∈ sphere (e x) (clearance P x), ∀ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let g := fun t => (bishopMobius (e x) (e q) (f t)).re
      e '' medialNearArc hp hx hz hproper = f '' Ioo (-δ) δ →
      f (-δ) ∈ e '' medialContacts P x → f δ ∈ e '' medialContacts P x →
      (g (-δ),g δ) ∈ boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x) := by
  intro e m hm δ hδ f g hN hl hu
  let N := medialNearArc hp hx hz hproper
  have hlt : -δ < δ := by linarith [hδ.1]
  have hf : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hmiss : e q ∉ f '' Icc (-δ) δ := by
    intro h
    have h' : e q ∈ closure (e '' N) := by
      rw [show e '' N = f '' Ioo (-δ) δ from hN]
      apply image_closure_subset_closure_image hf
      rwa [closure_Ioo hlt.ne]
    have h'' := image_closure_subset_closure_image e.symm.continuous (mem_image_of_mem e.symm h')
    rw [e.symm_apply_apply,← image_comp,e.symm_comp_self,image_id] at h''
    exact hout h''
  have hR : ‖m-e x‖ = clearance P x := by rw [← dist_eq_norm]; exact mem_sphere.mp hm
  have hqr : ‖e q-e x‖ = clearance P x := by rw [← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp hq.1
  have hpos := clearance_pos hp.1 hproper hx.1
  have hqx := sub_ne_zero.mp (norm_pos_iff.mp (hqr ▸ hpos))
  have hm' := bishopMobius_re_strictMonoOn_rotated_gap (hR ▸ hpos) (hqr.trans hR.symm) hmiss
  have hgc : ContinuousOn g (Icc (-δ) δ) := by
    intro t ht
    exact Complex.continuous_re.continuousAt.comp
      ((hasDerivAt_bishopMobius (fun h => hmiss ⟨t,ht,h⟩)).continuousAt.comp hf.continuousAt)
      |>.continuousWithinAt
  obtain ⟨A,hA,heA⟩ := hl
  obtain ⟨B,hB,heB⟩ := hu
  refine ⟨⟨A,hA,congrArg (fun w => (bishopMobius (e x) (e q) w).re) heA⟩,
    ⟨B,hB,congrArg (fun w => (bishopMobius (e x) (e q) w).re) heB⟩,
    hm' (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt,?_⟩
  rintro r ⟨v,hv,hvr⟩ hri
  obtain ⟨t,ht,he⟩ := (hgc.image_Ioo_of_strictMonoOn hlt.le hm').symm ▸ hri
  obtain ⟨u,hu,heu⟩ := hN.symm ▸ mem_image_of_mem f ht
  have hneq : e u ≠ e q := fun he => hmiss ⟨t,Ioo_subset_Icc_self ht,heu.symm.trans he⟩
  have hvq : e v ≠ e q := fun he => hq.2 (e.injective he ▸ hv)
  have huv : e u = e v := by
    have heq : bishopMobius (e x) (e q) (e u) = bishopMobius (e x) (e q) (e v) := by
      apply Complex.ext
      · rw [heu]
        exact he.trans hvr.symm
      · have hur : ‖e u-e x‖ = ‖e q-e x‖ := by
          rw [heu,hqr,← hR]
          simp [f,supportCircleRotation_apply,Complex.norm_exp,Complex.mul_re]
        have hvr' : ‖e v-e x‖ = ‖e q-e x‖ := by
          rw [hqr,← dist_eq_norm,e.isometry.dist_eq]; exact mem_sphere.mp hv.2
        exact ((bishopMobius_im_eq_zero_iff hneq).mpr hur).trans
          ((bishopMobius_im_eq_zero_iff hvq).mpr hvr').symm
    have h := congrArg (bishopMobiusInverse (e x) (e q)) heq
    rwa [bishopMobiusInverse_bishopMobius hqx hneq,bishopMobiusInverse_bishopMobius hqx hvq] at h
  obtain ⟨j,_,hj⟩ := medialNearArc_spec hp hx hz hproper
  obtain ⟨⟨_,_,hj'⟩,_⟩ := overlapNearArc_spec hp.1 hproper hx j
  rw [← hj,hj'] at hu
  exact (connectedComponentIn_subset _ _ hu).2 (e.injective huv ▸ hv)

/-- For the chosen family at an actual stopping center, the outgoing gap
has a cut whose interior is the model top arc in the next branch chart.
The chart pole is allowed to differ from the incoming construction pole. -/
theorem IsDirectedMedialStopFamily.exists_top_cut_in_branch_chart {P : Set Plane}
    (hp : JordanPolygon P) {x y z s : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hz : z ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y)
    (hs : s ∈ sphere x (clearance P x)) (hout : s ∉ closure (medialNearArc hp hx hz hproper))
    {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi/2) {F : Set Curve}
    (hF : IsDirectedMedialStopFamily hp hx hy hproper α F) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ m ∈ sphere (e x) (clearance P x), ∃ δ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e x) m
      let g := fun t => (bishopMobius (e x) (e s) (f t)).re
      e '' medialNearArc hp hx hz hproper = f '' Ioo (-δ) δ ∧
        f (-δ) ∈ e '' medialContacts P x ∧ f δ ∈ e '' medialContacts P x ∧
        ∃ σ ∈ F, cutInterior σ =
          cutInterior (planeBentCrosscut (e x) (e s) (g (-δ)) (g δ) α) := by
  intro e
  obtain ⟨_,q,hq,γ,rfl,hγ⟩ := hF
  obtain ⟨m,hm,δ,hδ,hN,hA,hB,_,he⟩ :=
    hp.incoming_bent_arc_eq_in_outgoing_chart hx hy hz hproper hdiff hq hs hout hα hαπ
  obtain ⟨v,_,hv⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨a,_,hcomp⟩,_⟩ := overlapNearArc_spec hp.1 hproper hx v
  have hqN := disjoint_left.mp (hp.nearArc_disjoint_closure_other hx hy hz hproper hdiff) hq
  rw [← hv,hcomp] at hq
  have hg := boundedContactGap_of_rotated_nearArc hp hx hz hproper
    (connectedComponentIn_subset _ _ hq) hqN m hm δ hδ hN hA hB
  let i : boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x) := ⟨_,hg⟩
  exact ⟨m,hm,δ,hδ,hN,hA,hB,γ i,mem_range_self i,((hγ i).2.2).trans he⟩

private theorem endpoint_inverse_deriv_cancel {x q z : ℂ} (hq : q ≠ x) (hz : z ≠ q) :
    (2*I*(q-x)/(bishopMobius x q z+I)^2)*bishopMobiusDeriv x q z = 1 := by
  let v := 2*I*(q-x)
  have hnv : v ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (sub_ne_zero.mpr hq)
  have he : bishopMobius x q z+I = -v/(z-q) := by
    rw [bishopMobius_eq_inv hz]
    dsimp only [v]
    rw [div_eq_mul_inv]
    ring
  change (v/(bishopMobius x q z+I)^2)*(v/(z-q)^2) = 1
  rw [he]
  field_simp [hnv,sub_ne_zero.mpr hz]

/-- The endpoint tangent of the standard cut turns by +α at the first
endpoint and by −α at the last, relative to the positively oriented
tangent of its own support circle. These signed turns persist in the
ancestor's conformal chart. -/
theorem hasDerivAt_bent_endpoint_in_ancestor_chart {x q z X Q : ℂ} {a b α : ℝ}
    (hq : q ≠ x) (hz : z ≠ q) (hZQ : z ≠ Q) (hS : ‖z-x‖ = ‖q-x‖)
    (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi/2) {t : ℝ}
    (ht : t = 0 ∨ t = 1) (hend : halfPlaneBentArc a b α t = bishopMobius x q z) :
    let phase := Complex.exp (((α*(1-2*t) : ℝ) : ℂ)*I)
    ∃ k : ℝ, 0 < k ∧
      HasDerivAt (fun u : ℝ => bishopMobius X Q
        (bishopMobiusInverse x q (halfPlaneBentArc a b α u)))
        ((k : ℂ)*phase*(bishopMobiusDeriv X Q z*(I*(z-x)))) t := by
  intro phase
  let r := arcRadius a b α
  let v := 2*α*r
  let k := 2*‖q-x‖^2/‖z-q‖^2
  have hk : 0 < k := div_pos (mul_pos (by norm_num)
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hq))))
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)))
  have hv : 0 < v := mul_pos (mul_pos (by norm_num) hα) (arcRadius_pos hab hα hαπ)
  have he : HasDerivAt (halfPlaneBentArc a b α) ((v : ℂ)*phase) t := by
    convert! hasDerivAt_halfPlaneBentArc a b α t using 1
    change (v : ℂ)*phase =
      (↑(v*Real.cos (α*(2*t-1))) : ℂ) + ↑(-(v*Real.sin (α*(2*t-1))))*I
    change (v : ℂ)*Complex.exp (↑(α*(1-2*t))*I) = _
    rw [show α*(1-2*t) = -(α*(2*t-1)) by ring]
    rw [Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
    simp only [Complex.ofReal_mul,Complex.ofReal_neg]
    ring
  have hu : halfPlaneBentArc a b α t ≠ -I := by
    obtain ⟨hl,hr⟩ := halfPlaneBentArc_start_end (a := a) (b := b) hα hαπ
    rcases ht with rfl|rfl <;> [rw [hl];rw [hr]] <;> intro h <;> simpa using congrArg Complex.im h
  have hi := hasDerivAt_bishopMobiusInverse_curve (x := x) (q := q) he hu
  have hZ : bishopMobiusInverse x q (halfPlaneBentArc a b α t) = z := by
    rw [hend,bishopMobiusInverse_bishopMobius hq hz]
  have h := hasDerivAt_bishopMobius_curve (x := X) (q := Q) hi (hZ ▸ hZQ)
  rw [hZ,hend] at h
  have hk' := bishopMobiusDeriv_circle_tangent hz hS
  change bishopMobiusDeriv x q z*(I*(z-x)) = (k : ℂ) at hk'
  have hinv := endpoint_inverse_deriv_cancel hq hz
  let D := 2*I*(q-x)/(bishopMobius x q z+I)^2
  change D*bishopMobiusDeriv x q z = 1 at hinv
  have heq : D*(k : ℂ) = I*(z-x) := by rw [← hk',← mul_assoc,hinv,one_mul]
  refine ⟨v/k,div_pos hv hk,?_⟩
  convert! h using 1
  change (↑(v/k) : ℂ)*phase*(bishopMobiusDeriv X Q z*(I*(z-x))) =
    bishopMobiusDeriv X Q z*(D*((v : ℂ)*phase))
  rw [← heq,Complex.ofReal_div]
  field_simp [show (k : ℂ) ≠ 0 by exact_mod_cast hk.ne']

private def arcLevel (a b u h : ℝ) : ℝ := ((u-a)*(b-u)-h^2)/(b-a)

private theorem arcLevel_mono_interval {a b c d u h : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hu : u ∈ Icc c d) :
    arcLevel c d u h ≤ arcLevel a b u h := by
  have hab := hac.trans_lt (hcd.trans_le hdb)
  apply (div_le_div_iff₀ (sub_pos.mpr hcd) (sub_pos.mpr hab)).mpr
  have h₁ := mul_nonneg (sub_nonneg.mpr hac)
    (mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr (hu.2.trans hdb)))
  have h₂ := mul_nonneg (sub_nonneg.mpr hdb)
    (mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr (hac.trans hu.1)))
  have h₃ := mul_nonneg (sq_nonneg h) (show 0 ≤ (c-a)+(b-d) by linarith)
  nlinarith only [h₁,h₂,h₃]

private theorem arcLevel_on_bentArc {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi/2) (t : ℝ) :
    let w := halfPlaneBentArc a b α t
    arcLevel a b w.re w.im = (Real.cos α/Real.sin α)*w.im := by
  intro w
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  unfold arcLevel
  field_simp [hs.ne',(sub_pos.mpr hab).ne']
  have h := bentArc_equation hab hα hαπ t
  change Real.sin α * (((w.re-a)*(b-w.re))-w.im^2) = _ at h
  linear_combination h

/-- A bent arc above a subinterval with a smaller crossing angle lies
strictly below the arc above the containing interval at any common real
coordinate. This is the circular barrier comparison used in Bishop §6. -/
theorem halfPlaneBentArc_im_lt_of_subinterval_of_angle_lt {a b c d α β t s : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hβ : 0 < β) (hβα : β < α)
    (hαπ : α < Real.pi/2) (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (he : (halfPlaneBentArc c d β t).re = (halfPlaneBentArc a b α s).re) :
    (halfPlaneBentArc c d β t).im < (halfPlaneBentArc a b α s).im := by
  let z := halfPlaneBentArc c d β t
  let w := halfPlaneBentArc a b α s
  have hab := hac.trans_lt (hcd.trans_le hdb)
  have hα := hβ.trans hβα
  have hβπ := hβα.trans hαπ
  have hz := halfPlaneBentArc_im_pos hcd hβ hβπ ht
  have hw := halfPlaneBentArc_im_pos hab hα hαπ hs
  have hsinα := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hsinβ := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [Real.pi_pos])
  have hcosα := Real.cos_pos_of_mem_Ioo (show α ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],hαπ⟩)
  have hcot : Real.cos α/Real.sin α < Real.cos β/Real.sin β := by
    apply (div_lt_div_iff₀ hsinα hsinβ).mpr
    have h := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hβα) (show α-β < Real.pi by linarith [Real.pi_pos])
    rw [Real.sin_sub] at h
    linarith
  have hleft : z.re ∈ Icc c d := by
    have hbound := halfPlaneBentArc_inside_diameter_disk hcd hβ hβπ ht
    have h := (Complex.abs_re_le_norm (z-(((c+d)/2 : ℝ) : ℂ))).trans_lt
      (show ‖z-(((c+d)/2 : ℝ) : ℂ)‖ < (d-c)/2 by simpa only [dist_eq_norm] using mem_ball.mp hbound)
    simp only [Complex.sub_re,Complex.ofReal_re,abs_lt] at h
    constructor <;> linarith [h.1,h.2]
  have hsmall := arcLevel_on_bentArc hcd hβ hβπ t
  have hbig := arcLevel_on_bentArc hab hα hαπ s
  have hmono := arcLevel_mono_interval (h := z.im) hac hcd hdb hleft
  change arcLevel c d z.re z.im = _ at hsmall
  change arcLevel a b w.re w.im = _ at hbig
  change z.re = w.re at he
  rw [hsmall,he] at hmono
  by_contra! hh
  have hlev : arcLevel a b w.re z.im ≤ arcLevel a b w.re w.im := by
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hab.le)
    gcongr
  have hl := (hmono.trans hlev).trans_eq hbig
  have hr := (mul_le_mul_of_nonneg_left hh (div_nonneg hcosα.le hsinα.le)).trans_lt
    (mul_lt_mul_of_pos_right hcot hz)
  linarith

end

end Mo510489
