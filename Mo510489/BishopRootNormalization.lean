import Mo510489.BishopActualRootProtection
import Mo510489.BishopBentArcLength
import Mo510489.BishopBentPoleInvariance

/-! Root normalization: identify each transported lens edge with an existing
bent-cut interior. Candidate source; not yet compiled in this environment. -/
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
private noncomputable abbrev e₄ := Complex.orthonormalBasisOneI.repr

private theorem root_real_ne_negI₄ (r : ℝ) : (r:ℂ) ≠ -I := by
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

private theorem root_ratio_reverse₄ (A B w : ℂ) :
    ((w-B)/(A-w)) = ((w-A)/(B-w))⁻¹ := by
  rw [inv_div]
  rw [show w-B = -(B-w) by ring, show A-w = -(w-A) by ring, neg_div_neg_eq]

private theorem root_ratio_coords_inv₄ (ρ : ℂ) :
    (ρ⁻¹).re = ρ.re / normSq ρ ∧ (ρ⁻¹).im = -ρ.im / normSq ρ := by
  constructor
  · rw [← one_div,Complex.div_re]; simp
  · rw [← one_div,Complex.div_im]; simp [neg_div] <;> ring

/-- Exact ray equation, with a pole on the appropriate side. The choice
k=-1 for the upper cap and k=1 for the lower cap is essential. -/
theorem rootReference_rotated_ray₄ {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi/2)
    (u : Bool) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    let z := e₄.symm (rootLensArc (Real.tan α/2) u s)
    let k : ℝ := if u then -1 else 1
    let ρ := I*(k:ℂ)*(z/(1-z))
    0 < ρ.re ∧ Real.cos α * |ρ.im| = Real.sin α * ρ.re := by
  intro z k ρ
  have hzre : z.re = s := by
    simp [z, rootLensArc, Complex.orthonormalBasisOneI]
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hαπ⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  let c := Real.tan α/2
  have hzim : z.im = (if u then circularCapHeight c s else -circularCapHeight c s) := by
    simp [z, rootLensArc, Complex.orthonormalBasisOneI, c]
  have hcap : 0 < c := div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hα hαπ) (by norm_num)
  have hH : 0 < circularCapHeight c s := by
    unfold circularCapHeight
    have hprod := mul_pos hs.1 (sub_pos.mpr hs.2)
    nlinarith [Real.sq_sqrt (show 0 ≤ c^2+s*(1-s) by positivity), Real.sqrt_nonneg (c^2+s*(1-s))]
  have hz1 : z ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    rw [hzre] at hh
    exact hs.2.ne (by simpa using hh)
  have hd := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz1.symm)
  have hpoly := reference_lens_arc_polynomial hcap u hs
  change 2*c * |z.im| = z.re*(1-z.re)-z.im^2 at hpoly
  have hpoly' : Real.sin α * |z.im| = Real.cos α * (z.re*(1-z.re)-z.im^2) := by
    rw [show 2*c = Real.tan α by dsimp [c]; ring,Real.tan_eq_sin_div_cos] at hpoly
    calc
      _ = Real.cos α * (Real.sin α / Real.cos α * |z.im|) := by field_simp [hc.ne']
      _ = _ := by rw [hpoly]
  have hr : (z/(1-z)).re = (z.re*(1-z.re)-z.im^2)/normSq (1-z) := by
    simpa using (branchRatio_re (a := 0) (b := 1) (w := z))
  have hi : (z/(1-z)).im = z.im/normSq (1-z) := by
    simpa using (branchRatio_im (a := 0) (b := 1) (w := z))
  have hri : ρ.re = |z.im| /normSq (1-z) := by
    change (I*(k:ℂ)*(z/(1-z))).re = _
    rw [show (I*(k:ℂ)*(z/(1-z))).re = -(k*(z/(1-z)).im) by simp [Complex.mul_re,Complex.mul_im],hi]
    cases u
    · have hz2 : z.im = -circularCapHeight c s := by simpa using hzim
      rw [hz2]
      change -(1*((-circularCapHeight c s)/normSq (1-z))) = |-circularCapHeight c s| /normSq (1-z)
      rw [abs_neg,abs_of_pos hH] <;> ring
    · have hz2 : z.im = circularCapHeight c s := by simpa using hzim
      rw [hz2]
      change -(-1*(circularCapHeight c s/normSq (1-z))) = |circularCapHeight c s| /normSq (1-z)
      rw [abs_of_pos hH] <;> ring
  have hzabs : 0 < |z.im| := by
    cases u
    · have hz2 : z.im = -circularCapHeight c s := by simpa using hzim
      rw [hz2]
      simpa [abs_of_pos hH] using hH
    · have hz2 : z.im = circularCapHeight c s := by simpa using hzim
      rw [hz2]
      rwa [abs_of_pos hH]
  have hp : 0 < (z/(1-z)).re := by
    rw [hr]
    have hp' : 0 < Real.cos α * (z.re*(1-z.re)-z.im^2) := by
      rw [← hpoly']; exact mul_pos hsin hzabs
    exact div_pos (pos_of_mul_pos_right hp' hc.le) hd
  have hρim : |ρ.im| = (z/(1-z)).re := by
    change |(I*(k:ℂ)*(z/(1-z))).im| = _
    rw [show (I*(k:ℂ)*(z/(1-z))).im = k*(z/(1-z)).re by simp [Complex.mul_re,Complex.mul_im],abs_mul,abs_of_pos hp]
    have hk : |k| = 1 := by cases u <;> norm_num [k]
    rw [hk,one_mul]
  refine ⟨?_,?_⟩
  · rw [hri]; exact div_pos hzabs hd
  ·
    rw [hρim,hri,hr,← mul_div_assoc,← mul_div_assoc,← hpoly']

/-- Two points on the visible cap with the same real coordinate coincide. -/
private theorem root_cap_graph_unique₄ {a b α : ℝ} (hab : a < b)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {w v : ℂ}
    (hw : w ∈ halfPlaneBentArc a b α '' Ioo (0:ℝ) 1)
    (hv : v ∈ halfPlaneBentArc a b α '' Ioo (0:ℝ) 1) (he : w.re = v.re) : w = v := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hαπ⟩
  have eqn (z : ℂ) (hz : z ∈ halfPlaneBentArc a b α '' Ioo (0:ℝ) 1) :
      0 < z.im ∧ Real.cos α*(b-a)*z.im = Real.sin α*((z.re-a)*(b-z.re)-z.im^2) := by
    obtain ⟨hi,hline⟩ := (mem_halfPlaneBentArc_image_iff hab hα hαπ).mp hz
    have hne : (b:ℂ)-z ≠ 0 := by
      intro h
      have h' := congrArg Complex.im (sub_eq_zero.mp h)
      simp at h'
      linarith
    rw [branchRatio_re,branchRatio_im,← mul_div_assoc,← mul_div_assoc] at hline
    have hm := congrArg (fun q : ℝ => q * normSq ((b:ℂ)-z)) hline
    exact ⟨hi,by simpa only [div_mul_cancel₀ _ (Complex.normSq_pos.mpr hne).ne',mul_assoc] using hm⟩
  obtain ⟨hwi,hw'⟩ := eqn w hw
  obtain ⟨hvi,hv'⟩ := eqn v hv
  rw [he] at hw'
  apply Complex.ext he
  have hprod : (w.im-v.im)*(Real.sin α*(w.im+v.im)+Real.cos α*(b-a)) = 0 := by
    linear_combination hw' - hv'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (by positivity))

private theorem root_cap_re_between₄ {a b α : ℝ} (hab : a < b)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {w : ℂ}
    (hw : w ∈ halfPlaneBentArc a b α '' Ioo (0:ℝ) 1) : a < w.re ∧ w.re < b := by
  obtain ⟨hi,hline⟩ := (mem_halfPlaneBentArc_image_iff hab hα hαπ).mp hw
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hαπ⟩
  have hn : (b:ℂ)-w ≠ 0 := by
    intro h
    have hh := congrArg Complex.im (sub_eq_zero.mp h)
    simp at hh
    linarith
  rw [branchRatio_re,branchRatio_im,← mul_div_assoc,← mul_div_assoc] at hline
  have hm := congrArg (fun q : ℝ => q * normSq ((b:ℂ)-w)) hline
  have hh : Real.cos α*(b-a)*w.im = Real.sin α*((w.re-a)*(b-w.re)-w.im^2) := by
    simpa only [div_mul_cancel₀ _ (Complex.normSq_pos.mpr hn).ne',mul_assoc] using hm
  have hp : 0 < (w.re-a)*(b-w.re) := by
    have h' : 0 < Real.sin α*((w.re-a)*(b-w.re)-w.im^2) := by rw [← hh]; positivity
    have h'' := pos_of_mul_pos_right h' hs.le
    nlinarith [sq_nonneg w.im]
  rcases mul_pos_iff.mp hp with h|h
  · exact ⟨by linarith [h.1],by linarith [h.2]⟩
  · linarith [h.1,h.2]

/-- A continuous traversal of the same cap, in either endpoint order,
with interior contained in the visible arc, traverses the entire arc. -/
theorem root_cap_image_eq₄ {a b α : ℝ} (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {f : ℝ → ℂ} (hf : ContinuousOn f interval)
    (hend : (f 0 = (a:ℂ) ∧ f 1 = (b:ℂ)) ∨ (f 0 = (b:ℂ) ∧ f 1 = (a:ℂ)))
    (hsub : f '' Ioo (0:ℝ) 1 ⊆ halfPlaneBentArc a b α '' Ioo 0 1) :
    f '' Ioo (0:ℝ) 1 = halfPlaneBentArc a b α '' Ioo 0 1 := by
  apply Subset.antisymm hsub
  intro w hw
  have hbet := root_cap_re_between₄ hab hα hαπ hw
  have hcont := Complex.continuous_re.comp_continuousOn hf
  have honto : ∃ t ∈ interval, (f t).re = w.re := by
    rcases hend with h|h
    · exact intermediate_value_Icc zero_le_one hcont
        (show w.re ∈ Icc (f 0).re (f 1).re by simpa only [h.1,h.2,Complex.ofReal_re,Set.mem_Icc] using And.intro hbet.1.le hbet.2.le)
    · exact intermediate_value_Icc' zero_le_one hcont
        (show w.re ∈ Icc (f 1).re (f 0).re by simpa only [h.1,h.2,Complex.ofReal_re,Set.mem_Icc] using And.intro hbet.1.le hbet.2.le)
  obtain ⟨t,ht,he⟩ := honto
  have ht' : t ∈ Ioo (0:ℝ) 1 := by
    constructor
    · refine lt_of_le_of_ne ht.1 ?_
      intro h; subst t
      rcases hend with h|h
      · rw [h.1,Complex.ofReal_re] at he; linarith [hbet.1]
      · rw [h.1,Complex.ofReal_re] at he; linarith [hbet.2]
    · refine lt_of_le_of_ne ht.2 ?_
      intro h; subst t
      rcases hend with h|h
      · rw [h.2,Complex.ofReal_re] at he; linarith [hbet.2]
      · rw [h.2,Complex.ofReal_re] at he; linarith [hbet.1]
  exact ⟨t,ht',root_cap_graph_unique₄ hab hα hαπ (hsub ⟨t,ht',rfl⟩) hw he⟩

/-- Sorting the real endpoints preserves the required ray, provided the
unsorted endpoint ratio has positive real part and the absolute ray equation. -/
private theorem root_sorted_ray₄ {a b α : ℝ} (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {w ρ : ℂ} (hw : 0 < w.im) (hr : 0 < ρ.re)
    (hline : Real.cos α * |ρ.im| = Real.sin α * ρ.re)
    (he : (w-(a:ℂ))/((b:ℂ)-w) = ρ ∨ (w-(a:ℂ))/((b:ℂ)-w) = ρ⁻¹) :
    w ∈ halfPlaneBentArc a b α '' Ioo (0:ℝ) 1 := by
  let η := (w-(a:ℂ))/((b:ℂ)-w)
  have hn : (b:ℂ)-w ≠ 0 := by
    intro h
    have hh := congrArg Complex.im (sub_eq_zero.mp h)
    simp at hh
    linarith
  have hi : 0 < η.im := by
    dsimp only [η]
    rw [branchRatio_im]
    exact div_pos (mul_pos (sub_pos.mpr hab) hw) (Complex.normSq_pos.mpr hn)
  have hη : Real.cos α * |η.im| = Real.sin α * η.re := by
    change η = ρ ∨ η = ρ⁻¹ at he
    rcases he with h|h
    · rwa [h]
    · rw [h,(root_ratio_coords_inv₄ ρ).1,(root_ratio_coords_inv₄ ρ).2,abs_div,abs_neg,
        abs_of_nonneg (Complex.normSq_nonneg ρ),← mul_div_assoc,← mul_div_assoc,hline]
  rw [abs_of_pos hi] at hη
  exact (mem_halfPlaneBentArc_image_iff hab hα hαπ).mpr ⟨hw,hη⟩

/-- Each explicit root edge is an existing bent crosscut as an *interior
image*. The two signs deliberately use different poles. -/
theorem rootLens_edge_bent_image₄ {P : Set Plane} {x A B : Plane} {α t : ℝ} {D : ℝ≥0}
    (hα : 0 < α) (hαπ : α < Real.pi/2) (hR : 0 < clearance P x)
    (hA : A ∈ medialContacts P x) (hB : B ∈ medialContacts P x) (hAB : A ≠ B)
    (H : IsRootLensComponentFor P (Real.tan α/2) x A B D
      (fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm x)) (e₄.symm A*I) t I))
    (u : Bool) :
    let M := fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm x)) (e₄.symm A*I) t I
    ∃ (q z w : ℂ) (a b : ℝ), q ≠ e₄.symm x ∧ z ≠ q ∧ w ≠ q ∧ a < b ∧
      bishopMobius (e₄.symm x) q z = (a:ℂ) ∧ bishopMobius (e₄.symm x) q w = (b:ℂ) ∧
      e₄ z ∈ frontier P ∧ e₄ w ∈ frontier P ∧ ‖q-e₄.symm x‖ = clearance P x ∧
      cutInterior (M ∘ rootLensArc (Real.tan α/2) u) =
        cutInterior (planeBentCrosscut (e₄.symm x) q a b α) := by
  intro M
  let X := e₄.symm x
  let A' := e₄.symm A
  let B' := e₄.symm B
  let c := Real.tan α/2
  let k : ℝ := if u then -1 else 1
  let r := t+k
  let q := bishopMobiusInverse X A' (r:ℂ)
  let J := bishopMobius X q
  let γ := M ∘ rootLensArc c u
  let g : ℝ → ℂ := fun s => e₄.symm (γ s)
  let f := J ∘ g
  have hc : 0 < c := div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hα hαπ) (by norm_num)
  have hAn : ‖A'-X‖ = clearance P x := by
    rw [← dist_eq_norm,e₄.symm.isometry.dist_eq]; exact mem_sphere.mp hA.2
  have hBn : ‖B'-X‖ = clearance P x := by
    rw [← dist_eq_norm,e₄.symm.isometry.dist_eq]; exact mem_sphere.mp hB.2
  have hAX : A' ≠ X := by
    intro h; rw [h,sub_self,norm_zero] at hAn; linarith
  have hAq : A' ≠ q := (bishopMobiusInverse_ne_pole hAX (root_real_ne_negI₄ r)).symm
  have hJq : bishopMobius X A' q = (r:ℂ) := bishopMobius_bishopMobiusInverse hAX (root_real_ne_negI₄ r)
  have hqn : ‖q-X‖ = clearance P x := by
    have hh : (bishopMobius X A' q).im = 0 := by rw [hJq,Complex.ofReal_im]
    exact ((bishopMobius_im_eq_zero_iff hAq.symm).mp hh).trans hAn
  have hqX : q ≠ X := by intro h; rw [h,sub_self,norm_zero] at hqn; linarith
  have hM (p : Plane) : e₄.symm (M p) = rootExplicitComplex X A' t (e₄.symm p) := by
    simp only [M,fractionalLinearPlane,e₄.symm_apply_apply,rootExplicitComplex,X,A']
  have h0 : γ 0 = A := (H.1 u).2.1
  have h1 : γ 1 = B := (H.1 u).2.2
  have hEnd : rootExplicitComplex X A' t 1 = B' := by
    have he := hM (e₄ 1)
    have he' : M (e₄ 1) = B := by simpa only [γ,Function.comp_apply,(rootLensArc_start_end hc u).2] using h1
    rw [he',e₄.symm_apply_apply] at he
    exact he.symm
  have hBi : B' = bishopMobiusInverse X A' (t:ℂ) := hEnd.symm.trans (rootExplicit_one X A' t)
  have hBq : B' ≠ q := by
    intro h
    have he := bishopMobius_bishopMobiusInverse hAX (root_real_ne_negI₄ t)
    rw [← hBi,h,hJq] at he
    have hh := congrArg Complex.re he
    change r = t at hh
    cases u <;> norm_num [r,k] at hh <;> linarith
  have hJAim : (J A').im = 0 := (bishopMobius_im_eq_zero_iff hAq).mpr (hAn.trans hqn.symm)
  have hJBim : (J B').im = 0 := (bishopMobius_im_eq_zero_iff hBq).mpr (hBn.trans hqn.symm)
  let l := (J A').re
  let m := (J B').re
  have hJA : J A' = (l:ℂ) := Complex.ext rfl (by rw [hJAim,Complex.ofReal_im])
  have hJB : J B' = (m:ℂ) := Complex.ext rfl (by rw [hJBim,Complex.ofReal_im])
  have hlm : l ≠ m := by
    intro h
    have hh : J A' = J B' := by rw [hJA,hJB,h]
    have he := congrArg (bishopMobiusInverse X q) hh
    change bishopMobiusInverse X q (bishopMobius X q A') = bishopMobiusInverse X q (bishopMobius X q B') at he
    rw [bishopMobiusInverse_bishopMobius hqX hAq,bishopMobiusInverse_bishopMobius hqX hBq] at he
    exact hAB (e₄.symm.injective he)
  let a := min l m
  let b := max l m
  have hab : a < b := by
    rcases lt_or_gt_of_ne hlm with h|h
    · simpa [a,b,min_eq_left h.le,max_eq_right h.le] using h
    · simpa [a,b,min_eq_right h.le,max_eq_left h.le] using h
  have horder : (J A' = (a:ℂ) ∧ J B' = (b:ℂ)) ∨ (J A' = (b:ℂ) ∧ J B' = (a:ℂ)) := by
    rcases lt_or_gt_of_ne hlm with h|h
    · exact Or.inl ⟨by simpa [a,min_eq_left h.le] using hJA,by simpa [b,max_eq_right h.le] using hJB⟩
    · exact Or.inr ⟨by simpa [b,max_eq_left h.le] using hJA,by simpa [a,min_eq_right h.le] using hJB⟩
  have hg0 : g 0 = A' := congrArg e₄.symm h0
  have hg1 : g 1 = B' := congrArg e₄.symm h1
  have hgin (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : ‖g s-X‖ < clearance P x := by
    have hz := rootLensArc_interior_mem hc u hs
    have hz' : e₄.symm (rootLensArc c u s) ∈ ball (1/2:ℂ) (1/2) := by
      rw [mem_ball,← e₄.isometry.dist_eq,e₄.apply_symm_apply]
      exact hz
    have he := rootExplicit_mem_ball hAX t hz'
    change ‖e₄.symm (M (rootLensArc c u s))-X‖ < _
    rw [hM,← hAn]
    exact (by simpa only [mem_ball,dist_eq_norm] using he)
  have hgreg (s : ℝ) (hs : s ∈ interval) : g s ≠ q := by
    rcases eq_or_lt_of_le hs.1 with h|h
    · rw [← h,hg0]; exact hAq
    rcases lt_or_eq_of_le hs.2 with h'|h'
    · intro he; have hi := hgin s ⟨h,h'⟩; rw [he,hqn] at hi; exact (lt_irrefl _ hi)
    · rw [h',hg1]; exact hBq
  have hfcont : ContinuousOn f interval := by
    have hgcont : ContinuousOn g interval := e₄.symm.continuous.comp_continuousOn (H.1 u).1.1
    have hjcont : ContinuousOn J ({q}ᶜ : Set ℂ) := by
      change ContinuousOn (fun v : ℂ => -I * (((v-X)+(q-X))/(v-q))) ({q}ᶜ : Set ℂ)
      apply continuousOn_const.mul
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro v hv; exact sub_ne_zero.mpr (by simpa using hv)
    exact hjcont.comp hgcont (fun s hs => by simpa using hgreg s hs)
  have hfend : (f 0 = (a:ℂ) ∧ f 1 = (b:ℂ)) ∨ (f 0 = (b:ℂ) ∧ f 1 = (a:ℂ)) := by
    simpa only [f,Function.comp_apply,hg0,hg1] using horder
  have hfsub : f '' Ioo (0:ℝ) 1 ⊆ halfPlaneBentArc a b α '' Ioo 0 1 := by
    rintro _ ⟨s,hs,rfl⟩
    let z := e₄.symm (rootLensArc c u s)
    have hz : z ∈ ball (1/2:ℂ) (1/2) := by
      rw [mem_ball,← e₄.isometry.dist_eq,e₄.apply_symm_apply]
      exact rootLensArc_interior_mem hc u hs
    have hz1 : z ≠ 1 := by
      intro he
      have hh := congrArg Complex.re he
      have hzre : z.re = s := by simp [z, rootLensArc, Complex.orthonormalBasisOneI]
      rw [hzre] at hh
      exact hs.2.ne (by simpa using hh)
    have hg : g s = rootExplicitComplex X A' t z := hM _
    have hgs := hgreg s (mem_Icc_of_Ioo hs)
    have hBg : B' ≠ g s := by intro he; have hi := hgin s hs; rw [← he,hBn] at hi; exact (lt_irrefl _ hi)
    have him : 0 < (f s).im := (bishopMobius_im_pos_iff hgs).mpr (by rw [hqn]; exact hgin s hs)
    have hratio := rootExplicit_ratio hAX hqX hAq hBq hBi (show q = bishopMobiusInverse X A' (r:ℂ) from rfl)
      (rootExplicit_den_ne t (ball_subset_closedBall hz)) hz1 (by rwa [← hg]) (by rwa [← hg])
    change (J (rootExplicitComplex X A' t z)-J A')/(J B'-J (rootExplicitComplex X A' t z)) = _ at hratio
    rw [← hg,show r-t = k by dsimp [r]; ring] at hratio
    let ρ := I*(k:ℂ)*(z/(1-z))
    have hρ := rootReference_rotated_ray₄ hα hαπ u hs
    change 0 < ρ.re ∧ Real.cos α * |ρ.im| = Real.sin α*ρ.re at hρ
    apply root_sorted_ray₄ hab hα hαπ him hρ.1 hρ.2
    change (J (g s)-(a:ℂ))/((b:ℂ)-J (g s)) = ρ ∨ _
    rcases horder with h|h
    · exact Or.inl (by rwa [h.1,h.2] at hratio)
    · apply Or.inr
      have he : (J (g s)-(b:ℂ))/((a:ℂ)-J (g s)) = ρ := by
        simpa only [h.1,h.2,ρ] using hratio
      rw [← he]
      exact root_ratio_reverse₄ (b:ℂ) (a:ℂ) (J (g s))
  have hfe := root_cap_image_eq₄ hab hα hαπ hfcont hfend hfsub
  have himage : cutInterior γ = cutInterior (planeBentCrosscut X q a b α) := by
    apply Subset.antisymm
    · rintro _ ⟨s,hs,rfl⟩
      have hfmem : f s ∈ halfPlaneBentArc a b α '' Ioo (0:ℝ) 1 := by
        rw [← hfe]; exact ⟨s,hs,rfl⟩
      obtain ⟨v,hv,he⟩ := hfmem
      refine ⟨v,hv,?_⟩
      change e₄ (bishopMobiusInverse X q (halfPlaneBentArc a b α v)) = γ s
      rw [he]
      change e₄ (bishopMobiusInverse X q (bishopMobius X q (g s))) = γ s
      rw [bishopMobiusInverse_bishopMobius hqX (hgreg s (mem_Icc_of_Ioo hs))]
      exact e₄.apply_symm_apply _
    · rintro _ ⟨v,hv,rfl⟩
      have hv' : halfPlaneBentArc a b α v ∈ f '' Ioo (0:ℝ) 1 := by rw [hfe]; exact ⟨v,hv,rfl⟩
      obtain ⟨s,hs,he⟩ := hv'
      refine ⟨s,hs,?_⟩
      change γ s = e₄ (bishopMobiusInverse X q (halfPlaneBentArc a b α v))
      rw [← he]
      change γ s = e₄ (bishopMobiusInverse X q (bishopMobius X q (g s)))
      rw [bishopMobiusInverse_bishopMobius hqX (hgreg s (mem_Icc_of_Ioo hs))]
      exact (e₄.apply_symm_apply _).symm
  rcases horder with h|h
  · refine ⟨q,A',B',a,b,hqX,hAq,hBq,hab,h.1,h.2,?_,?_,hqn,himage⟩
    · have hAA : e₄ A' = A := by dsimp only [A']; exact e₄.apply_symm_apply A
      rw [hAA]
      exact hA.1
    · have hBB : e₄ B' = B := by dsimp only [B']; exact e₄.apply_symm_apply B
      rw [hBB]
      exact hB.1
  · refine ⟨q,B',A',a,b,hqX,hBq,hAq,hab,h.2,h.1,?_,?_,hqn,himage⟩
    · have hBB : e₄ B' = B := by dsimp only [B']; exact e₄.apply_symm_apply B
      rw [hBB]
      exact hB.1
    · have hAA : e₄ A' = A := by dsimp only [A']; exact e₄.apply_symm_apply A
      rw [hAA]
      exact hA.1

/-- The existing bent-cut normalization theorem supplies precisely the
same M and κ used for all positive-depth cuts. -/
theorem exists_normalized_rootLens_edge₄ {P : Set Plane} {x A B : Plane} {α t : ℝ} {D : ℝ≥0}
    (hα : 0 < α) (hαπ : α < Real.pi/2) (hR : 0 < clearance P x)
    (hA : A ∈ medialContacts P x) (hB : B ∈ medialContacts P x) (hAB : A ≠ B)
    (H : IsRootLensComponentFor P (Real.tan α/2) x A B D
      (fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm x)) (e₄.symm A*I) t I)) (u : Bool) :
    let M := fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm x)) (e₄.symm A*I) t I
    ∃ σ : Curve, IsCrosscut P σ ∧ Nonempty (NormalizedCut P σ (Real.pi^2/(2*α)) (Real.sin α)) ∧
      cutInterior σ = cutInterior (M ∘ rootLensArc (Real.tan α/2) u) := by
  intro M
  obtain ⟨q,z,w,a,b,hq,hz,hw,hab,ha,hb,hzF,hwF,hn,he⟩ := rootLens_edge_bent_image₄ hα hαπ hR hA hB hAB H u
  have hD : ball (e₄ (e₄.symm x)) ‖q-e₄.symm x‖ ⊆ P := by
    rw [e₄.apply_symm_apply,hn]; exact ball_clearance_subset P x
  obtain ⟨σ,hσ,hnorm,him⟩ := exists_normalized_planeBentCrosscut hq hz hw hab hα hαπ ha hb hzF hwF hD
  exact ⟨σ,hσ,hnorm,him.trans he.symm⟩

end
end Mo510489
