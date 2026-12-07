import Mo510489.BishopRootNormalization
import Mo510489.BishopExactGapExtraction

/-! Match an actual root branch pole, rather than the auxiliary R4 pole.
Candidate, not kernel checked in this environment. -/
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
private noncomputable abbrev e₄ := Complex.orthonormalBasisOneI.repr

private theorem root_ratio_reverse₁₀ (A B w : ℂ) :
    ((w-B)/(A-w)) = ((w-A)/(B-w))⁻¹ := by
  rw [inv_div]
  rw [show w-B = -(B-w) by ring, show A-w = -(w-A) by ring, neg_div_neg_eq]

private theorem root_ratio_coords_inv₁₀ (ρ : ℂ) :
    (ρ⁻¹).re = ρ.re / normSq ρ ∧ (ρ⁻¹).im = -ρ.im / normSq ρ := by
  constructor
  · rw [← one_div,Complex.div_re]; simp
  · rw [← one_div,Complex.div_im]; simp [neg_div] <;> ring

private theorem root_sorted_ray₁₀ {a b α : ℝ} (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi/2)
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
    · rw [h,(root_ratio_coords_inv₁₀ ρ).1,(root_ratio_coords_inv₁₀ ρ).2,abs_div,abs_neg,
        abs_of_nonneg (Complex.normSq_nonneg ρ),← mul_div_assoc,← mul_div_assoc,hline]
  rw [abs_of_pos hi] at hη
  exact (mem_halfPlaneBentArc_image_iff hab hα hαπ).mpr ⟨hw,hη⟩

/-- Any non-contact support-circle pole selects one of the two raw root
edges, with the ordered contact coordinates supplied by its branch chart. -/
theorem rootLens_edge_at_given_pole₁₀ {P : Set Plane} {x A B : Plane} {α t a b : ℝ} {D : ℝ≥0}
    (hα : 0 < α) (hαπ : α < Real.pi/2) (hR : 0 < clearance P x)
    (hA : A ∈ medialContacts P x) (hB : B ∈ medialContacts P x)
    (H : IsRootLensComponentFor P (Real.tan α/2) x A B D
      (fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm x)) (e₄.symm A*I) t I))
    (q : ℂ) (hqnorm : ‖q-e₄.symm x‖ = clearance P x)
    (hAq : e₄.symm A ≠ q) (hBq : e₄.symm B ≠ q) (hab : a < b)
    (horder0 : (bishopMobius (e₄.symm x) q (e₄.symm A) = (a:ℂ) ∧
      bishopMobius (e₄.symm x) q (e₄.symm B) = (b:ℂ)) ∨
      (bishopMobius (e₄.symm x) q (e₄.symm A) = (b:ℂ) ∧
      bishopMobius (e₄.symm x) q (e₄.symm B) = (a:ℂ))) :
    let M := fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm x)) (e₄.symm A*I) t I
    ∃ u : Bool, cutInterior (M ∘ rootLensArc (Real.tan α/2) u) =
      cutInterior (planeBentCrosscut (e₄.symm x) q a b α) := by
  intro M
  let X := e₄.symm x
  let A' := e₄.symm A
  let B' := e₄.symm B
  let c := Real.tan α/2
  let r := (bishopMobius X A' q).re
  let u : Bool := if r < t then true else false
  let k : ℝ := if u then -1 else 1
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
  have hqn : ‖q-X‖ = clearance P x := hqnorm
  have hqX : q ≠ X := by intro h; rw [h,sub_self,norm_zero] at hqn; linarith
  have hJq : bishopMobius X A' q = (r:ℂ) := by
    refine Complex.ext ?_ ?_
    · simp only [r, Complex.ofReal_re]
    · rw [Complex.ofReal_im]
      exact (bishopMobius_im_eq_zero_iff hAq.symm).mpr (hqn.trans hAn.symm)
  have hqi : q = bishopMobiusInverse X A' (r:ℂ) := by
    rw [← hJq,bishopMobiusInverse_bishopMobius hAX hAq.symm]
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
  have hrt : r ≠ t := by
    intro he
    apply hBq
    calc B' = bishopMobiusInverse X A' (t:ℂ) := hBi
      _ = bishopMobiusInverse X A' (r:ℂ) := by rw [he]
      _ = q := hqi.symm
  have hsign : r-t = |r-t| * k := by
    by_cases h : r < t
    · have hu : u = true := if_pos h
      rw [show k = -1 by simp [k,hu],abs_of_neg (sub_neg.mpr h)]
      ring
    · have h' : t < r := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hrt)
      have hu : u = false := if_neg h
      rw [show k = 1 by simp [k,hu],abs_of_pos (sub_pos.mpr h'),mul_one]
  have hscale : 0 < |r-t| := abs_pos.mpr (sub_ne_zero.mpr hrt)
  have horder : (J A' = (a:ℂ) ∧ J B' = (b:ℂ)) ∨ (J A' = (b:ℂ) ∧ J B' = (a:ℂ)) := horder0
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
    have hratio := rootExplicit_ratio hAX hqX hAq hBq hBi hqi
      (rootExplicit_den_ne t (ball_subset_closedBall hz)) hz1 (by rwa [← hg]) (by rwa [← hg])
    change (J (rootExplicitComplex X A' t z)-J A')/(J B'-J (rootExplicitComplex X A' t z)) = _ at hratio
    rw [← hg] at hratio
    let ρ₀ := I*(k:ℂ)*(z/(1-z))
    let ρ := I*((r-t:ℝ):ℂ)*(z/(1-z))
    have hρ₀ := rootReference_rotated_ray₄ hα hαπ u hs
    change 0 < ρ₀.re ∧ Real.cos α * |ρ₀.im| = Real.sin α * ρ₀.re at hρ₀
    have hsc : ρ = ((|r-t|:ℝ):ℂ)*ρ₀ := by
      have hcast : ((r-t:ℝ):ℂ) = ((|r-t|:ℝ):ℂ)*(k:ℂ) := by
        exact_mod_cast hsign
      dsimp only [ρ,ρ₀]
      rw [hcast]
      ring
    have hre : ρ.re = |r-t| *ρ₀.re := by rw [hsc]; simp [Complex.mul_re]
    have him' : ρ.im = |r-t| *ρ₀.im := by rw [hsc]; simp [Complex.mul_im]
    have hρ : 0 < ρ.re ∧ Real.cos α * |ρ.im| = Real.sin α*ρ.re := by
      refine ⟨by rw [hre]; exact mul_pos hscale hρ₀.1,?_⟩
      rw [hre,him',abs_mul,abs_of_pos hscale]
      calc
        _ = |r-t| *(Real.cos α*|ρ₀.im|) := by ring
        _ = |r-t| *(Real.sin α*ρ₀.re) := by rw [hρ₀.2]
        _ = _ := by ring
    apply root_sorted_ray₁₀ hab hα hαπ him hρ.1 hρ.2
    change (J (g s)-(a:ℂ))/((b:ℂ)-J (g s)) = ρ ∨ _
    rcases horder with h|h
    · exact Or.inl (by rwa [h.1,h.2] at hratio)
    · apply Or.inr
      have he : (J (g s)-(b:ℂ))/((a:ℂ)-J (g s)) = ρ := by
        simpa only [h.1,h.2,ρ] using hratio
      rw [← he]
      exact root_ratio_reverse₁₀ (b:ℂ) (a:ℂ) (J (g s))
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
  exact ⟨u,himage⟩

variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- The actual tree pole and exact root edge give the same SignedGapChart
interface as a positive stop. This works for every punctured medial branch,
including a branch with an empty first stopping generation. -/
theorem RegularMedialStoppingTree.exists_root_branch_chart₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2)
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B})
    {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm T.root.val)) (e₄.symm A*I) t I))
    (z : ↥(medialAxis P \ {T.root.val})) :
    let M := fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm T.root.val)) (e₄.symm A*I) t I
    ∃ u : Bool, ∃ L : SignedGapChart₂ hp hproper T.root.property z.property α
      (M ∘ rootLensArc (Real.tan α/2) u), L.pole = T.pole T.root (medialBranchOf z) := by
  intro M
  let X := T.root
  let s := T.pole X (medialBranchOf z)
  have hs := T.pole_spec X (medialBranchOf z)
  have hsN := hs.notMem_closed_nearArc hp X.property hproper z
  obtain ⟨m,hm,δ,hδ,hN,hL,hU,_,_⟩ := exists_medialNearArc_rotation hp X.property z.property hproper
  obtain ⟨hab,hgap,hcontacts⟩ := rotatedGap_exact_images₃ hp hproper X.property z.property hs.1 hsN
    ⟨A,B,hpair⟩ hm hδ hN hL hU
  let f := supportCircleRotation (e₄.symm X.val) m
  let a := (bishopMobius (e₄.symm X.val) (e₄.symm s) (f (-δ))).re
  let b := (bishopMobius (e₄.symm X.val) (e₄.symm s) (f δ)).re
  have hA : A ∈ medialContacts P X.val := by rw [hpair]; simp
  have hB : B ∈ medialContacts P X.val := by rw [hpair]; simp
  have hAs : A ≠ s := fun he => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hA.1 (he.symm ▸ hs.1.2)
  have hBs : B ≠ s := fun he => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hB.1 (he.symm ▸ hs.1.2)
  have hr := clearance_pos hp.1 hproper X.property.1
  have horder := root_contact_order₃ hr hs.1.1 hAs hBs hAB hpair hcontacts
  obtain ⟨u,hcut⟩ := rootLens_edge_at_given_pole₁₀ hα hαπ hr hA hB H (e₄.symm s)
    (chart_norm_radius₂ hs.1.1) (fun h => hAs (e₄.symm.injective h))
    (fun h => hBs (e₄.symm.injective h)) hab horder
  exact ⟨u,⟨s,hs.1,fun h => hsN (subset_closure h),a,b,hab,hgap,hcontacts,hcut⟩,rfl⟩

end
end Mo510489
