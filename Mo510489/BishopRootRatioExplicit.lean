import Mo510489.BishopSideBridge

/-! # Exact root chart ratio, without an auxiliary circle test point.
Candidate proofs: not yet checked by the Lean kernel in this environment. -/
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 1000000

private noncomputable abbrev e₂ := Complex.orthonormalBasisOneI.repr

/-- This is exactly the complex map used by `rootLens_component_with_angle`. -/
def rootExplicitComplex (X A : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  ((A*t-2*I*(A-X))*z+A*I)/((t:ℂ)*z+I)

private theorem real_add_I_ne_zero₂ (t : ℝ) : (t:ℂ)+I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi

/-- The denominator is nonzero on the whole reference disk, including tips. -/
theorem rootExplicit_den_ne (t : ℝ) {z : ℂ} (hz : z ∈ closedBall (1/2:ℂ) (1/2)) :
    (t:ℂ)*z+I ≠ 0 := by
  have hnorm : ‖z-(1/2:ℂ)‖ ≤ 1/2 := by simpa only [mem_closedBall,dist_eq_norm] using hz
  have hpower : ‖z-(1/2:ℂ)‖^2 = ‖z‖^2-z.re+1/4 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      show ((1/2:ℂ)).re = 1/2 by norm_num,show ((1/2:ℂ)).im = 0 by norm_num,sub_zero]
    ring
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hnorm
  intro he
  by_cases ht : t = 0
  · simp [ht] at he
  · have hre : t*z.re = 0 := by simpa [Complex.mul_re] using congrArg Complex.re he
    have hzre := (mul_eq_zero.mp hre).resolve_left ht
    have hz' : z = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg z])
    simp [hz'] at he

theorem rootExplicit_eq_sub {X A : ℂ} {t : ℝ} {z : ℂ} (hd : (t:ℂ)*z+I ≠ 0) :
    rootExplicitComplex X A t z = A-2*I*(A-X)*z/((t:ℂ)*z+I) := by
  unfold rootExplicitComplex
  field_simp [hd] <;> ring

theorem rootExplicit_one (X A : ℂ) (t : ℝ) :
    rootExplicitComplex X A t 1 = bishopMobiusInverse X A (t:ℂ) := by
  rw [rootExplicit_eq_sub (by simpa using real_add_I_ne_zero₂ t)]
  simp [bishopMobiusInverse]

/-- Exact physical ratio of the two contact differences. No sign is discarded. -/
theorem bishopMobius_endpointRatio_public {X q A B z : ℂ} (hq : q ≠ X)
    (ha : A ≠ q) (hb : B ≠ q) (hz : z ≠ q) (hB : B ≠ z) :
    (bishopMobius X q z-bishopMobius X q A)/(bishopMobius X q B-bishopMobius X q z) =
      ((z-A)/(B-z))*((B-q)/(A-q)) := by
  have hsub {s t : ℂ} (hs : s ≠ q) (ht : t ≠ q) :
      bishopMobius X q s - bishopMobius X q t =
        (2*I*(q-X))*(s-t)/((s-q)*(t-q)) := by
    rw [bishopMobius_eq_inv hs,bishopMobius_eq_inv ht]
    field_simp [sub_ne_zero.mpr hs,sub_ne_zero.mpr ht] <;> ring
  rw [hsub hz ha,hsub hb hz]
  field_simp [I_ne_zero,sub_ne_zero.mpr hq,sub_ne_zero.mpr ha,sub_ne_zero.mpr hb,
    sub_ne_zero.mpr hz,sub_ne_zero.mpr hB] <;> ring

/-- In the original ordered contact coordinates, the root chart sends the
reference endpoint ratio to `I*(r-t)` times that ratio. Here `r` is the
real coordinate of the new pole in the chart at the first contact. -/
theorem rootExplicit_ratio {X A B S z : ℂ} {t r : ℝ}
    (hAX : A ≠ X) (hSX : S ≠ X) (hAS : A ≠ S) (hBS : B ≠ S)
    (hB : B = bishopMobiusInverse X A (t:ℂ))
    (hS : S = bishopMobiusInverse X A (r:ℂ))
    (hd : (t:ℂ)*z+I ≠ 0) (hz1 : z ≠ 1)
    (hzS : rootExplicitComplex X A t z ≠ S)
    (hzB : B ≠ rootExplicitComplex X A t z) :
    let w := bishopMobius X S (rootExplicitComplex X A t z)
    (w-bishopMobius X S A)/(bishopMobius X S B-w) = I*((r-t:ℝ):ℂ)*(z/(1-z)) := by
  dsimp only
  rw [bishopMobius_endpointRatio_public hSX hAS hBS hzS hzB]
  let K := 2*I*(A-X)
  let d := (t:ℂ)*z+I
  have hK : K ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (sub_ne_zero.mpr hAX)
  have ht := real_add_I_ne_zero₂ t
  have hr := real_add_I_ne_zero₂ r
  have hz : 1-z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hM : rootExplicitComplex X A t z = A-K*z/d := rootExplicit_eq_sub hd
  have hB' : B = A-K/((t:ℂ)+I) := hB
  have hS' : S = A-K/((r:ℂ)+I) := hS
  rw [hM,hB',hS']
  have h₁ : A-K*z/d-A = -K*z/d := by
    have hd' : d ≠ 0 := hd
    field_simp [hd'] <;> ring
  have h₂ : A-K/((t:ℂ)+I)-(A-K*z/d) = -K*I*(1-z)/(((t:ℂ)+I)*d) := by
    dsimp [d]
    field_simp [hd,ht] <;> ring
  have h₃ : A-K/((t:ℂ)+I)-(A-K/((r:ℂ)+I)) =
      K*((t-r:ℝ):ℂ)/(((t:ℂ)+I)*((r:ℂ)+I)) := by
    push_cast
    field_simp [ht,hr] <;> ring
  have h₄ : A-(A-K/((r:ℂ)+I)) = K/((r:ℂ)+I) := by abel
  rw [h₁,h₂,h₃,h₄]
  have hd' : d ≠ 0 := hd
  have hleft : (-K*z/d)/(-K*I*(1-z)/(((t:ℂ)+I)*d)) =
      ((t:ℂ)+I)*z/(I*(1-z)) := by
    field_simp [hd',ht,hK,hz,I_ne_zero] <;> ring
  have hright : (K*((t-r:ℝ):ℂ)/(((t:ℂ)+I)*((r:ℂ)+I)))/(K/((r:ℂ)+I)) =
      ((t-r:ℝ):ℂ)/((t:ℂ)+I) := by
    field_simp [ht,hr,hK] <;> ring
  rw [hleft,hright]
  push_cast
  have hrot : ((t:ℂ)-(r:ℂ))/I = I*((r:ℂ)-(t:ℂ)) := by
    apply (div_eq_iff I_ne_zero).2
    calc
      _ = (-1:ℂ)*((r:ℂ)-(t:ℂ)) := by ring
      _ = _ := by rw [← Complex.I_sq]; ring
  calc
    _ = (((t:ℂ)-(r:ℂ))/I)*(z/(1-z)) := by
      field_simp [ht,hz,I_ne_zero] <;> ring
    _ = _ := by rw [hrot]

/-- Two elementary ratio coordinate formulas, used for the reference lens
and for the branch chart. -/
theorem branchRatio_re {a b : ℝ} {w : ℂ} :
    ((w-(a:ℂ))/((b:ℂ)-w)).re =
      ((w.re-a)*(b-w.re)-w.im^2)/normSq ((b:ℂ)-w) := by
  rw [Complex.div_re]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,zero_sub]
  ring

theorem branchRatio_im {a b : ℝ} {w : ℂ} :
    ((w-(a:ℂ))/((b:ℂ)-w)).im = (b-a)*w.im/normSq ((b:ℂ)-w) := by
  rw [Complex.div_im]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,zero_sub]
  ring

/-- Convert the reference polynomial into a division-free sector condition. -/
theorem rootReference_ratio_sector {α : ℝ} {z : ℂ}
    (hα : 0 < α) (hαπ : α < Real.pi/2) (hz : z ≠ 1)
    (h : Real.tan α*|z.im| ≤ z.re*(1-z.re)-z.im^2) :
    Real.sin α*|(z/(1-z)).im| ≤ Real.cos α*(z/(1-z)).re := by
  have hc := Real.cos_pos_of_mem_Ioo (show α ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],hαπ⟩)
  have hd := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz.symm)
  have hr : (z/(1-z)).re = (z.re*(1-z.re)-z.im^2)/normSq (1-z) := by
    simpa using (branchRatio_re (a := 0) (b := 1) (w := z))
  have hi : (z/(1-z)).im = z.im/normSq (1-z) := by
    simpa using (branchRatio_im (a := 0) (b := 1) (w := z))
  rw [Real.tan_eq_sin_div_cos] at h
  have h' := mul_le_mul_of_nonneg_left h hc.le
  have h'' : Real.sin α*|z.im| ≤ Real.cos α*(z.re*(1-z.re)-z.im^2) := by
    calc
      _ = Real.cos α*(Real.sin α/Real.cos α*|z.im|) := by field_simp [hc.ne']
      _ ≤ _ := h'
  rw [hr,hi,abs_div,abs_of_nonneg hd.le,← mul_div_assoc,← mul_div_assoc]
  exact (div_le_div_iff_of_pos_right hd).mpr h''

/-- Rotation by a purely imaginary scalar gives an absolute sector inequality;
its orientation is recovered later from the sign of the branch ratio. -/
theorem rootRatio_rotate_sector {s c k : ℝ} {ρ : ℂ}
    (h : s*|ρ.im| ≤ c*|ρ.re|) :
    s*|(I*(k:ℂ)*ρ).re| ≤ c*|(I*(k:ℂ)*ρ).im| := by
  have hre : (I*(k:ℂ)*ρ).re = -(k*ρ.im) := by simp [Complex.mul_re,Complex.mul_im]
  have him : (I*(k:ℂ)*ρ).im = k*ρ.re := by simp [Complex.mul_re,Complex.mul_im]
  rw [hre,him,abs_neg,abs_mul,abs_mul]
  calc
    _ = |k| * (s*|ρ.im|) := by ring
    _ ≤ |k| * (c*|ρ.re|) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

/-- Swapping the two endpoints replaces the ratio by its inverse. The
absolute sector is invariant, including the zero case. -/
theorem ratio_sector_inv {s c : ℝ} {ρ : ℂ}
    (h : s*|ρ.re| ≤ c*|ρ.im|) : s*|(ρ⁻¹).re| ≤ c*|(ρ⁻¹).im| := by
  by_cases hρ : ρ = 0
  · simp [hρ]
  have hd := Complex.normSq_pos.mpr hρ
  have hre : (ρ⁻¹).re = ρ.re/normSq ρ := by
    rw [← one_div,Complex.div_re]
    simp
  have him : (ρ⁻¹).im = -ρ.im/normSq ρ := by
    rw [← one_div,Complex.div_im]
    simp [neg_div] <;> ring
  rw [hre,him,abs_div,abs_div,abs_neg,abs_of_nonneg hd.le,← mul_div_assoc,← mul_div_assoc]
  exact (div_le_div_iff_of_pos_right hd).mpr h

/-- Sector exclusion in either ordering of the actual contact endpoints. -/
theorem rootExplicit_sector_of_ratio {α a b k : ℝ} {z w : ℂ}
    (hα : 0 < α) (hαπ : α < Real.pi/2) (hab : a < b)
    (hz : z ≠ 1) (hw : 0 < w.im)
    (href : Real.tan α*|z.im| ≤ z.re*(1-z.re)-z.im^2)
    (hratio : ((w-(a:ℂ))/((b:ℂ)-w)) = I*(k:ℂ)*(z/(1-z)) ∨
      ((w-(a:ℂ))/((b:ℂ)-w)) = (I*(k:ℂ)*(z/(1-z)))⁻¹) :
    orientedTopBarrier a b α w ≤ 0 := by
  have hc := Real.cos_pos_of_mem_Ioo (show α ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],hαπ⟩)
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have href' := rootReference_ratio_sector hα hαπ hz href
  have href'' := href'.trans (mul_le_mul_of_nonneg_left (le_abs_self ((z/(1-z)).re)) hc.le)
  have hrot := rootRatio_rotate_sector (k := k) href''
  let η := (w-(a:ℂ))/((b:ℂ)-w)
  have hη : Real.sin α*|η.re| ≤ Real.cos α*|η.im| := by
    rcases hratio with h|h
    · simpa only [η,h] using hrot
    · simpa only [η,h] using ratio_sector_inv hrot
  have hwb : w ≠ (b:ℂ) := fun h => hw.ne' (by rw [h,Complex.ofReal_im])
  have him : 0 < η.im := by
    dsimp only [η]
    rw [branchRatio_im]
    exact div_pos (mul_pos (sub_pos.mpr hab) hw) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hwb.symm))
  rw [abs_of_pos him] at hη
  by_contra! hpos
  have hbad := orientedTopBarrier_pos_ratio hα hαπ hwb hpos
  exact root_lens_sector_excludes_outgoing hs hc hbad hη

/-- The explicit root chart sends the reference open disk into its support
 disk. This proof is independent of the private lemmas in RootLensChart. -/
theorem rootExplicit_mem_ball {X A : ℂ} (hAX : A ≠ X) (t : ℝ) {z : ℂ}
    (hz : z ∈ ball (1/2:ℂ) (1/2)) :
    rootExplicitComplex X A t z ∈ ball X ‖A-X‖ := by
  let d := (t:ℂ)*z+I
  have hd : d ≠ 0 := rootExplicit_den_ne t (ball_subset_closedBall hz)
  have hval : rootExplicitComplex X A t z-X = (A-X)*((d-2*I*z)/d) := by
    rw [rootExplicit_eq_sub hd]
    change A-2*I*(A-X)*z/d-X = _
    field_simp [hd] <;> ring
  have hp : ‖d‖^2-‖d-2*I*z‖^2 = 4*(z.re-‖z‖^2) := by
    dsimp [d]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num]
    ring
  have hpower : ‖z-(1/2:ℂ)‖^2 = ‖z‖^2-z.re+1/4 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      show ((1/2:ℂ)).re = 1/2 by norm_num,show ((1/2:ℂ)).im = 0 by norm_num,sub_zero]
    ring
  have hn : ‖z-(1/2:ℂ)‖ < 1/2 := by simpa only [mem_ball,dist_eq_norm] using hz
  have hsq := (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr hn
  have hlt : ‖d-2*I*z‖ < ‖d‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [hp,hpower,hsq]
  rw [mem_ball,dist_eq_norm,hval,norm_mul,norm_div]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr (sub_ne_zero.mpr hAX))
    ((div_lt_one (norm_pos_iff.mpr hd)).mpr hlt)

/-- Actual complex chart: the original t is retained, and r is computed from
 the actual safe pole S. The ordered contact coordinates may be reversed. -/
theorem rootExplicit_actual_sector {X A B S z : ℂ} {t α a b : ℝ}
    (hα : 0 < α) (hαπ : α < Real.pi/2) (hab : a < b)
    (hAX : A ≠ X) (hAS : A ≠ S) (hBS : B ≠ S)
    (hBn : ‖B-X‖ = ‖A-X‖) (hSn : ‖S-X‖ = ‖A-X‖)
    (hB : rootExplicitComplex X A t 1 = B)
    (hz : z ∈ ball (1/2:ℂ) (1/2))
    (href : Real.tan α*|z.im| ≤ z.re*(1-z.re)-z.im^2)
    (horder : (bishopMobius X S A = (a:ℂ) ∧ bishopMobius X S B = (b:ℂ)) ∨
      (bishopMobius X S A = (b:ℂ) ∧ bishopMobius X S B = (a:ℂ))) :
    orientedTopBarrier a b α (bishopMobius X S (rootExplicitComplex X A t z)) ≤ 0 := by
  let Z := rootExplicitComplex X A t z
  have hZX : ‖Z-X‖ < ‖A-X‖ := by
    simpa only [mem_ball,dist_eq_norm,Z] using rootExplicit_mem_ball hAX t hz
  have hSX : S ≠ X := by
    intro h
    rw [h,sub_self,norm_zero] at hSn
    exact hAX (sub_eq_zero.mp (norm_eq_zero.mp hSn.symm))
  have hZS : Z ≠ S := fun h => hZX.ne (h ▸ hSn)
  have hBZ : B ≠ Z := fun h => hZX.ne (h ▸ hBn)
  have him : 0 < (bishopMobius X S Z).im :=
    (bishopMobius_im_pos_iff hZS).mpr (hSn.symm ▸ hZX)
  have hz1 : z ≠ 1 := by
    intro he
    rw [he,mem_ball,dist_eq_norm,show (1:ℂ)-1/2=1/2 by ring] at hz
    norm_num at hz
  let r := (bishopMobius X A S).re
  have hr : (r:ℂ) = bishopMobius X A S := Complex.ext rfl (by
    rw [Complex.ofReal_im]
    exact ((bishopMobius_im_eq_zero_iff hAS.symm).mpr hSn).symm)
  have hS : S = bishopMobiusInverse X A (r:ℂ) := by
    rw [hr,bishopMobiusInverse_bishopMobius hAX hAS.symm]
  have hratio := rootExplicit_ratio hAX hSX hAS hBS (hB.symm.trans (rootExplicit_one X A t))
    hS (rootExplicit_den_ne t (ball_subset_closedBall hz)) hz1 hZS hBZ
  change (bishopMobius X S Z-bishopMobius X S A)/(bishopMobius X S B-bishopMobius X S Z) = _ at hratio
  apply rootExplicit_sector_of_ratio hα hαπ hab hz1 him href (k := r-t)
  rcases horder with h|h
  · exact Or.inl (by rwa [h.1,h.2] at hratio)
  · apply Or.inr
    rw [h.1,h.2] at hratio
    rw [← hratio]
    rw [inv_div]
    -- Both numerator and denominator are reversed; the two signs cancel.
    rw [show (bishopMobius X S Z-(a:ℂ)) = -((a:ℂ)-bishopMobius X S Z) by ring,
      show ((b:ℂ)-bishopMobius X S Z) = -(bishopMobius X S Z-(b:ℂ)) by ring,neg_div_neg_eq]

/-- The exact protected set used by the original `rootLens_after_all_stops`
 is excluded from an outgoing signed cap, not just the open lens. -/
theorem rootLens_actual_protected_barrier {P : Set Plane} {x A B s : Plane}
    {α a b t : ℝ} {D : ℝ≥0}
    (hα : 0 < α) (hαπ : α < Real.pi/2) (hab : a < b)
    (hA : A ∈ medialContacts P x) (hB : B ∈ medialContacts P x)
    (hR : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x))
    (hAS : A ≠ s) (hBS : B ≠ s)
    (horder : (bishopMobius (e₂.symm x) (e₂.symm s) (e₂.symm A) = (a:ℂ) ∧
        bishopMobius (e₂.symm x) (e₂.symm s) (e₂.symm B) = (b:ℂ)) ∨
      (bishopMobius (e₂.symm x) (e₂.symm s) (e₂.symm A) = (b:ℂ) ∧
        bishopMobius (e₂.symm x) (e₂.symm s) (e₂.symm B) = (a:ℂ))) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e₂.symm A*t-2*I*(e₂.symm A-e₂.symm x)) (e₂.symm A*I) t I
    IsRootLensComponentFor P c x A B D M →
      ∀ w ∈ M '' rootLens c ∪ cutUnion (rootLensCuts M c),
        w ∈ ball x (clearance P x) ∧
          orientedTopBarrier a b α (bishopMobius (e₂.symm x) (e₂.symm s) (e₂.symm w)) ≤ 0 := by
  intro c M H w hw
  have hc : 0 < c := div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hα hαπ) (by norm_num)
  have hA' : ‖e₂.symm A-e₂.symm x‖ = clearance P x := by
    rw [← dist_eq_norm,e₂.symm.isometry.dist_eq]; exact mem_sphere.mp hA.2
  have hB' : ‖e₂.symm B-e₂.symm x‖ = clearance P x := by
    rw [← dist_eq_norm,e₂.symm.isometry.dist_eq]; exact mem_sphere.mp hB.2
  have hs' : ‖e₂.symm s-e₂.symm x‖ = clearance P x := by
    rw [← dist_eq_norm,e₂.symm.isometry.dist_eq]; exact mem_sphere.mp hs
  have hAX : e₂.symm A ≠ e₂.symm x := sub_ne_zero.mp
    (norm_ne_zero_iff.mp (hA'.trans_gt hR).ne')
  have hM (u : Plane) : e₂.symm (M u) = rootExplicitComplex (e₂.symm x) (e₂.symm A) t (e₂.symm u) := by
    simp only [M,fractionalLinearPlane,e₂.symm_apply_apply,rootExplicitComplex]
  have hEnd : rootExplicitComplex (e₂.symm x) (e₂.symm A) t 1 = e₂.symm B := by
    have h := (H.1 true).2.2
    simp only [Function.comp_apply,(rootLensArc_start_end hc true).2] at h
    have he := hM (e₂ 1)
    rw [h,e₂.symm_apply_apply] at he
    exact he.symm
  have aux (u : Plane) (hu : u ∈ ball (e₂ (1/2)) (1/2))
      (hineq : Real.tan α*|(e₂.symm u).im| ≤ (e₂.symm u).re*(1-(e₂.symm u).re)-(e₂.symm u).im^2) :
      M u ∈ ball x (clearance P x) ∧
        orientedTopBarrier a b α (bishopMobius (e₂.symm x) (e₂.symm s) (e₂.symm (M u))) ≤ 0 := by
    have huz : e₂.symm u ∈ ball (1/2:ℂ) (1/2) := by
      rw [mem_ball,← e₂.isometry.dist_eq,e₂.apply_symm_apply]; exact hu
    constructor
    · rw [mem_ball,← e₂.symm.isometry.dist_eq,dist_eq_norm,hM,← hA']
      exact (by simpa only [mem_ball,dist_eq_norm] using rootExplicit_mem_ball hAX t huz)
    · rw [hM]
      exact rootExplicit_actual_sector hα hαπ hab hAX (fun h => hAS (e₂.symm.injective h))
        (fun h => hBS (e₂.symm.injective h)) (hB'.trans hA'.symm) (hs'.trans hA'.symm) hEnd huz hineq horder
  rcases hw with ⟨u,hu,rfl⟩ | hw
  · apply aux u (rootLens_subset_refDisk hc hu)
    have h := reference_lens_strict_polynomial hc hu
    dsimp only at h
    have he : 2*c = Real.tan α := by dsimp [c]; ring
    rw [he] at h
    exact h.le
  · obtain ⟨γ,hγ,hwγ⟩ := mem_iUnion₂.mp hw
    obtain ⟨v,rfl⟩ := hγ
    obtain ⟨u,hu,rfl⟩ := hwγ
    apply aux _ (rootLensArc_interior_mem hc v hu)
    have h := reference_lens_arc_polynomial hc v hu
    dsimp only at h
    have he : 2*c = Real.tan α := by dsimp [c]; ring
    rw [he] at h
    exact h.le

end
end Mo510489
