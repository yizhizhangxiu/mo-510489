import Mo510489.BishopRootLens

/-!
# Sending the reference lens to a two-contact support disk

The fractional linear chart below sends the endpoints 0 and 1 to the actual
contacts. The denominator stays nonzero on the closed reference support disk.
-/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489

private noncomputable abbrev e := Complex.orthonormalBasisOneI.repr
private noncomputable abbrev refCenter := (1/2 : ℂ)

private theorem disk_power (z : ℂ) : ‖z-refCenter‖^2 = ‖z‖^2 - z.re + 1/4 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    show refCenter.re = 1/2 by norm_num [refCenter],show refCenter.im = 0 by norm_num [refCenter],sub_zero]
  ring

private theorem denominator_power (t : ℝ) (z : ℂ) :
    ‖(t:ℂ)*z+Complex.I‖^2 - ‖(t:ℂ)*z+Complex.I-2*Complex.I*z‖^2 =
      4*(z.re-‖z‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num]
  ring

private theorem chart_den_ne (t : ℝ) {z : ℂ} (hz : z ∈ closedBall refCenter (1/2)) :
    (t:ℂ)*z+Complex.I ≠ 0 := by
  have hnorm : ‖z-refCenter‖ ≤ 1/2 := by simpa only [mem_closedBall,dist_eq_norm] using hz
  have hp := disk_power z
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hnorm
  intro he
  by_cases ht : t = 0
  · simp [ht] at he
  · have hre : t*z.re = 0 := by simpa [Complex.mul_re] using congrArg Complex.re he
    have hzre := (mul_eq_zero.mp hre).resolve_left ht
    have hz' : z = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg z])
    simp [hz'] at he

private noncomputable def chartValue (x a : ℂ) (t : ℝ) (z : ℂ) :=
  a - (2*Complex.I*(a-x))*z / ((t:ℂ)*z+Complex.I)

private theorem chart_det (x a : ℂ) (t : ℝ) (ha : a ≠ x) :
    (a*t - 2*Complex.I*(a-x))*Complex.I - (a*Complex.I)*t ≠ 0 := by
  have he : (a*t - 2*Complex.I*(a-x))*Complex.I - (a*Complex.I)*t = 2*(a-x) := by
    linear_combination -2*(a-x)*Complex.I_sq
  rw [he]
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr ha)

private theorem chart_frac (x a : ℂ) (t : ℝ) {z : ℂ} (hden : (t:ℂ)*z+Complex.I ≠ 0) :
    ((a*t-2*Complex.I*(a-x))*z+a*Complex.I)/((t:ℂ)*z+Complex.I) = chartValue x a t z := by
  unfold chartValue
  field_simp
  ring

private theorem chart_inside {x a : ℂ} (ha : a ≠ x) (t : ℝ) {z : ℂ}
    (hz : z ∈ ball refCenter (1/2)) : chartValue x a t z ∈ ball x ‖a-x‖ := by
  let D := (t:ℂ)*z+Complex.I
  have hd : D ≠ 0 := chart_den_ne t (ball_subset_closedBall hz)
  have hval : chartValue x a t z - x = (a-x)*((D - 2*Complex.I*z)/D) := by
    unfold chartValue
    change a - 2*Complex.I*(a-x)*z / D - x = _
    field_simp
    ring
  have hp := denominator_power t z
  have hz' : ‖z-refCenter‖ < 1/2 := by simpa only [mem_ball,dist_eq_norm] using hz
  have hsq := (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr hz'
  have hlt : ‖D-2*Complex.I*z‖ < ‖D‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖D‖^2 - ‖D-2*Complex.I*z‖^2 = _ at hp
    linarith [disk_power z]
  rw [mem_ball,dist_eq_norm,hval,norm_mul,norm_div]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr (sub_ne_zero.mpr ha))
    ((div_lt_one (norm_pos_iff.mpr hd)).mpr hlt)

private theorem frac_injective {α β γ δ z w : ℂ} (hdet : α*δ-β*γ ≠ 0)
    (hz : γ*z+δ ≠ 0) (hw : γ*w+δ ≠ 0)
    (he : (α*z+β)/(γ*z+δ) = (α*w+β)/(γ*w+δ)) : z=w := by
  have h := (div_eq_div_iff hz hw).mp he
  have hp : (α*δ-β*γ)*(z-w) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hdet)

/-- Realize any two distinct contacts of an actual support disk as the
ordered tips of the model. The image lies inside the inscribed disk and
the coordinate map is continuous and injective up to the full disk boundary. -/
theorem exists_rootLens_chart_of_contacts_explicit {P : Set Plane} {x a b : Plane}
    (ha : a ∈ medialContacts P x) (hb : b ∈ medialContacts P x) (hab : a ≠ b) :
    ∃ α β γ δ : ℂ, α*δ-β*γ ≠ 0 ∧
      let M := fractionalLinearPlane α β γ δ
      ContinuousOn M (closedBall (e (1/2)) (1/2)) ∧ InjOn M (closedBall (e (1/2)) (1/2)) ∧
      M 0 = a ∧ M (e 1) = b ∧ MapsTo M (ball (e (1/2)) (1/2)) (ball x (clearance P x)) ∧
      ∃ t : ℝ, α = e.symm a*t-2*Complex.I*(e.symm a-e.symm x) ∧ β = e.symm a*Complex.I ∧ γ = t ∧ δ = Complex.I := by
  let X := e.symm x
  let A := e.symm a
  let B := e.symm b
  have hA : ‖A-X‖ = clearance P x := by rw [← dist_eq_norm,e.symm.isometry.dist_eq]; exact ha.2
  have hB : ‖B-X‖ = clearance P x := by rw [← dist_eq_norm,e.symm.isometry.dist_eq]; exact hb.2
  have hax : A ≠ X := by
    intro he
    have hh : ‖B-X‖ = 0 := by rw [hB,← hA,he,sub_self,norm_zero]
    have hb' := sub_eq_zero.mp (norm_eq_zero.mp hh)
    exact hab (e.symm.injective (he.trans hb'.symm))
  have hba : B ≠ A := fun h => hab (e.symm.injective h.symm)
  let t := (bishopMobius X A B).re
  have ht : (t:ℂ) = bishopMobius X A B := Complex.ext rfl (by
    simp only [Complex.ofReal_im]
    exact ((bishopMobius_im_eq_zero_iff hba).mpr (hB.trans hA.symm)).symm)
  let α := A*t-2*Complex.I*(A-X)
  let β := A*Complex.I
  let M := fractionalLinearPlane α β t Complex.I
  refine ⟨α,β,t,Complex.I,chart_det X A t hax,?_,?_,?_,?_,?_,t,rfl,rfl,rfl,rfl⟩
  · have hh : ContinuousOn (fun z : ℂ => (α*z+β)/((t:ℂ)*z+Complex.I)) (closedBall refCenter (1/2)) :=
      (continuous_const.mul continuous_id |>.add continuous_const).continuousOn.div
      (continuous_const.mul continuous_id |>.add continuous_const).continuousOn
      (fun _ hz => chart_den_ne t hz)
    apply e.continuous.comp_continuousOn
    exact hh.comp e.symm.continuous.continuousOn (fun z hz => by
      change dist (e.symm z) refCenter ≤ _
      rw [← e.isometry.dist_eq (e.symm z) refCenter,e.apply_symm_apply]
      exact hz)
  · intro z hz w hw he
    apply e.symm.injective
    apply frac_injective (chart_det X A t hax) _ _ (e.injective he)
    · apply chart_den_ne
      change dist (e.symm z) refCenter ≤ _
      rw [← e.isometry.dist_eq (e.symm z) refCenter,e.apply_symm_apply]
      exact hz
    · apply chart_den_ne
      change dist (e.symm w) refCenter ≤ _
      rw [← e.isometry.dist_eq (e.symm w) refCenter,e.apply_symm_apply]
      exact hw
  · change e ((α*e.symm 0+β)/((t:ℂ)*e.symm 0+Complex.I)) = a
    rw [map_zero,mul_zero,mul_zero,zero_add,zero_add]
    change e (A*Complex.I/Complex.I) = a
    rw [mul_div_cancel_right₀ _ Complex.I_ne_zero,e.apply_symm_apply]
  · change e ((α*e.symm (e 1)+β)/((t:ℂ)*e.symm (e 1)+Complex.I)) = b
    rw [e.symm_apply_apply]
    have hn : (t:ℂ)*1+Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
    rw [chart_frac X A t hn]
    have h := bishopMobiusInverse_bishopMobius hax hba
    dsimp [chartValue]
    rw [mul_one,mul_one,ht]
    change e (bishopMobiusInverse X A (bishopMobius X A B)) = b
    rw [h,e.apply_symm_apply]
  · intro z hz
    have hz' : e.symm z ∈ ball refCenter (1/2) := by
      rw [mem_ball,← e.isometry.dist_eq (e.symm z) refCenter,e.apply_symm_apply]
      exact hz
    have hh := chart_inside hax t hz'
    change dist (e ((α*e.symm z+β)/((t:ℂ)*e.symm z+Complex.I))) x < _
    rw [chart_frac X A t (chart_den_ne t (ball_subset_closedBall hz')),← e.apply_symm_apply x,e.isometry.dist_eq]
    simpa only [mem_ball,hA,e.apply_symm_apply] using hh

theorem exists_rootLens_chart_of_contacts {P : Set Plane} {x a b : Plane}
    (ha : a ∈ medialContacts P x) (hb : b ∈ medialContacts P x) (hab : a ≠ b) :
    ∃ α β γ δ : ℂ, α*δ-β*γ ≠ 0 ∧
      let M := fractionalLinearPlane α β γ δ
      ContinuousOn M (closedBall (e (1/2)) (1/2)) ∧ InjOn M (closedBall (e (1/2)) (1/2)) ∧
      M 0 = a ∧ M (e 1) = b ∧ MapsTo M (ball (e (1/2)) (1/2)) (ball x (clearance P x)) := by
  obtain ⟨α,β,γ,δ,hdet,hcont,hinj,h₀,h₁,hmap,_⟩ := exists_rootLens_chart_of_contacts_explicit ha hb hab
  exact ⟨α,β,γ,δ,hdet,hcont,hinj,h₀,h₁,hmap⟩

end Mo510489