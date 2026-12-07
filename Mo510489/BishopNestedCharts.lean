import Mo510489.BishopNormalizedDisks

/-! # The same directed cut in two nested disk coordinates -/

namespace Mo510489

open Complex Set Metric
open scoped ComplexConjugate

noncomputable section

/-- Applying a parent chart with pole outside the child disk, then normalizing
the transformed child disk through the corresponding pole, changes the
original child chart by a positive real affine map. The sign is essential
for distinguishing the left and right contacts of the directed gap. -/
theorem bishopMobius_nested_charts {x s y p : ℂ} {r : ℝ}
    (hs : s ≠ x) (hd : 0 < diskPolePower s y r) (hp : p ≠ s)
    (hpR : ‖p-y‖ = r) :
    let M := bishopMobius x s
    let Y := bishopDiskCenter x s y r
    ∃ a b : ℝ, 0 < a ∧ ∀ z : ℂ, z ≠ s → z ≠ p →
      bishopMobius Y (M p) (M z) = a * bishopMobius y p z + b := by
  intro M Y
  let D := diskPolePower s y r
  let A : ℂ := 2*I*(s-x)
  let v := p-y
  let u := p-s
  have hD : (D:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hA : A ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (sub_ne_zero.mpr hs)
  have hu : u ≠ 0 := sub_ne_zero.mpr hp
  let a := ‖u‖^2 / D
  let b : ℂ := ((a:ℂ)-1)*I - 2*I*(v*conj u)/(D:ℂ)
  have ha : 0 < a := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hu)) hd
  have hb : b.im = 0 := by
    have he : ‖u‖^2 - D = 2*(v*conj u).re := by
      have hR := congrArg (fun t : ℝ => t^2) hpR
      dsimp only [D,diskPolePower,u,v]
      rw [← hR]
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,
        Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
      ring
    have him : b.im = a - 1 - 2*(v*conj u).re / D := by
      dsimp only [b]
      rw [div_eq_mul_inv,← Complex.ofReal_inv]
      simp [Complex.mul_im,Complex.mul_re]
      ring
    rw [him]
    dsimp only [a]
    field_simp [show D ≠ 0 from hd.ne']
    linarith only [he]
  refine ⟨a,b.re,ha,?_⟩
  intro z hzs hzp
  have hz' : z-s ≠ 0 := sub_ne_zero.mpr hzs
  have hzp' := sub_ne_zero.mpr hzp
  have hsub (w : ℂ) (hw : w ≠ s) : M w = -I - A/(w-s) := by
    change bishopMobius x s w = _
    rw [bishopMobius_eq_inv hw,div_eq_mul_inv]
  have hdiff : M z - M p = A*(z-p)/((z-s)*u) := by
    rw [hsub z hzs,hsub p hp]
    dsimp only [u]
    field_simp [hz',sub_ne_zero.mpr hp]
    ring
  have hne : M z ≠ M p := sub_ne_zero.mp (hdiff ▸
    div_ne_zero (mul_ne_zero hA hzp') (mul_ne_zero hz' hu))
  have hprod : conj (y-s)*u - (D:ℂ) = v*conj u := by
    have hv : v*conj v = ((r^2:ℝ):ℂ) := by
      rw [Complex.mul_conj',show ‖v‖ = r from hpR,Complex.ofReal_pow]
    have hyy : (y-s)*conj (y-s) = ((‖y-s‖^2:ℝ):ℂ) := by
      rw [Complex.ofReal_pow]
      exact Complex.mul_conj' _
    have he : u = (y-s)+v := by dsimp only [u,v]; ring
    rw [he,map_add]
    have hD' : (D:ℂ) = ((‖y-s‖^2:ℝ):ℂ) - ((r^2:ℝ):ℂ) := by
      dsimp only [D,diskPolePower]
      exact Complex.ofReal_sub _ _
    rw [hD',← hv,← hyy]
    ring
  have hP : M p - Y = A*(v*conj u)/((D:ℂ)*u) := by
    rw [hsub p hp]
    change -I-A/u - (-I-A*(conj (y-s)/(D:ℂ))) = _
    field_simp [hu,hD]
    linear_combination A * hprod
  have ha' : (a:ℂ) = u*conj u/(D:ℂ) := by
    rw [Complex.mul_conj']
    push_cast [a]
    rfl
  have he : (M p-Y)/(M z-M p) = (a:ℂ)*v/(z-p) + v*conj u/(D:ℂ) := by
    rw [hP,hdiff,ha']
    have hrel : z-s = (z-p)+u := by dsimp only [u]; ring
    field_simp [hA,hzp',hz',hu,hD]
    rw [hrel]
    ring
  rw [bishopMobius_eq_inv hne,bishopMobius_eq_inv hzp,← div_eq_mul_inv,mul_div_assoc,he]
  have hbr : ((b.re:ℝ):ℂ) = b := Complex.ext (by simp) (by simpa using hb.symm)
  rw [hbr]
  dsimp only [b,v]
  ring


/-- The half-plane parametrization commutes with a horizontal translation
and positive scaling of both endpoints. -/
theorem halfPlaneBentArc_affine (l u α t a b : ℝ) :
    halfPlaneBentArc (a*l+b) (a*u+b) α t = (a:ℂ)*halfPlaneBentArc l u α t + b := by
  have hR : arcRadius (a*l+b) (a*u+b) α = a * arcRadius l u α := by
    unfold arcRadius
    rw [show a*u+b-(a*l+b) = a*(u-l) by ring,mul_div_assoc]
  apply Complex.ext
  · change (a*l+b+(a*u+b))/2 + arcRadius (a*l+b) (a*u+b) α * Real.sin (α*(2*t-1)) =
      ((a:ℂ)*halfPlaneBentArc l u α t+b).re
    rw [hR]
    simp only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    change _ = a * ((l+u)/2 + _) + b
    ring
  · change arcRadius (a*l+b) (a*u+b) α * (Real.cos (α*(2*t-1))-Real.cos α) =
      ((a:ℂ)*halfPlaneBentArc l u α t+b).im
    rw [hR]
    simp only [add_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    exact mul_assoc .. 

/-- Similarity invariance holds on every chart, with the same complex
similarity applied to the center, pole and input. -/
theorem bishopMobius_similarity (c k x q z : ℂ) (hk : k ≠ 0) :
    bishopMobius (c+k*x) (c+k*q) (c+k*z) = bishopMobius x q z := by
  simp only [bishopMobius]
  have h (u v : ℂ) : c+k*u-(c+k*v) = k*(u-v) := by ring
  rw [h,h,h,← mul_add,mul_div_mul_left _ _ hk]

/-- Applying the parent chart to a child's angle-α cut gives an angle-α
cut on the transformed support disk. The positive affine change supplies
the new ordered real endpoints. -/
theorem bishopMobius_nested_bentCurve {x s y p : ℂ} {r l u α : ℝ}
    (hs : s ≠ x) (hd : 0 < diskPolePower s y r) (hp : p ≠ s)
    (hpR : ‖p-y‖ = r) (hpy : p ≠ y) (hl : l < u) (hα : 0 < α) (hαπ : α < Real.pi/2) :
    let M := bishopMobius x s
    let Y := bishopDiskCenter x s y r
    ∃ a b : ℝ, 0 < a ∧ ∀ t ∈ Ioo (0:ℝ) 1,
      let z := bishopMobiusInverse y p (halfPlaneBentArc l u α t)
      z ≠ s →
      bishopMobius Y (M p) (M z) = halfPlaneBentArc (a*l+b) (a*u+b) α t := by
  intro M Y
  obtain ⟨a,b,ha,h⟩ := bishopMobius_nested_charts hs hd hp hpR
  refine ⟨a,b,ha,?_⟩
  intro t ht z hzs
  have him := halfPlaneBentArc_im_pos hl hα hαπ ht
  have hn : halfPlaneBentArc l u α t ≠ -I := fun he => by rw [he] at him; norm_num at him
  rw [h z hzs (bishopMobiusInverse_ne_pole hpy hn),
    bishopMobius_bishopMobiusInverse hpy hn,halfPlaneBentArc_affine l u α t a b]



/-- The transformed closed supporting disk is exactly the ordinary closed
disk, including all of its boundary. -/
theorem bishopMobius_image_closedBall {x s y : ℂ} {r : ℝ}
    (hs : s ≠ x) (hr : 0 < r) (hd : 0 < diskPolePower s y r) :
    bishopMobius x s '' closedBall y r =
      closedBall (bishopDiskCenter x s y r) (bishopDiskRadius x s y r) := by
  have hsR : r < ‖y-s‖ := (sq_lt_sq₀ hr.le (norm_nonneg _)).mp (sub_pos.mp hd)
  have hR : 0 < bishopDiskRadius x s y r := by
    unfold bishopDiskRadius
    positivity [norm_pos_iff.mpr (sub_ne_zero.mpr hs)]
  have hc : ContinuousOn (bishopMobius x s) (closedBall y r) := by
    intro z hz
    have hne : z ≠ s := by
      intro hz'
      have hzD := mem_closedBall.mp hz
      rw [hz',dist_comm s y,dist_eq_norm] at hzD
      exact hsR.not_ge hzD
    exact (hasDerivAt_bishopMobius hne).continuousAt.continuousWithinAt
  have hclosed := ((isCompact_closedBall (x := y) (r := r)).image_of_continuousOn hc).isClosed
  have heq := bishopMobius_image_disk hs hr hd
  have hclosure : closure (bishopMobius x s '' ball y r) =
      closedBall (bishopDiskCenter x s y r) (bishopDiskRadius x s y r) := by
    rw [heq,closure_ball _ hR.ne']
  apply Subset.antisymm
  · rw [← hclosure,← closure_ball y hr.ne']
    exact (show ContinuousOn (bishopMobius x s) (closure (ball y r)) by
      rw [closure_ball _ hr.ne']; exact hc).image_closure
  · rw [← hclosure]
    exact hclosed.closure_subset_iff.mpr (image_mono ball_subset_closedBall)

/-- The parent chart also maps the entire child circumference onto the
new circumference, so the antipodal pole in the parent coordinates has
a preimage on the genuine child circle. -/
theorem bishopMobius_image_child_sphere {x s y : ℂ} {r : ℝ}
    (hs : s ≠ x) (hr : 0 < r) (hd : 0 < diskPolePower s y r) :
    bishopMobius x s '' sphere y r =
      sphere (bishopDiskCenter x s y r) (bishopDiskRadius x s y r) := by
  have hball := bishopMobius_image_disk hs hr hd
  have hclosed := bishopMobius_image_closedBall hs hr hd
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact bishopMobius_mem_transformed_sphere hr.le hd hz
  · intro hw
    have hw' : w ∈ bishopMobius x s '' closedBall y r := hclosed.symm ▸ sphere_subset_closedBall hw
    obtain ⟨z,hz,rfl⟩ := hw'
    have hn : z ∉ ball y r := fun h =>
      (mem_sphere.mp hw).not_lt (mem_ball.mp (hball ▸ mem_image_of_mem _ h))
    exact ⟨z,mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz) (le_of_not_gt hn)),rfl⟩


end
end Mo510489
