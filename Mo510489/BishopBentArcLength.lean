import Mo510489.BishopBentCrosscuts
import Mo510489.BishopArcLength
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Uniform sweep of the bent Bishop crosscuts -/

namespace Mo510489

open Set Metric Complex
open scoped ComplexConjugate InnerProductSpace
open OMA.S_mo_510489

noncomputable section

private def bentArcPhase (a b α t : ℝ) : ℝ :=
  -(α * (2 * t - 1)) - 2 * Complex.arg (-Complex.I * (halfPlaneBentArc a b α t + Complex.I))

private theorem arg_negI_mul_of_im_pos {u : ℂ} (hu : 0 < u.im) :
    Complex.arg (-Complex.I * u) = Real.arctan (-u.re / u.im) := by
  let v := -Complex.I * u
  have hr : v.re = u.im := by simp [v, Complex.mul_re]
  have hi : v.im = -u.re := by simp [v, Complex.mul_im]
  have hleft : -(Real.pi / 2) < Complex.arg v := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (hr ▸ hu))
  have hright : Complex.arg v < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (hr ▸ hu))
  rw [← Real.arctan_tan hleft hright, Complex.tan_arg, hr, hi]

private theorem conj_div_eq_exp_phase {u : ℂ} (hu : u ≠ 0) :
    conj u / u = -Complex.exp (((-2 * Complex.arg (-Complex.I * u) : ℝ) : ℂ) * Complex.I) := by
  let v := -Complex.I * u
  let χ : ℂ := (Complex.arg v : ℂ) * Complex.I
  have hv : v ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hu
  have hreal : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
  have hpolar : u = (‖v‖ : ℂ) * Complex.I * Complex.exp χ := by
    calc
      u = Complex.I * v := by
        rw [show v = -Complex.I * u by rfl, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      _ = _ := by rw [mul_right_comm, show (‖v‖ : ℂ) * Complex.exp χ = v from Complex.norm_mul_exp_arg_mul_I v, mul_comm]
  have hc : conj u = -(‖v‖ : ℂ) * Complex.I * Complex.exp (-χ) := by
    rw [hpolar, map_mul, map_mul, ← Complex.exp_conj]
    simp only [χ, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg]
    ring
  have harg : (((-2 * Complex.arg v : ℝ) : ℂ) * Complex.I) = -(χ + χ) := by dsimp [χ]; push_cast; ring
  change conj u / u = -Complex.exp (((-2 * Complex.arg v : ℝ) : ℂ) * Complex.I)
  rw [hc, hpolar, harg]
  simp only [Complex.exp_neg, Complex.exp_add]
  field_simp [hreal, Complex.I_ne_zero, Complex.exp_ne_zero χ]

private theorem bentArcPhase_continuousOn {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi / 2) : ContinuousOn (bentArcPhase a b α) interval := by
  let u := fun t => halfPlaneBentArc a b α t + Complex.I
  have hc : Continuous u := (halfPlaneBentArc_continuous a b α).add continuous_const
  have him (t : ℝ) (ht : t ∈ interval) : 0 < (u t).im := by
    have := halfPlaneBentArc_im_nonneg hab hα hαπ ht
    change 0 < (halfPlaneBentArc a b α t + Complex.I).im
    rw [Complex.add_im, Complex.I_im]
    linarith
  have hdiv : ContinuousOn (fun t => -(u t).re / (u t).im) interval :=
    ((Complex.continuous_re.comp hc).neg.continuousOn).div (Complex.continuous_im.comp hc).continuousOn
      (fun t ht => (him t ht).ne')
  have heq : EqOn (fun t => Complex.arg (-Complex.I * u t)) (fun t => Real.arctan (-(u t).re / (u t).im)) interval :=
    fun t ht => arg_negI_mul_of_im_pos (him t ht)
  have harg := (Real.continuous_arctan.comp_continuousOn hdiv).congr heq
  exact (show Continuous (fun t : ℝ => -(α * (2 * t - 1))) by fun_prop).continuousOn.sub
    (continuousOn_const.mul harg)

private theorem bentArcPhase_differentiableOn {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi / 2) : DifferentiableOn ℝ (bentArcPhase a b α) interval := by
  let u := fun t => halfPlaneBentArc a b α t + Complex.I
  have hu : Differentiable ℝ u := fun t =>
    (hasDerivAt_halfPlaneBentArc a b α t).differentiableAt.add_const _
  have him (t : ℝ) (ht : t ∈ interval) : 0 < (u t).im := by
    have := halfPlaneBentArc_im_nonneg hab hα hαπ ht
    change 0 < (halfPlaneBentArc a b α t + Complex.I).im
    rw [Complex.add_im, Complex.I_im]
    linarith
  have hquot : DifferentiableOn ℝ (fun t => -(u t).re / (u t).im) interval :=
    ((Complex.reCLM.differentiable.comp hu).neg.differentiableOn).div
      (Complex.imCLM.differentiable.comp hu).differentiableOn (fun t ht => (him t ht).ne')
  have heq : EqOn (fun t => Complex.arg (-Complex.I * u t))
      (fun t => Real.arctan (-(u t).re / (u t).im)) interval :=
    fun t ht => arg_negI_mul_of_im_pos (him t ht)
  have hArc : DifferentiableOn ℝ (fun t => Real.arctan (-(u t).re / (u t).im)) interval :=
    fun t ht => (Real.differentiableAt_arctan _).comp_differentiableWithinAt t (hquot t ht)
  have harg : DifferentiableOn ℝ (fun t => Complex.arg (-Complex.I * u t)) interval := hArc.congr heq
  exact (show Differentiable ℝ (fun t : ℝ => -(α * (2 * t - 1))) by fun_prop).differentiableOn.sub
    (harg.const_mul 2)

/-- The signed change in phase of the inverse image lies between
`-2α` and `2π - 2α`. The endpoint arguments are ordered since `a < b`. -/
private theorem bentArcPhase_sweep {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi / 2) :
    -2 * α < bentArcPhase a b α 1 - bentArcPhase a b α 0 ∧
      bentArcPhase a b α 1 - bentArcPhase a b α 0 < 2 * Real.pi - 2 * α := by
  obtain ⟨h₀, h₁⟩ := halfPlaneBentArc_start_end (a := a) (b := b) hα hαπ
  have har (t : ℝ) : Complex.arg (-Complex.I * ((t : ℂ) + Complex.I)) = Real.arctan (-t) := by
    rw [arg_negI_mul_of_im_pos (by simp)]
    simp
  unfold bentArcPhase
  rw [h₀, h₁, har, har]
  have h := Real.arctan_strictMono (show -b < -a by linarith)
  constructor <;> linarith [Real.arctan_lt_pi_div_two (-a), Real.neg_pi_div_two_lt_arctan (-b)]

private theorem inverse_arc_phase {x q : ℂ} {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi / 2)
    (hΔ : ‖halfPlaneArcCenter a b α + Complex.I‖ ^ 2 ≠ arcRadius a b α ^ 2) :
    ∃ c k : ℂ, ∀ t ∈ interval,
      bishopMobiusInverse x q (halfPlaneBentArc a b α t) =
        c + k * Complex.exp ((bentArcPhase a b α t : ℂ) * Complex.I) := by
  let A := halfPlaneArcCenter a b α + Complex.I
  let r := arcRadius a b α
  let Δ : ℝ := ‖A‖ ^ 2 - r ^ 2
  let C : ℂ := 2 * Complex.I * (q - x)
  let c := q - C * (conj A / (Δ : ℂ))
  let k := -(C / (Δ : ℂ)) * (r : ℂ) * Complex.I
  have hΔc : (Δ : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hΔ
  refine ⟨c, k, ?_⟩
  intro t ht
  let w := halfPlaneBentArc a b α t
  let u := w + Complex.I
  have hu : u ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    have hp := halfPlaneBentArc_im_nonneg hab hα hαπ ht
    simp only [u, Complex.add_im, Complex.I_im, Complex.zero_im, w] at hi
    linarith
  have hw : ‖u - A‖ = r := by
    have he : u - A = w - halfPlaneArcCenter a b α := by dsimp [u, A]; abel
    rw [he, ← dist_eq_norm]
    exact mem_sphere.mp (halfPlaneBentArc_mem_sphere a b α t (arcRadius_pos hab hα hαπ).le)
  have hcircle : (u - A) * conj (u - A) = ((r ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hw]
  have hdelta : (Δ : ℂ) - u * conj A = (A - u) * conj u := by
    rw [show Δ = ‖A‖ ^ 2 - r ^ 2 by rfl, Complex.ofReal_sub, Complex.sq_norm, ← Complex.mul_conj]
    rw [map_sub] at hcircle
    linear_combination (norm := ring_nf) hcircle
  have hradial : bishopMobiusInverse x q w - c = (C / (Δ : ℂ)) * (u - A) * (conj u / u) := by
    calc
      _ = -C * (((Δ : ℂ) - u * conj A) / ((Δ : ℂ) * u)) := by
        change q - C / u - (q - C * (conj A / (Δ : ℂ))) = _
        field_simp [hu, hΔc]
        ring
      _ = _ := by
        rw [hdelta]
        field_simp [hu, hΔc]
        ring
  have hcircleParam : u - A = (r : ℂ) * Complex.I *
      Complex.exp (((-(α * (2 * t - 1)) : ℝ) : ℂ) * Complex.I) := by
    dsimp [u, A, w, r]
    rw [halfPlaneBentArc_eq_exp]
    abel
  apply sub_eq_iff_eq_add'.mp
  change bishopMobiusInverse x q w - c = k * Complex.exp ((bentArcPhase a b α t : ℂ) * Complex.I)
  rw [hradial, hcircleParam, conj_div_eq_exp_phase hu]
  have he : ((bentArcPhase a b α t : ℝ) : ℂ) * Complex.I =
      (((-(α * (2 * t - 1)) : ℝ) : ℂ) * Complex.I) +
        (((-2 * Complex.arg (-Complex.I * u) : ℝ) : ℂ) * Complex.I) := by
    unfold bentArcPhase
    change ((-(α * (2 * t - 1)) - 2 * Complex.arg (-Complex.I * u) : ℝ) : ℂ) * Complex.I = _
    push_cast
    ring
  rw [he, Complex.exp_add]
  dsimp [k]
  ring

/-- In the circular case, an order-preserving change of parameter turns
the pulled-back cut into its constant-speed circular parametrization. -/
theorem exists_turningArc_reparam_planeBentCrosscut_circular {x q : ℂ} {a b α : ℝ} (hq : q ≠ x)
    (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2)
    (hΔ : ‖halfPlaneArcCenter a b α + Complex.I‖ ^ 2 ≠ arcRadius a b α ^ 2) :
    ∃ (p : ArcParameters) (s : ℝ → ℝ), |p.2.2| ≤ 2 * Real.pi - 2 * α ∧
      DifferentiableWithinAt ℝ s interval 0 ∧ ContinuousOn s interval ∧ StrictMonoOn s interval ∧ s 0 = 0 ∧ s 1 = 1 ∧
      EqOn (planeBentCrosscut x q a b α) (planeTurningArc p ∘ s) interval := by
  let φ := bentArcPhase a b α
  let ω := φ 1 - φ 0
  let g := fun t => bishopMobiusInverse x q (halfPlaneBentArc a b α t)
  have h₀ : (0 : ℝ) ∈ interval := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ interval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨c, k, hpolar⟩ := inverse_arc_phase (x := x) (q := q) hab hα hαπ hΔ
  have hpol {t : ℝ} (ht : t ∈ interval) : g t = c + k * Complex.exp ((φ t : ℂ) * Complex.I) :=
    hpolar t ht
  have hginj := (inverse_halfPlaneBentArc_regular hq hab hα hαπ).2
  have hφinj : InjOn φ interval := by
    intro s hs t ht he
    apply hginj hs ht
    change g s = g t
    rw [hpol hs, hpol ht, he]
  have hω : ω ≠ 0 := fun h => zero_ne_one (hφinj h₀ h₁ (sub_eq_zero.mp h).symm)
  have hωc : (ω : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hω) Complex.I_ne_zero
  let s (t : ℝ) := (φ t - φ 0) / ω
  have hcont := bentArcPhase_continuousOn hab hα hαπ
  have hs : ContinuousOn s interval := (hcont.sub continuousOn_const).div_const ω
  have hmono : StrictMonoOn s interval := by
    rcases hcont.strictMonoOn_of_injOn_Icc' zero_le_one hφinj with hm | hm
    · have hp : 0 < ω := sub_pos.mpr (hm h₀ h₁ zero_lt_one)
      exact fun _ ht _ ht' he => div_lt_div_of_pos_right (sub_lt_sub_right (hm ht ht' he) _) hp
    · have hn : ω < 0 := sub_neg.mpr (hm h₀ h₁ zero_lt_one)
      exact fun _ ht _ ht' he => div_lt_div_of_neg_of_lt hn (sub_lt_sub_right (hm ht ht' he) _)
  let p : ArcParameters := (g 0, (k * Complex.exp ((φ 0 : ℂ) * Complex.I)) * ((ω : ℂ) * Complex.I), ω)
  have hbound : |ω| ≤ 2 * Real.pi - 2 * α := by
    obtain ⟨hl, hu⟩ := bentArcPhase_sweep hab hα hαπ
    change -2 * α < ω at hl
    change ω < 2 * Real.pi - 2 * α at hu
    exact abs_le.mpr ⟨by linarith, hu.le⟩
  have hds : DifferentiableWithinAt ℝ s interval 0 :=
    ((bentArcPhase_differentiableOn hab hα hαπ 0 h₀).sub_const _).div_const _
  refine ⟨p, s, hbound, hds, hs, hmono, by simp [s], by simp [s, ω, hω], ?_⟩
  intro t ht
  let e := Complex.orthonormalBasisOneI.repr
  change e (g t) = e (turningArc p (s t))
  congr 1
  change g t = turningArc (g 0, _ * ((ω : ℂ) * Complex.I), ω) (s t)
  rw [turningArc_eq_exp hω, mul_div_cancel_right₀ _ hωc, hpol ht, hpol h₀]
  have hre : ω * s t = φ t - φ 0 := by
    dsimp [s]
    field_simp [hω]
  have harg : ((φ 0 : ℂ) * Complex.I) + ((ω : ℂ) * Complex.I) * (s t : ℂ) =
      (φ t : ℂ) * Complex.I := by
    have hcast : (ω : ℂ) * (s t : ℂ) = (φ t : ℂ) - (φ 0 : ℂ) := by exact_mod_cast hre
    rw [mul_right_comm (ω : ℂ), hcast]
    ring
  rw [← harg, Complex.exp_add]
  ring

private theorem exists_turningArc_reparam_segment {γ : Curve} (hc : ContinuousOn γ interval)
    (hi : InjOn γ interval) (hγ : DifferentiableWithinAt ℝ γ interval 0)
    (hf : MapsTo γ interval (segment ℝ (γ 0) (γ 1))) :
    ∃ (p : ArcParameters) (s : ℝ → ℝ), p.2.2 = 0 ∧
      DifferentiableWithinAt ℝ s interval 0 ∧ ContinuousOn s interval ∧ StrictMonoOn s interval ∧ s 0 = 0 ∧ s 1 = 1 ∧
      EqOn γ (planeTurningArc p ∘ s) interval := by
  let d := γ 1 - γ 0
  have h₀ : (0 : ℝ) ∈ interval := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ interval := ⟨zero_le_one, le_rfl⟩
  have hd : d ≠ 0 := fun h => one_ne_zero (hi h₁ h₀ (sub_eq_zero.mp h))
  let s (t : ℝ) := ⟪γ t - γ 0, d⟫_ℝ / ‖d‖ ^ 2
  let f : ℝ → Plane := AffineMap.lineMap (γ 0) (γ 1)
  have hproj (t r : ℝ) (heq : f r = γ t) : s t = r := by
    have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
    dsimp [s]
    rw [← heq]
    change ⟪AffineMap.lineMap (γ 0) (γ 1) r - γ 0, d⟫_ℝ / ‖d‖ ^ 2 = r
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
    change r * ‖d‖ ^ 2 / ‖d‖ ^ 2 = r
    exact mul_div_cancel_right₀ r (pow_ne_zero _ hn)
  have hparam (t : ℝ) (ht : t ∈ interval) : f (s t) = γ t := by
    have hg := hf ht
    rw [segment_eq_image_lineMap] at hg
    obtain ⟨r, _, heq⟩ := hg
    exact hproj t r heq ▸ heq
  have hs₀ : s 0 = 0 := hproj 0 0 (AffineMap.lineMap_apply_zero _ _)
  have hs₁ : s 1 = 1 := hproj 1 1 (AffineMap.lineMap_apply_one _ _)
  have hs : ContinuousOn s interval := ((hc.sub continuousOn_const).inner continuousOn_const).div_const _
  have hds : DifferentiableWithinAt ℝ s interval 0 :=
    ((hγ.sub_const _).inner ℝ (differentiableWithinAt_const d)).div_const _
  have hmono : StrictMonoOn s interval :=
    hs.strictMonoOn_of_injOn_Icc zero_le_one (by rw [hs₀, hs₁]; exact zero_le_one)
      (fun t ht u hu he => hi ht hu ((hparam t ht).symm.trans ((congrArg f he).trans (hparam u hu))))
  let e := Complex.orthonormalBasisOneI.repr
  let p : ArcParameters := (e.symm (γ 0), e.symm d, 0)
  refine ⟨p, s, rfl, hds, hs, hmono, hs₀, hs₁, ?_⟩
  intro t ht
  rw [← hparam t ht]
  change AffineMap.lineMap (γ 0) (γ 1) (s t) = e (turningArc (e.symm (γ 0), e.symm d, 0) (s t))
  rw [turningArc_straight, AffineMap.lineMap_apply_module', mul_comm, ← Complex.real_smul,
    e.map_add, e.map_smul, e.apply_symm_apply, e.apply_symm_apply, add_comm]

/-- All bent cuts admit a constant-speed parametrization with sweep
bounded by a fixed gap from a full turn. -/
theorem exists_turningArc_reparam_planeBentCrosscut {x q : ℂ} {a b α : ℝ} (hq : q ≠ x)
    (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    ∃ (p : ArcParameters) (s : ℝ → ℝ), |p.2.2| ≤ 2 * Real.pi - 2 * α ∧
      DifferentiableWithinAt ℝ s interval 0 ∧ ContinuousOn s interval ∧ StrictMonoOn s interval ∧ s 0 = 0 ∧ s 1 = 1 ∧
      EqOn (planeBentCrosscut x q a b α) (planeTurningArc p ∘ s) interval := by
  by_cases hΔ : ‖halfPlaneArcCenter a b α + Complex.I‖ ^ 2 = arcRadius a b α ^ 2
  · have hseg := planeBentCrosscut_mapsTo_segment_of_pole_mem hq hab hα hαπ hΔ
    obtain ⟨hc, hi⟩ := inverse_halfPlaneBentArc_regular hq hab hα hαπ
    let e := Complex.orthonormalBasisOneI.repr
    have hc' : ContinuousOn (planeBentCrosscut x q a b α) interval := e.continuous.comp_continuousOn hc
    have hi' : InjOn (planeBentCrosscut x q a b α) interval := fun _ ht _ hu he =>
      hi ht hu (e.injective he)
    obtain ⟨v, _, hd, _⟩ := planeBentCrosscut_radial_angle hq hab hα hαπ (t := 0) (Or.inl rfl)
    obtain ⟨p, s, hp, hs⟩ := exists_turningArc_reparam_segment hc' hi' hd.differentiableAt.differentiableWithinAt hseg
    refine ⟨p, s, ?_, hs⟩
    rw [hp, abs_zero]
    linarith [Real.pi_pos]
  · exact exists_turningArc_reparam_planeBentCrosscut_circular hq hab hα hαπ hΔ

/-- Order-preserving unit-interval reparametrization preserves the
polygonal-partition length bound. -/
private theorem lengthLE_of_increasing_reparam {γ σ : Curve} {s : ℝ → ℝ} {L : ℝ}
    (hs : StrictMonoOn s interval) (h₀ : s 0 = 0) (h₁ : s 1 = 1)
    (he : EqOn γ (σ ∘ s) interval) (hL : LengthLE σ L) : LengthLE γ L := by
  intro n t ht ht₀ ht₁
  have hmem (i : Fin (n + 1)) : t i ∈ interval :=
    ⟨ht₀ ▸ ht.monotone (Fin.zero_le i), ht₁ ▸ ht.monotone (Fin.le_last i)⟩
  have hn : StrictMono (s ∘ t) := fun i j hij => hs (hmem i) (hmem j) (ht hij)
  calc
    _ = ∑ i : Fin n, dist (σ ((s ∘ t) i.castSucc)) (σ ((s ∘ t) i.succ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [he (hmem i.castSucc), he (hmem i.succ)]
      rfl
    _ ≤ L := hL n (s ∘ t) hn (by simp [ht₀, h₀]) (by simp [ht₁, h₁])

/-- Every bent cut with opening angle `α` has length bounded by the same
multiple of its chord. The bound is independent of the support disk and
of the location of the endpoints. -/
theorem lengthLE_planeBentCrosscut_uniform {x q : ℂ} {a b α : ℝ} (hq : q ≠ x)
    (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    LengthLE (planeBentCrosscut x q a b α)
      ((Real.pi ^ 2 / (2 * α)) *
        dist (planeBentCrosscut x q a b α 0) (planeBentCrosscut x q a b α 1)) := by
  obtain ⟨p, s, hω, _, _, hs, h₀, h₁, he⟩ := exists_turningArc_reparam_planeBentCrosscut hq hab hα hαπ
  have hL := lengthLE_turningArc_of_sweep_gap p (show 0 < 2 * α by positivity)
    (show 2 * α ≤ Real.pi by linarith) hω
  have he₀ := he (show (0 : ℝ) ∈ interval from ⟨le_rfl, zero_le_one⟩)
  have he₁ := he (show (1 : ℝ) ∈ interval from ⟨zero_le_one, le_rfl⟩)
  change planeBentCrosscut x q a b α 0 = planeTurningArc p (s 0) at he₀
  change planeBentCrosscut x q a b α 1 = planeTurningArc p (s 1) at he₁
  rw [he₀, he₁, h₀, h₁]
  exact lengthLE_of_increasing_reparam hs h₀ h₁ he hL

set_option backward.isDefEq.respectTransparency false in
/-- A bent cut has a normalized representative, with the same interior
image and a length-to-chord bound depending only on the opening angle. -/
theorem exists_normalized_planeBentCrosscut {P : Set Plane} {x q z w : ℂ} {a b α : ℝ}
    (hq : q ≠ x) (hz : z ≠ q) (hw : w ≠ q) (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi / 2)
    (ha : bishopMobius x q z = a) (hb : bishopMobius x q w = b)
    (hzF : Complex.orthonormalBasisOneI.repr z ∈ frontier P)
    (hwF : Complex.orthonormalBasisOneI.repr w ∈ frontier P)
    (hD : ball (Complex.orthonormalBasisOneI.repr x) ‖q - x‖ ⊆ P) :
    ∃ σ : Curve, IsCrosscut P σ ∧
      Nonempty (NormalizedCut P σ (Real.pi ^ 2 / (2 * α)) (Real.sin α)) ∧
      cutInterior σ = cutInterior (planeBentCrosscut x q a b α) := by
  let γ := planeBentCrosscut x q a b α
  let e := Complex.orthonormalBasisOneI.repr
  obtain ⟨hγ, _, _, S, hDisk, hfirst, hlast, hin, _, _, v, hv, hvd, hangle⟩ :=
    exists_bishopSupportedCut_planeBentCrosscut hq hz hw hab hα hαπ ha hb hzF hwF hD
  obtain ⟨p, s, hω, hds, hc, hs, h₀, h₁, he⟩ := exists_turningArc_reparam_planeBentCrosscut hq hab hα hαπ
  let σ := planeTurningArc p
  have hI₀ : (0 : ℝ) ∈ interval := ⟨le_rfl, zero_le_one⟩
  have hI₁ : (1 : ℝ) ∈ interval := ⟨zero_le_one, le_rfl⟩
  have hσ₀ : σ 0 = γ 0 := by have h := he hI₀; change γ 0 = σ (s 0) at h; rwa [h₀, eq_comm] at h
  have hσ₁ : σ 1 = γ 1 := by have h := he hI₁; change γ 1 = σ (s 1) at h; rwa [h₁, eq_comm] at h
  have honto (r : ℝ) (hr : r ∈ interval) : ∃ t ∈ interval, s t = r := by
    have hr' : r ∈ Icc (s 0) (s 1) := by rwa [h₀, h₁]
    exact intermediate_value_Icc zero_le_one hc hr'
  have hO (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : ∃ t ∈ Ioo (0 : ℝ) 1, s t = r := by
    obtain ⟨t, ht, he'⟩ := honto r (mem_Icc_of_Ioo hr)
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, he'⟩
    · intro h
      exact (lt_irrefl (0 : ℝ)) (by simpa [← he', ← h, h₀] using hr.1)
    · intro h
      exact (lt_irrefl (1 : ℝ)) (by simpa [← he', h, h₁] using hr.2)
  have hσin : MapsTo σ (Ioo 0 1) (ball S.center S.radius) := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := hO r hr
    have he' : γ t = σ (s t) := he (mem_Icc_of_Ioo ht)
    change σ (s t) ∈ ball S.center S.radius
    rw [← he']
    exact hin ht
  have hσcont : ContinuousOn σ interval := (lipschitzWith_planeTurningArc p).continuous.continuousOn
  have hσinj : InjOn σ interval := by
    intro r hr r' hr' heq
    obtain ⟨t, ht, rfl⟩ := honto r hr
    obtain ⟨t', ht', rfl⟩ := honto r' hr'
    exact congrArg s (hγ.2.1 ht ht' ((he ht).trans (heq.trans (he ht').symm)))
  let w' := e p.2.1
  have hdσ : HasDerivAt σ w' 0 := by
    have h := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_turningArc p 0)
    convert! h using 1
    simp [w']
  let u := derivWithin s interval 0
  have hderiv : HasDerivWithinAt γ (u • w') interval 0 :=
    (hdσ.scomp_hasDerivWithinAt_of_eq 0 hds.hasDerivWithinAt h₀.symm).congr_of_mem he hI₀
  have hdiff : UniqueDiffWithinAt ℝ interval 0 := uniqueDiffOn_Icc_zero_one 0 hI₀
  have hvel : v = u • w' := (hvd.derivWithin hdiff).symm.trans (hderiv.derivWithin hdiff)
  have hu : u ≠ 0 := by intro heq; apply hv; simp [hvel, heq]
  have ha' : Real.sin α * ‖p.2.1‖ * S.radius ≤ |⟪w', σ 0 - S.center⟫_ℝ| := by
    change Real.sin α * ‖v‖ * S.radius ≤ |⟪v, γ 0 - S.center⟫_ℝ| at hangle
    rw [hvel, norm_smul, Real.norm_eq_abs, real_inner_smul_left, abs_mul, ← hσ₀] at hangle
    have hh : |u| * (Real.sin α * ‖w'‖ * S.radius) ≤ |u| * |⟪w', σ 0 - S.center⟫_ℝ| := by
      calc
        _ = Real.sin α * (|u| * ‖w'‖) * S.radius := by ring
        _ ≤ _ := hangle
    exact (e.norm_map p.2.1) ▸ (le_of_mul_le_mul_left hh (abs_pos.mpr hu))
  have hsf : σ 0 ∈ sphere S.center S.radius := hσ₀.symm ▸ hfirst
  have hsl : σ 1 ∈ sphere S.center S.radius := hσ₁.symm ▸ hlast
  refine ⟨σ, ⟨hσcont, hσinj, hσ₀.symm ▸ hγ.2.2.1, hσ₁.symm ▸ hγ.2.2.2.1, hσin.mono_right hDisk⟩,
    ⟨{ params := p
       center := S.center
       radius := S.radius
       parametrization := fun _ _ => rfl
       sweep := hω.trans (sub_le_self _ (by positivity))
       support := hDisk
       contained := ?_
       first_mem := hsf
       last_mem := hsl
       speed := turningArc_speed_le_of_sweep_gap p (by positivity) (by linarith) hω
       angle := ha' }⟩, ?_⟩
  · intro r hr
    rcases eq_or_lt_of_le hr.1 with h | h
    · exact h ▸ sphere_subset_closedBall hsf
    rcases lt_or_eq_of_le hr.2 with h' | h'
    · exact ball_subset_closedBall (hσin ⟨h, h'⟩)
    · exact h'.symm ▸ sphere_subset_closedBall hsl
  · apply subset_antisymm
    · rintro _ ⟨r, hr, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hO r hr
      exact ⟨t, ht, he (mem_Icc_of_Ioo ht)⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨s t, ⟨h₀ ▸ hs hI₀ (mem_Icc_of_Ioo ht) ht.1,
        h₁ ▸ hs (mem_Icc_of_Ioo ht) hI₁ ht.2⟩, (he (mem_Icc_of_Ioo ht)).symm⟩

end

end Mo510489
