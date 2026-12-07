import Mo510489.SupportedArcCompactness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Length and speed of the Bishop arc parametrization

Equal parameter increments have equal chord lengths. Uniform partitions
therefore recover the norm of the initial derivative from the registered
polygonal length bound.
-/

namespace Mo510489

open Set Filter Metric
open scoped Topology BigOperators InnerProductSpace
open OMA.S_mo_510489

/-- An arc with a fixed gap from a full turn has a uniform speed-to-chord
bound. The bound also holds in the straight-line case. -/
theorem turningArc_speed_le_of_sweep_gap (p : ArcParameters) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) (hsweep : |p.2.2| ≤ 2 * Real.pi - δ) :
    ‖p.2.1‖ ≤ (Real.pi ^ 2 / δ) * dist (planeTurningArc p 0) (planeTurningArc p 1) := by
  obtain ⟨a, v, w⟩ := p
  rw [planeTurningArc, planeTurningArc, Complex.orthonormalBasisOneI.repr.isometry.dist_eq,
    turningArc_zero, dist_comm a, dist_eq_norm]
  change |w| ≤ 2 * Real.pi - δ at hsweep
  change ‖v‖ ≤ (Real.pi ^ 2 / δ) * ‖turningArc (a, v, w) 1 - a‖
  have hπ := Real.pi_pos
  by_cases hw : w = 0
  · subst w
    simp only [turningArc_straight, Complex.ofReal_one, mul_one, add_sub_cancel_left]
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact (le_div_iff₀ hδ).mpr (by nlinarith [Real.two_le_pi])
  have hd : ‖turningArc (a, v, w) 1 - a‖ = ‖v‖ / |w| * (2 * |Real.sin (w / 2)|) := by
    rw [turningArc_eq_exp hw]
    simp only [Complex.ofReal_one, mul_one, add_sub_cancel_left, norm_mul, norm_div,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
    rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      abs_mul (2 : ℝ) (Real.sin (w / 2)), abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  let x := |w| / 2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxπ : x ≤ Real.pi := by dsimp [x]; linarith
  have hs : |Real.sin (w / 2)| = Real.sin x := by
    by_cases h : 0 ≤ w
    · have he : x = w / 2 := by simp [x, abs_of_nonneg h]
      rw [← he, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx hxπ)]
    · have he : w / 2 = -x := by dsimp [x]; rw [abs_of_neg (lt_of_not_ge h)]; ring
      rw [he, Real.sin_neg, abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx hxπ)]
  have hlower : δ / Real.pi ^ 2 * |w| ≤ 2 * |Real.sin (w / 2)| := by
    rw [hs]
    by_cases hl : x ≤ Real.pi / 2
    · have h := Real.mul_le_sin hx hl
      have hc : δ / Real.pi ^ 2 ≤ 1 / Real.pi := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hπ) hπ]
        nlinarith [mul_le_mul_of_nonneg_right hδπ hπ.le]
      calc
        δ / Real.pi ^ 2 * |w| ≤ 1 / Real.pi * |w| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
        _ = 2 / Real.pi * x := by dsimp [x]; ring
        _ ≤ 2 * Real.sin x := by linarith [Real.sin_nonneg_of_nonneg_of_le_pi hx hxπ]
    · have h := Real.mul_le_sin (show 0 ≤ Real.pi - x by linarith)
        (show Real.pi - x ≤ Real.pi / 2 by linarith [lt_of_not_ge hl])
      rw [Real.sin_pi_sub] at h
      have hgap : δ / 2 ≤ Real.pi - x := by dsimp [x]; linarith
      calc
        δ / Real.pi ^ 2 * |w| ≤ δ / Real.pi ^ 2 * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * (2 / Real.pi * (δ / 2)) := by field_simp
        _ ≤ 2 * Real.sin x := by
          linarith [mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2 / Real.pi by positivity)]
  rw [hd]
  have hwpos : 0 < |w| := abs_pos.mpr hw
  calc
    ‖v‖ = (Real.pi ^ 2 / δ) * (‖v‖ / |w| * (δ / Real.pi ^ 2 * |w|)) := by
      field_simp [hwpos.ne']
    _ ≤ (Real.pi ^ 2 / δ) * (‖v‖ / |w| * (2 * |Real.sin (w / 2)|)) := by
      gcongr

/-- Transfer the speed-to-chord estimate to the registered partition length. -/
theorem lengthLE_turningArc_of_sweep_gap (p : ArcParameters) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) (hsweep : |p.2.2| ≤ 2 * Real.pi - δ) :
    LengthLE (planeTurningArc p)
      ((Real.pi ^ 2 / δ) * dist (planeTurningArc p 0) (planeTurningArc p 1)) :=
  lengthLE_of_turningArc_speed (fun _ _ => rfl) (turningArc_speed_le_of_sweep_gap p hδ hδπ hsweep)

/-- A supported arc with a sweep gap and a positive endpoint angle is
a normalized crosscut with a chord bound depending only on the sweep gap. -/
theorem normalizedCut_planeTurningArc_of_sweep_gap {P : Set Plane} (p : ArcParameters)
    {c : Plane} {r κ δ : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi)
    (hsweep : |p.2.2| ≤ 2 * Real.pi - δ)
    (hne : planeTurningArc p 0 ≠ planeTurningArc p 1)
    (h₀ : planeTurningArc p 0 ∈ frontier P ∩ sphere c r)
    (h₁ : planeTurningArc p 1 ∈ frontier P ∩ sphere c r)
    (hball : ball c r ⊆ P) (hclosed : MapsTo (planeTurningArc p) interval (closedBall c r))
    (hangle : κ * ‖p.2.1‖ * r ≤
      |⟪Complex.orthonormalBasisOneI.repr p.2.1, planeTurningArc p 0 - c⟫_ℝ|) :
    IsCrosscut P (planeTurningArc p) ∧
      Nonempty (NormalizedCut P (planeTurningArc p) (Real.pi ^ 2 / δ) κ) := by
  rcases p with ⟨a, v, w⟩
  have hs : |w| ≤ 2 * Real.pi := hsweep.trans (sub_le_self _ hδ.le)
  refine ⟨isCrosscut_planeTurningArc hκ hr hs hne h₀.1 h₁.1 hball hclosed h₀.2 h₁.2 hangle, ⟨{
    params := (a, v, w)
    center := c
    radius := r
    parametrization := fun _ _ => rfl
    sweep := hs
    support := hball
    contained := hclosed
    first_mem := h₀.2
    last_mem := h₁.2
    speed := turningArc_speed_le_of_sweep_gap (a, v, w) hδ hδπ hsweep
    angle := hangle }⟩⟩

private theorem turningArc_dist_add (p : ArcParameters) (t h : ℝ) :
    dist (turningArc p t) (turningArc p (t + h)) =
      dist (turningArc p 0) (turningArc p h) := by
  rcases p with ⟨a, v, w⟩
  by_cases hw : w = 0
  · subst w
    rw [dist_eq_norm, dist_eq_norm, turningArc_straight, turningArc_straight,
      turningArc_straight, turningArc_straight]
    congr 1
    push_cast
    ring
  · let q := (w : ℂ) * Complex.I
    have hsum : q * ((t + h : ℝ) : ℂ) = q * (t : ℂ) + q * (h : ℂ) := by push_cast; ring
    have hf : turningArc (a, v, w) t - turningArc (a, v, w) (t + h) =
        Complex.exp (q * (t : ℂ)) * (turningArc (a, v, w) 0 - turningArc (a, v, w) h) := by
      rw [turningArc_eq_exp hw, turningArc_eq_exp hw, turningArc_zero, turningArc_eq_exp hw]
      change a + v / q * (Complex.exp (q * (t : ℂ)) - 1) -
        (a + v / q * (Complex.exp (q * ((t + h : ℝ) : ℂ)) - 1)) = _
      rw [hsum, Complex.exp_add]
      ring
    rw [dist_eq_norm, hf, norm_mul, Complex.norm_exp, dist_eq_norm]
    simp [q, Complex.mul_re]

/-- The chord lengths of uniform partitions converge to the initial speed;
thus any `LengthLE` bound for the parametrization also bounds that speed. -/
theorem turningArc_speed_le_of_lengthLE {γ : Curve} {p : ArcParameters} {L : ℝ}
    (hγ : EqOn γ (planeTurningArc p) interval) (hL : LengthLE γ L) :
    ‖p.2.1‖ ≤ L := by
  let step (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hpos (n : ℕ) : 0 < step n := by dsimp [step]; positivity
  have hstep : Tendsto step atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within step
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hpos)
  have hderiv : HasDerivAt (turningArc p) p.2.1 0 := by
    simpa using hasDerivAt_turningArc p 0
  have hlim := (hderiv.tendsto_slope_zero_right.comp hstep).norm
  apply le_of_tendsto' hlim
  intro n
  let N : ℕ := n + 1
  have hN : 0 < (N : ℝ) := by positivity
  let t (i : Fin (N + 1)) := (i.val : ℝ) / N
  have ht : StrictMono t := fun _ _ h => div_lt_div_of_pos_right (Nat.cast_lt.mpr h) hN
  have ht0 : t 0 = 0 := by simp [t]
  have ht1 : t (Fin.last N) = 1 := by simp [t, hN.ne']
  have htI (i : Fin (N + 1)) : t i ∈ interval :=
    ⟨ht0 ▸ ht.monotone (Fin.zero_le i), ht1 ▸ ht.monotone (Fin.le_last i)⟩
  have hmesh (i : Fin N) : t i.succ = t i.castSucc + step n := by
    simp only [t, step, Fin.val_succ, Fin.val_castSucc, Nat.cast_succ, N]
    ring
  have hchord (i : Fin N) : dist (γ (t i.castSucc)) (γ (t i.succ)) =
      dist (turningArc p 0) (turningArc p (step n)) := by
    rw [hγ (htI _), hγ (htI _), planeTurningArc, planeTurningArc,
      Complex.orthonormalBasisOneI.repr.isometry.dist_eq, hmesh, turningArc_dist_add]
  have hsum := hL N t ht ht0 ht1
  simp only [hchord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  simp only [Function.comp_apply, zero_add]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos n))]
  rw [dist_comm, dist_eq_norm] at hsum
  simpa [step, N] using hsum

/-- The geometric support certificate and a constant-speed parametrization
supply the normalized data used in the limit argument. -/
theorem normalizedCut_of_supported_cut {P : Set Plane} {γ : Curve} {M κ : ℝ}
    (h : BishopSupportedCut P γ M κ) {p : ArcParameters}
    (hparam : EqOn γ (planeTurningArc p) interval) (hsweep : |p.2.2| ≤ 2 * Real.pi) :
    Nonempty (NormalizedCut P γ M κ) := by
  obtain ⟨S, hD, h₀, h₁, hin, _, hL, v, _, hv, hangle⟩ := h
  have ht₀ : (0 : ℝ) ∈ interval := ⟨le_rfl, zero_le_one⟩
  let e := Complex.orthonormalBasisOneI.repr
  have hderiv : HasDerivAt (turningArc p) p.2.1 0 := by
    simpa using hasDerivAt_turningArc p 0
  have hp' : HasDerivAt (planeTurningArc p) (e p.2.1) 0 :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hderiv
  have hγ' := hp'.hasDerivWithinAt.congr_of_mem hparam ht₀
  have hdiff : UniqueDiffWithinAt ℝ interval 0 := uniqueDiffOn_Icc_zero_one 0 ht₀
  have hv' : v = e p.2.1 := (hv.derivWithin hdiff).symm.trans (hγ'.derivWithin hdiff)
  have hang : κ * ‖p.2.1‖ * S.radius ≤ |⟪e p.2.1, γ 0 - S.center⟫_ℝ| := by
    simpa only [hv', e.norm_map] using hangle
  refine ⟨{
    params := p
    center := S.center
    radius := S.radius
    parametrization := hparam
    sweep := hsweep
    support := hD
    contained := ?_
    first_mem := h₀
    last_mem := h₁
    speed := turningArc_speed_le_of_lengthLE hparam hL
    angle := hang }⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with ht₀' | ht₀'
  · rw [← ht₀']
    exact sphere_subset_closedBall h₀
  rcases lt_or_eq_of_le ht.2 with ht₁' | ht₁'
  · exact ball_subset_closedBall (hin ⟨ht₀', ht₁'⟩)
  · rw [ht₁']
    exact sphere_subset_closedBall h₁

/-- Replacing each cut by a normalized parametrization with the same
interior preserves both the remainder and cut separation. -/
theorem exists_normalized_family_of_same_cutInteriors {P : Set Plane} {C : Set Curve}
    {b M κ : ℝ} (hsep : CutSeparation P C b)
    (h : ∀ γ ∈ C, ∃ σ, IsCrosscut P σ ∧ Nonempty (NormalizedCut P σ M κ) ∧
      cutInterior σ = cutInterior γ) :
    ∃ C' : Set Curve, (∀ σ ∈ C', IsCrosscut P σ ∧ Nonempty (NormalizedCut P σ M κ)) ∧
      remainder P C' = remainder P C ∧ CutSeparation P C' b := by
  classical
  have hsub (γ : C) := h γ.val γ.property
  choose σ hσ hnorm him using hsub
  let C' := range σ
  have hunion : cutUnion C' = cutUnion C := by
    ext x
    simp only [cutUnion, C', mem_iUnion, mem_range]
    constructor
    · rintro ⟨_, ⟨γ, rfl⟩, hx⟩
      exact ⟨γ.val, γ.property, him γ ▸ hx⟩
    · rintro ⟨γ, hγ, hx⟩
      exact ⟨σ ⟨γ, hγ⟩, ⟨⟨γ, hγ⟩, rfl⟩, (him ⟨γ, hγ⟩).symm ▸ hx⟩
  refine ⟨C', ?_, ?_, ?_⟩
  · rintro _ ⟨γ, rfl⟩
    exact ⟨hσ γ, hnorm γ⟩
  · change P \ cutUnion C' = P \ cutUnion C
    rw [hunion]
  · rintro _ ⟨γ, rfl⟩ _ ⟨τ, rfl⟩ hne x hx y hy r hr hxball hyball
    have hne' : γ.val ≠ τ.val := fun he => hne (congrArg σ (Subtype.ext he))
    exact hsep γ.val γ.property τ.val τ.property hne' x (him γ ▸ hx) y
      (him τ ▸ hy) r hr hxball hyball

end Mo510489
