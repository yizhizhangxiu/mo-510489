import Mo510489.LimitCrosscuts
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# A parameter chart including both circular arcs and straight segments

The divided difference of the complex exponential fills in zero turn
continuously, so the uniform convergence argument includes straight limits.
-/

namespace Mo510489

open Set Filter Metric
open scoped Topology InnerProductSpace ComplexConjugate
open OMA.S_mo_510489

noncomputable section

/-- Initial point, initial velocity, total signed turn. -/
abbrev ArcParameters := ℂ × ℂ × ℝ

private theorem continuous_exp_dslope_zero : Continuous (dslope Complex.exp 0) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · exact continuousAt_dslope_same.mpr Complex.differentiable_exp.differentiableAt
  · exact (continuousAt_dslope_of_ne hz).mpr Complex.continuous_exp.continuousAt

def turningArc (p : ArcParameters) (t : ℝ) : ℂ :=
  p.1 + p.2.1 * (t : ℂ) * dslope Complex.exp 0 (((p.2.2 : ℂ) * Complex.I) * (t : ℂ))

@[simp] theorem turningArc_zero (p : ArcParameters) : turningArc p 0 = p.1 := by
  simp [turningArc]

@[simp] theorem turningArc_straight (a v : ℂ) (t : ℝ) :
    turningArc (a, v, 0) t = a + v * (t : ℂ) := by
  simp [turningArc, dslope_same, Complex.deriv_exp]

theorem turningArc_eq_exp {a v : ℂ} {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    turningArc (a, v, ω) t =
      a + (v / ((ω : ℂ) * Complex.I)) * (Complex.exp (((ω : ℂ) * Complex.I) * (t : ℂ)) - 1) := by
  by_cases ht : t = 0
  · subst t
    simp
  have hq : (ω : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hω) Complex.I_ne_zero
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  rw [turningArc, dslope_of_ne _ (mul_ne_zero hq htc), slope_def_field,
    sub_zero, Complex.exp_zero]
  field_simp [hq, htc]

/-- A nonzero turn has a circular image with the explicit center and radius. -/
theorem turningArc_mem_circle {a v : ℂ} {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    turningArc (a, v, ω) t ∈
      sphere (a - v / ((ω : ℂ) * Complex.I)) ‖v / ((ω : ℂ) * Complex.I)‖ := by
  have h : turningArc (a, v, ω) t - (a - v / ((ω : ℂ) * Complex.I)) =
      (v / ((ω : ℂ) * Complex.I)) * Complex.exp (((ω : ℂ) * Complex.I) * (t : ℂ)) := by
    rw [turningArc_eq_exp hω]
    ring
  rw [mem_sphere, dist_eq_norm, h, norm_mul]
  rw [mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem continuous_turningArc_eval :
    Continuous (fun q : ArcParameters × ℝ => turningArc q.1 q.2) := by
  unfold turningArc
  have harg : Continuous (fun q : ArcParameters × ℝ =>
      ((q.1.2.2 : ℂ) * Complex.I) * (q.2 : ℂ)) := by fun_prop
  exact continuous_fst.fst.add
    ((continuous_fst.snd.fst.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
      (continuous_exp_dslope_zero.comp harg))

theorem continuous_turningArc (p : ArcParameters) : Continuous (turningArc p) :=
  continuous_turningArc_eval.comp (continuous_const.prodMk continuous_id)

/-- A convergent sequence of arc parameters gives uniform convergence of arcs
on the closed unit interval, even when the limiting total turn is zero. -/
theorem turningArc_uniform_of_tendsto {p : ℕ → ArcParameters} {q : ArcParameters}
    (hp : Tendsto p atTop (𝓝 q)) :
    TendstoUniformlyOn (fun n => turningArc (p n)) (turningArc q) atTop interval := by
  let K := insert q (range p) ×ˢ interval
  have hc : IsCompact K := hp.isCompact_insert_range.prod isCompact_Icc
  have hu := hc.uniformContinuousOn_of_continuous continuous_turningArc_eval.continuousOn
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [Metric.tendsto_nhds.mp hp δ hδ] with n hn s hs
  have hn' : dist (q, s) (p n, s) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm q]
    exact hn
  exact hclose (q, s) ⟨mem_insert _ _, hs⟩ (p n, s) ⟨mem_insert_of_mem _ (mem_range_self n), hs⟩ hn'

/-- Compact families of parameters give a uniformly convergent arc subsequence. -/
theorem exists_turningArc_subsequence {K : Set ArcParameters} (hK : IsCompact K)
    (p : ℕ → ArcParameters) (hp : ∀ n, p n ∈ K) :
    ∃ q ∈ K, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      TendstoUniformlyOn (fun n => turningArc (p (ns n))) (turningArc q) atTop interval := by
  obtain ⟨q, hq, ns, hns, hlim⟩ := hK.isSeqCompact hp
  exact ⟨q, hq, ns, hns, turningArc_uniform_of_tendsto hlim⟩

/-- No nonzero-velocity arc with turn strictly below a full rotation can
repeat a point of the closed unit interval. -/
theorem injOn_turningArc {a v : ℂ} {ω : ℝ} (hv : v ≠ 0) (hω : |ω| < 2 * Real.pi) :
    InjOn (turningArc (a, v, ω)) interval := by
  intro s hs t ht heq
  by_cases hw : ω = 0
  · subst ω
    rw [turningArc_straight, turningArc_straight, add_right_inj,
      mul_right_inj' hv] at heq
    exact_mod_cast heq
  have hq : (ω : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hw) Complex.I_ne_zero
  rw [turningArc_eq_exp hw, turningArc_eq_exp hw, add_right_inj,
    mul_right_inj' (div_ne_zero hv hq), sub_left_inj] at heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hk' : ω * s = ω * t + (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im] using congrArg Complex.im hk
  have habs : |s - t| ≤ 1 := by
    apply abs_le.mpr
    exact ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  have hsmall : |ω * (s - t)| < 2 * Real.pi := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg ω) habs).trans_lt hω
  have hk0 : k = 0 := by
    by_contra hne
    have hkabs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have he : ω * (s - t) = (k : ℝ) * (2 * Real.pi) := by linarith only [hk']
    rw [he, abs_mul, abs_of_pos Real.two_pi_pos] at hsmall
    exact hsmall.not_ge (le_mul_of_one_le_left Real.two_pi_pos.le hkabs)
  rw [hk0, Int.cast_zero, zero_mul, add_zero, mul_right_inj' hw] at hk'
  exact hk'

/-- A full turn returns to its starting point. Distinct endpoints therefore
rule out either full-turn limit under a weak sweep bound. -/
theorem abs_turn_lt_of_endpoints_ne {a v : ℂ} {ω : ℝ} (hω : |ω| ≤ 2 * Real.pi)
    (hne : turningArc (a, v, ω) 0 ≠ turningArc (a, v, ω) 1) :
    |ω| < 2 * Real.pi := by
  by_contra! h
  have he : |ω| = 2 * Real.pi := hω.antisymm h
  have exp_full : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
  have hωne : ω ≠ 0 := by intro hz; simp [hz] at he
  have hperiod : Complex.exp ((ω : ℂ) * Complex.I) = 1 := by
    by_cases hp : 0 ≤ ω
    · rw [abs_of_nonneg hp] at he
      rw [he, exp_full]
    · rw [abs_of_neg (lt_of_not_ge hp)] at he
      rw [show ω = -(2 * Real.pi) by linarith only [he], Complex.ofReal_neg, neg_mul,
        Complex.exp_neg, exp_full, inv_one]
  exact hne (by rw [turningArc_zero, turningArc_eq_exp hωne]; simp [hperiod])

/-- The velocity at each point is the initial velocity rotated by the
corresponding fraction of the total turn. -/
theorem hasDerivAt_turningArc (p : ArcParameters) (t : ℝ) :
    HasDerivAt (turningArc p)
      (p.2.1 * Complex.exp (((p.2.2 : ℂ) * Complex.I) * (t : ℂ))) t := by
  rcases p with ⟨a, v, ω⟩
  have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) t
    exact (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
  by_cases hw : ω = 0
  · subst ω
    rw [show turningArc (a, v, 0) = (fun s : ℝ => a + v * (s : ℂ)) from
      funext (turningArc_straight a v)]
    have h := (hc.const_mul v).const_add a
    rw [mul_one] at h
    change HasDerivAt _ (v * Complex.exp (((0 : ℝ) : ℂ) * Complex.I * (t : ℂ))) t
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    exact h
  · let q : ℂ := (ω : ℂ) * Complex.I
    have hq : q ≠ 0 := mul_ne_zero (by exact_mod_cast hw) Complex.I_ne_zero
    have he : HasDerivAt (fun s : ℝ => Complex.exp (q * (s : ℂ)))
        (Complex.exp (q * (t : ℂ)) * q) t := by
      have h := hc.const_mul q
      rw [mul_one] at h
      exact (Complex.hasDerivAt_exp (q * (t : ℂ))).comp t h
    rw [show turningArc (a, v, ω) =
      (fun s : ℝ => a + (v / q) * (Complex.exp (q * (s : ℂ)) - 1)) from
      funext (turningArc_eq_exp hw)]
    change HasDerivAt _ (v * Complex.exp (q * (t : ℂ))) t
    have hderiv : v * Complex.exp (q * (t : ℂ)) =
        (v / q) * (Complex.exp (q * (t : ℂ)) * q) := by field_simp [hq]
    rw [hderiv]
    exact ((he.sub_const 1).const_mul (v / q)).const_add a

theorem turningArc_tangent_orthogonal_radius (v : ℂ) (ω : ℝ) :
    ⟪v, v / ((ω : ℂ) * Complex.I)⟫_ℝ = 0 := by
  rw [Complex.inner, div_mul_eq_mul_div, Complex.mul_conj]
  simp [Complex.div_re, Complex.mul_re, Complex.mul_im]

/-- The arc in the exact Euclidean plane of the registered statement. -/
def planeTurningArc (p : ArcParameters) : Curve :=
  fun t => Complex.orthonormalBasisOneI.repr (turningArc p t)

theorem planeTurningArc_uniform_of_tendsto {p : ℕ → ArcParameters} {q : ArcParameters}
    (hp : Tendsto p atTop (𝓝 q)) :
    TendstoUniformlyOn (fun n => planeTurningArc (p n)) (planeTurningArc q) atTop interval := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  exact (Metric.tendstoUniformlyOn_iff.mp (turningArc_uniform_of_tendsto hp) ε hε).mono
    (fun n hn t ht => by simpa only [planeTurningArc,
      Complex.orthonormalBasisOneI.repr.isometry.dist_eq] using hn t ht)

/-- The closed-disk, endpoint and angle certificates imply that the arc is a
genuine crosscut. Endpoint separation excludes a zero velocity and a full turn;
the angle certificate excludes coincidence with the support circle. -/
theorem isCrosscut_planeTurningArc {U : Set Plane} {a v : ℂ} {ω κ : ℝ}
    {c : Plane} {r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hw : |ω| ≤ 2 * Real.pi)
    (hne : planeTurningArc (a, v, ω) 0 ≠ planeTurningArc (a, v, ω) 1)
    (h0 : planeTurningArc (a, v, ω) 0 ∈ frontier U)
    (h1 : planeTurningArc (a, v, ω) 1 ∈ frontier U)
    (hball : ball c r ⊆ U) (hclosed : MapsTo (planeTurningArc (a, v, ω)) interval (closedBall c r))
    (ha : planeTurningArc (a, v, ω) 0 ∈ sphere c r)
    (hb : planeTurningArc (a, v, ω) 1 ∈ sphere c r)
    (hangle : κ * ‖v‖ * r ≤
      |⟪Complex.orthonormalBasisOneI.repr v, planeTurningArc (a, v, ω) 0 - c⟫_ℝ|) :
    IsCrosscut U (planeTurningArc (a, v, ω)) := by
  let i := Complex.orthonormalBasisOneI.repr
  let p : ArcParameters := (a, v, ω)
  have hv : v ≠ 0 := by
    intro hz
    exact hne (by simp [planeTurningArc, turningArc, hz])
  have hne' : turningArc p 0 ≠ turningArc p 1 := fun h => hne (congrArg i h)
  have hturn := abs_turn_lt_of_endpoints_ne hw hne'
  have hc : ContinuousOn (planeTurningArc p) interval :=
    (i.continuous.comp (continuous_turningArc p)).continuousOn
  have hi : InjOn (planeTurningArc p) interval := fun _ hs _ ht h =>
    injOn_turningArc hv hturn hs ht (i.injective h)
  by_cases hw0 : ω = 0
  · subst ω
    refine isCrosscut_of_limit_segment hc hi h0 h1 hball
      (mem_closedBall.mpr (mem_sphere.mp ha).le) (mem_closedBall.mpr (mem_sphere.mp hb).le)
      (fun t ht => ?_)
    refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel _ _, ?_⟩
    have hs : v * (t : ℂ) = t • v := mul_comm _ _
    simp only [planeTurningArc, turningArc_straight, turningArc_zero, Complex.ofReal_one,
      mul_one, hs, map_add, map_smul]
    module
  · let S : EuclideanGeometry.Sphere Plane := ⟨c, r⟩
    let T : EuclideanGeometry.Sphere Plane :=
      ⟨i (a - v / ((ω : ℂ) * Complex.I)), ‖v / ((ω : ℂ) * Complex.I)‖⟩
    have hT (t : ℝ) : planeTurningArc p t ∈ T :=
      EuclideanGeometry.mem_sphere.mpr ((i.isometry.dist_eq _ _).trans
        (mem_sphere.mp (turningArc_mem_circle hw0 t)))
    have hTS : T ≠ S := by
      intro heq
      have he : i (a - v / ((ω : ℂ) * Complex.I)) = c :=
        congrArg EuclideanGeometry.Sphere.center heq
      have hvq : planeTurningArc p 0 - c = i (v / ((ω : ℂ) * Complex.I)) := by
        rw [← he]
        change i (turningArc p 0) - i _ = _
        rw [turningArc_zero, ← i.map_sub]
        congr 1
        dsimp [p]
        abel
      change κ * ‖v‖ * r ≤ |⟪i v, planeTurningArc p 0 - c⟫_ℝ| at hangle
      rw [hvq, i.inner_map_map, turningArc_tangent_orthogonal_radius, abs_zero] at hangle
      exact (mul_pos (mul_pos hκ (norm_pos_iff.mpr hv)) hr).not_ge hangle
    exact isCrosscut_of_limit_circular_arc hTS hc hi h0 h1 hball hclosed (fun t _ => hT t) ha hb

end

end Mo510489
