import Mo510489.Twist
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Normalizing domains with unbounded complement

Use sparse logarithmic radii so the principal arguments already form
1-Lipschitz data. Mathlib's real-valued Lipschitz extension fills the gaps.
-/

namespace Mo510489

open Set
open scoped InnerProductSpace ComplexConjugate
open OMA.S_mo_510489

private theorem exists_separated_log_radii {E : Set ℂ} (hE : ¬ Bornology.IsBounded E) :
    ∃ z : ℕ → ℂ, (∀ n, z n ∈ E) ∧ (∀ n : ℕ, (n : ℝ) + 1 ≤ ‖z n‖) ∧
      ∀ n, Real.log ‖z n‖ + 2 * Real.pi ≤ Real.log ‖z (n + 1)‖ := by
  classical
  have hex (r : ℝ) : ∃ w ∈ E, r < ‖w‖ := by
    by_contra! h
    exact hE (isBounded_iff_forall_norm_le.mpr ⟨r, h⟩)
  choose pick hpE hp using hex
  let bound (w : ℂ) := max (‖w‖ + 1) (Real.exp (Real.log ‖w‖ + 2 * Real.pi))
  let z : ℕ → ℂ := Nat.rec (pick 1) (fun _ w => pick (bound w))
  have hmem (n : ℕ) : z n ∈ E := by
    cases n with
    | zero => exact hpE 1
    | succ n => exact hpE (bound (z n))
  have hgrow (n : ℕ) : ‖z n‖ + 1 < ‖z (n + 1)‖ :=
    (le_max_left _ _).trans_lt (hp (bound (z n)))
  have hnorm (n : ℕ) : (n : ℝ) + 1 ≤ ‖z n‖ := by
    induction n with
    | zero => simpa [z] using (hp 1).le
    | succ n hn =>
      push_cast
      linarith [hgrow n]
  refine ⟨z, hmem, hnorm, fun n => ?_⟩
  have h := (le_max_right (‖z n‖ + 1)
    (Real.exp (Real.log ‖z n‖ + 2 * Real.pi))).trans_lt (hp (bound (z n)))
  have hlog := Real.log_le_log (Real.exp_pos _) h.le
  simpa only [Real.log_exp] using hlog

private theorem exists_lipschitz_log_interpolant {t a : ℕ → ℝ}
    (hgap : ∀ n, t n + 2 * Real.pi ≤ t (n + 1))
    (ha : ∀ n, |a n| ≤ Real.pi) :
    ∃ φ : ℝ → ℝ, LipschitzWith 1 φ ∧ ∀ n, φ (t n) = a n := by
  classical
  have hπ := Real.pi_pos
  have hmono : StrictMono t := strictMono_nat_of_lt_succ fun n => by linarith [hgap n]
  let f (x : ℝ) : ℝ := if h : x ∈ range t then a (Classical.choose h) else 0
  have hf (n : ℕ) : f (t n) = a n := by
    dsimp only [f]
    rw [dif_pos (mem_range_self n)]
    exact congrArg a (hmono.injective (Classical.choose_spec (mem_range_self n)))
  have hpair (m n : ℕ) (hmn : m < n) : dist (a n) (a m) ≤ dist (t n) (t m) := by
    have hs := hmono.monotone (Nat.succ_le_of_lt hmn)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono hmn).le)]
    have hb := abs_sub (a n) (a m)
    linarith [hgap m, ha n, ha m]
  have hlip : LipschitzOnWith 1 f (range t) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    rw [hf n, hf m, NNReal.coe_one, one_mul]
    rcases lt_trichotomy m n with h | rfl | h
    · exact hpair m n h
    · simp
    · rw [dist_comm (a n), dist_comm (t n)]
      exact hpair n m h
  obtain ⟨φ, hφ, heq⟩ := hlip.extend_real
  exact ⟨φ, hφ, fun n => (heq (mem_range_self n)).symm.trans (hf n)⟩

private theorem radialTwist_of_phase {φ : ℝ → ℝ} {z d : ℂ} (hz : z ≠ 0) (hd : ‖d‖ = 1)
    (hφ : φ (Real.log ‖z‖) = Complex.arg (d * conj z)) :
    radialTwist φ z = (‖z‖ : ℂ) * d := by
  have hnorm : ‖d * conj z‖ = ‖z‖ := by simp [hd]
  have hphase := Complex.norm_mul_exp_arg_mul_I (d * conj z)
  rw [hnorm, mul_comm (_ : ℂ) Complex.I] at hphase
  have hprod : z * conj z = (‖z‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_pow]
  have hne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  apply (mul_right_inj' hne).mp
  rw [radialTwist, hφ]
  let p := Complex.exp (Complex.I * (Complex.arg (d * conj z) : ℂ))
  change (‖z‖ : ℂ) * (z * p) = _
  calc
    (‖z‖ : ℂ) * (z * p) = z * ((‖z‖ : ℂ) * p) := by ring
    _ = z * (d * conj z) := by rw [hphase]
    _ = d * (z * conj z) := by ring
    _ = (‖z‖ : ℂ) * ((‖z‖ : ℂ) * d) := by rw [hprod]; ring

/-- Prescribe arbitrary unit directions at a sequence of points in an unbounded set. -/
theorem exists_twist_on_rays {E : Set ℂ} (hE : ¬ Bornology.IsBounded E)
    (d : ℕ → ℂ) (hd : ∀ n, ‖d n‖ = 1) :
    ∃ (φ : ℝ → ℝ) (z : ℕ → ℂ), LipschitzWith 1 φ ∧
      (∀ n, z n ∈ E) ∧ (∀ n : ℕ, (n : ℝ) + 1 ≤ ‖z n‖) ∧
      ∀ n, radialTwist φ (z n) = (‖z n‖ : ℂ) * d n := by
  obtain ⟨z, hmem, hnorm, hgap⟩ := exists_separated_log_radii hE
  obtain ⟨φ, hφ, hval⟩ := exists_lipschitz_log_interpolant hgap
    (fun n => Complex.abs_arg_le_pi (d n * conj (z n)))
  refine ⟨φ, z, hφ, hmem, hnorm, fun n => radialTwist_of_phase ?_ (hd n) (hval n)⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact norm_pos_iff.mp (by linarith [hnorm n])

private def axisDirection : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

private theorem norm_axisDirection (j : Fin 4) : ‖axisDirection j‖ = 1 := by
  fin_cases j <;> simp [axisDirection]

private theorem exists_axis_inner_pos {v : ℂ} (hv : v ≠ 0) :
    ∃ j : Fin 4, 0 < ⟪axisDirection j, v⟫_ℝ := by
  by_contra! h
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have hre : v.re = 0 := by
    norm_num [axisDirection, Complex.inner, Complex.mul_re] at h₀ h₁
    linarith
  have him : v.im = 0 := by
    rw [show axisDirection (2 : Fin 4) = Complex.I from rfl] at h₂
    rw [show axisDirection (3 : Fin 4) = -Complex.I from rfl] at h₃
    norm_num [Complex.inner, Complex.mul_re] at h₂ h₃
    linarith
  exact hv (Complex.ext (by simpa using hre) (by simpa using him))

private theorem exists_twist_meets_halfPlanes {E : Set ℂ} (hE : ¬ Bornology.IsBounded E) :
    ∃ φ : ℝ → ℝ, LipschitzWith 1 φ ∧
      ∀ v : ℂ, v ≠ 0 → ∀ b : ℝ, ∃ w ∈ E, b < ⟪radialTwist φ w, v⟫_ℝ := by
  let j (n : ℕ) : Fin 4 := ⟨n % 4, Nat.mod_lt _ (by decide)⟩
  obtain ⟨φ, z, hφ, hz, hnorm, hval⟩ :=
    exists_twist_on_rays hE (fun n => axisDirection (j n)) (fun n => norm_axisDirection (j n))
  refine ⟨φ, hφ, fun v hv b => ?_⟩
  obtain ⟨k, hk⟩ := exists_axis_inner_pos hv
  obtain ⟨N, hN⟩ := exists_nat_gt (b / ⟪axisDirection k, v⟫_ℝ)
  let n : ℕ := 4 * N + k.val
  have hnk : j n = k := by
    apply Fin.ext
    change (4 * N + k.val) % 4 = k.val
    rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt k.isLt]
  have hNn : (N : ℝ) ≤ (n : ℝ) := by
    dsimp [n]
    norm_cast
    omega
  refine ⟨z n, hz n, ?_⟩
  rw [hval, hnk]
  change b < ⟪‖z n‖ • axisDirection k, v⟫_ℝ
  rw [real_inner_smul_left]
  exact ((div_lt_iff₀ hk).mp hN).trans_le
    (mul_le_mul_of_nonneg_right (by linarith [hnorm n]) hk.le)

/-- Every open half-plane meets the image of an unbounded planar set under
some homeomorphism with forward and inverse Lipschitz constants at most 2. -/
theorem exists_bilipschitz_meets_halfPlanes {E : Set Plane} (hE : ¬ Bornology.IsBounded E) :
    ∃ e : Plane ≃ₜ Plane, LipschitzWith 2 e ∧ LipschitzWith 2 e.symm ∧
      ∀ v : Plane, v ≠ 0 → ∀ b : ℝ, ∃ z ∈ e '' E, b < ⟪z, v⟫_ℝ := by
  let i := Complex.orthonormalBasisOneI.repr.symm
  have himg : ¬ Bornology.IsBounded (i '' E) := by
    intro h
    obtain ⟨R, hR⟩ := h.exists_norm_le
    apply hE
    refine isBounded_iff_forall_norm_le.mpr ⟨R, fun z hz => ?_⟩
    simpa only [i.norm_map] using hR (i z) (mem_image_of_mem i hz)
  obtain ⟨φ, hφ, hhit⟩ := exists_twist_meets_halfPlanes himg
  obtain ⟨e, he, hei, heq⟩ := exists_plane_radialTwist φ hφ
  refine ⟨e, he, hei, fun v hv b => ?_⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := hhit (i v) (fun h => hv (i.injective (by simpa using h))) b
  refine ⟨e z, mem_image_of_mem e hz, ?_⟩
  rw [show ⟪e z, v⟫_ℝ = ⟪i (e z), i v⟫_ℝ from (i.inner_map_map _ _).symm, heq z]
  exact hlt

end Mo510489
