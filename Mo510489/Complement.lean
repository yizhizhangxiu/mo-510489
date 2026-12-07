import Mo510489.Normalization
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Unboundedness of the complement and the reduction to half-plane-free domains
-/

namespace Mo510489

open Set
open scoped InnerProductSpace
open OMA.S_mo_510489 hiding IsSimplyConnected

/-- The registered path and based homotopy condition implies Mathlib's
simply connectedness of the same domain. -/
theorem simplyConnected_of_registered {U : Set Plane}
    (hs : OMA.S_mo_510489.IsSimplyConnected U) : IsSimplyConnected U := by
  rw [isSimplyConnected_iff_exists_homotopy_refl_forall_mem]
  constructor
  · obtain ⟨x, hx⟩ := hs.1
    refine ⟨x, hx, fun y hy => ?_⟩
    obtain ⟨γ, hγ⟩ := hs.2.1 x hx y hy
    let p : Path x y :=
      ⟨⟨fun t => γ t, hγ.1.domRestrict⟩, hγ.2.2.1, hγ.2.2.2⟩
    exact ⟨p, fun t => hγ.2.1 t.property⟩
  · intro x p hp
    have hpath : IsPath U x x p.extend := by
      refine ⟨p.continuous_extend.continuousOn, ?_, p.extend_zero, p.extend_one⟩
      intro s hs
      rw [p.extend_apply hs]
      exact hp ⟨s, hs⟩
    obtain ⟨H, hHc, hHU, hends, hbased⟩ := hs.2.2 x (by simpa using hp 0) p.extend hpath
    let valPair (p : unitInterval × unitInterval) : ℝ × ℝ := (p.1.val, p.2.val)
    have hc : Continuous valPair :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    let F : p.Homotopy (Path.refl x) :=
      { toFun := H ∘ valPair
        continuous_toFun := hHc.comp_continuous hc (fun t => ⟨t.1.property, t.2.property⟩)
        map_zero_left := fun s => (hends s s.property).1.trans (p.extend_apply s.property)
        map_one_left := fun s => (hends s s.property).2
        prop' := by
          intro t s hs
          rcases hs with hs | hs
          · have he : s = 0 := hs
            subst s
            exact (hbased t t.property).1.trans p.source.symm
          · have he : s = 1 := hs
            subst s
            exact (hbased t t.property).2.trans p.target.symm }
    exact ⟨F, fun t => hHU (show valPair t ∈ interval ×ˢ interval from ⟨t.1.property, t.2.property⟩)⟩

private theorem unbounded_complement_complex {U : Set ℂ} (hopen : IsOpen U)
    (hs : IsSimplyConnected U) {a : ℂ} (ha : a ∉ U) : ¬ Bornology.IsBounded Uᶜ := by
  intro hbounded
  obtain ⟨M, hM⟩ := hbounded.exists_norm_le
  let R : ℝ := max M 0 + ‖a‖ + 1
  have hR : 0 < R := by
    dsimp [R]
    linarith [le_max_right M (0 : ℝ), norm_nonneg a]
  let p (t : ℝ) : ℂ := t * Complex.I
  let loop (t : ℝ) : ℂ := a + (R : ℂ) * Complex.exp (p t)
  have hp : Continuous p := Complex.continuous_ofReal.mul continuous_const
  have hloop : Continuous loop :=
    continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp hp))
  have hsub (t : ℝ) : loop t - a = (R : ℂ) * Complex.exp (p t) := by simp [loop]
  have hmem (t : ℝ) : loop t ∈ U := by
    by_contra h
    have hb := hM (loop t) h
    have htriangle := norm_sub_le (loop t) a
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      Complex.norm_exp_ofReal_mul_I, mul_one] at htriangle
    dsimp [R] at htriangle
    linarith [le_max_left M (0 : ℝ)]
  obtain ⟨f, hfc, hf⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs hopen
    (continuous_id.sub continuous_const).continuousOn (g := fun z => z - a) (by
      rintro ⟨z, hz, hza⟩
      exact ha ((sub_eq_zero.mp hza) ▸ hz))
  have hexp (t : ℝ) : Complex.exp (f (loop t)) = (R : ℂ) * Complex.exp (p t) :=
    (hf (hmem t)).trans (hsub t)
  let l (t : ℝ) := f (loop t) - f (loop 0)
  have hl : Continuous l := (hfc.comp_continuous hloop hmem).sub continuous_const
  have hpzero : p 0 = 0 := by simp [p]
  let expLift (z : ℂ) : {w : ℂ // w ≠ 0} := ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  have heq : expLift ∘ l = expLift ∘ p := by
    funext t
    apply Subtype.ext
    change Complex.exp (f (loop t) - f (loop 0)) = Complex.exp (p t)
    rw [Complex.exp_sub, hexp, hexp, hpzero, Complex.exp_zero, mul_one, mul_div_cancel_left₀]
    exact_mod_cast hR.ne'
  have hlp : l = p :=
    Complex.isCoveringMap_exp.eq_of_comp_eq hl hp heq 0 (by simp [l, hpzero])
  have hturn : loop (2 * Real.pi) = loop 0 := by
    have hexpturn : Complex.exp (p (2 * Real.pi)) = 1 := by
      simp [p, Complex.exp_two_pi_mul_I]
    simp [loop, hexpturn, hpzero]
  have hzero : p (2 * Real.pi) = 0 := by
    rw [← hlp]
    simp [l, hturn]
  have hne : (↑(2 * Real.pi) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  exact (mul_ne_zero hne Complex.I_ne_zero) hzero

/-- A proper simply connected open domain has unbounded complement. -/
theorem unbounded_complement_of_registered {U : Set Plane} (hopen : IsOpen U)
    (hs : OMA.S_mo_510489.IsSimplyConnected U) (hproper : U ≠ univ) :
    ¬ Bornology.IsBounded Uᶜ := by
  intro hbounded
  let i := Complex.orthonormalBasisOneI.repr.symm
  have hne : Uᶜ.Nonempty := by
    by_contra h
    exact hproper (by simpa using Set.not_nonempty_iff_eq_empty.mp h)
  obtain ⟨a, ha⟩ := hne
  have hia : i a ∉ i '' U := by
    rintro ⟨b, hb, hab⟩
    exact ha (i.injective hab ▸ hb)
  have hc : (i '' U)ᶜ = i '' Uᶜ := by
    ext z
    obtain ⟨x, rfl⟩ := i.surjective z
    simp only [mem_compl_iff, i.injective.mem_set_image]
  have himg : Bornology.IsBounded ((i '' U)ᶜ) := by
    rw [hc]
    exact i.isometry.lipschitz.isBounded_image hbounded
  exact unbounded_complement_complex (i.toHomeomorph.isOpenMap _ hopen)
    ((i.toHomeomorph.isSimplyConnected_image (s := U)).mpr (simplyConnected_of_registered hs)) hia himg

/-- Every open half-plane contains a point of the complement. -/
def ComplementMeetsOpenHalfPlanes (U : Set Plane) : Prop :=
  ∀ v : Plane, v ≠ 0 → ∀ b : ℝ, ∃ z ∉ U, b < ⟪z, v⟫_ℝ

/-- The normalization is fully supplied for the half-plane condition in the proof. -/
theorem crosscutDecomposition_of_halfPlane_restriction (A : ℝ) (hA : 1 ≤ A)
    (restricted : ∀ U : Set Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U →
      ComplementMeetsOpenHalfPlanes U → Decomposes U A) :
    CrosscutDecomposition := by
  apply crosscutDecomposition_of_normalization ComplementMeetsOpenHalfPlanes A hA restricted
  intro U hopen hs hproper
  obtain ⟨e, he, hei, hhit⟩ :=
    exists_bilipschitz_meets_halfPlanes (unbounded_complement_of_registered hopen hs hproper)
  refine ⟨e, he, hei, fun v hv b => ?_⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := hhit v hv b
  exact ⟨e z, fun ⟨w, hw, heq⟩ => hz (e.injective heq ▸ hw), hlt⟩

end Mo510489
