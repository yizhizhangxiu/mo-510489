import Mo510489.BishopTreeArrival

/-! # Initial-scale cost of angular stopping on a finite rooted traversal -/

namespace Mo510489

open Set Metric Filter
open scoped Topology NNReal
open OMA.S_mo_510489 (Plane)

noncomputable section

/-- Sum a one-sided bound over the prefix ending at an arbitrary parameter.
The bound on the last piece is only needed up to that parameter. -/
private theorem sum_prefix_bound {g : ℝ → ℝ}
    (w : ℕ → ℝ) (n : ℕ) (hw : Monotone w) {t L : ℝ} (ht : t ∈ Icc (w 0) (w n))
    (hstep : ∀ i < n, ∀ u ∈ Icc (w i) (w (i+1)), u ≤ t →
      g u - g (w i) ≤ L * (u-w i)) :
    g t - g (w 0) ≤ L * (t-w 0) := by
  have H (k : ℕ) (hk : k ≤ n) :
      g (min t (w k)) - g (w 0) ≤ L * (min t (w k) - w 0) := by
    induction k with
    | zero => simp [min_eq_right ht.1]
    | succ k ih =>
      have hprev := ih (Nat.le_of_succ_le hk)
      by_cases h : t ≤ w k
      · simpa [min_eq_left h, min_eq_left (h.trans (hw (Nat.le_succ k)))] using hprev
      · have hkt := le_of_not_ge h
        rw [min_eq_right hkt] at hprev
        have hnext := hstep k (Nat.lt_of_succ_le hk) (min t (w (k+1)))
          ⟨le_min hkt (hw (Nat.le_succ k)), min_le_right _ _⟩ (min_le_left _ _)
        linarith only [hprev, hnext]
  simpa only [min_eq_left ht.2] using H n le_rfl

/-- Along an oriented traversal the possible loss of scale is bounded by
the parameter length times the center speed. This holds on every prefix. -/
theorem scale_drop_on_quadratic_traversal {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {root})) (p : ℝ → T) (v : ℕ → ℝ) (n : ℕ) (hv : Monotone v)
    {K : ℝ≥0} (hK : LipschitzOnWith K p (Icc (v 0) (v n)))
    (hpieces : ∀ i < n, ∃ f : ℝ → Plane, HasQuadraticParam f ∧ Function.Injective f ∧
      Continuous f ∧ (∀ t ∈ Icc (v i) (v (i+1)), (p t).val.val = f t) ∧
      ∀ t ∈ Ioc (v i) (v (i+1)), ∀ᶠ s in 𝓝[Ioo (v i) t] t,
        (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) root)
    (q : Plane) {t : ℝ} (ht : t ∈ Icc (v 0) (v n)) :
    let R u := rootFarArcScale hp hr hproper q (p u).val
    R (v 0) - R t ≤ (3 + 2 * Real.pi) * K * (t-v 0) := by
  intro R
  have h := sum_prefix_bound (g := fun u => -R u) v n hv ht (L := (3 + 2 * Real.pi) * K) (by
    intro i hi u hu _
    rcases eq_or_lt_of_le hu.1 with h | h
    · simp [h]
    obtain ⟨f,hf,hinj,hcont,he,hdir⟩ := hpieces i hi
    have hsub : Icc (v i) u ⊆ Icc (v 0) (v n) :=
      Icc_subset_Icc (hv (Nat.zero_le _)) (hu.2.trans (hv (Nat.succ_le_of_lt hi)))
    obtain ⟨cuts,H⟩ := scale_drop_along_quadratic hp hproper hr hf hinj hcont (v i) u
    have hval : LipschitzOnWith K (fun z => (p z).val) (Icc (v i) u) :=
      LipschitzOnWith.of_dist_le_mul (fun _ hx _ hy => hK.dist_le_mul _ (hsub hx) _ (hsub hy))
    have hdrop := H (v i) u h _ K hval
      (fun z hz => ⟨he z ⟨hz.1.le,hz.2.le.trans hu.2⟩,hz⟩) q
      (fun z hz _ => ⟨he z ⟨hz.1.le,hz.2.trans hu.2⟩,hdir z ⟨hz.1,hz.2.trans hu.2⟩⟩)
    change R (v i) - R u ≤ _ at hdrop
    linarith only [hdrop])
  linarith only [h]

/-- A first angle crossing costs a definite multiple of the initial scale.
The constant is independent of the number of pieces and of the minimum
pole distance later in the traversal. -/
theorem first_angle_crossing_at_initial_scale {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {root})) (p : ℝ → T) (v : ℕ → ℝ) (n : ℕ) (hv : Monotone v)
    {K : ℝ≥0} (hK : LipschitzOnWith K p (Icc (v 0) (v n)))
    (hpieces : ∀ i < n, ∃ f : ℝ → Plane, HasQuadraticParam f ∧ Function.Injective f ∧
      Continuous f ∧ (∀ t ∈ Icc (v i) (v (i+1)), (p t).val.val = f t) ∧
      ∀ t ∈ Ioc (v i) (v (i+1)), ∀ᶠ s in 𝓝[Ioo (v i) t] t,
        (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) root)
    (q : Plane) (hq : q ≠ root) (hsafe : ∀ x : T, q ∉ rootMedialFarArc hp hr hproper x.val)
    {κ : ℝ} :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M u := rootFarArcSineMax hp hr hproper (e q) (p u).val
    let R := rootFarArcScale hp hr hproper q (p (v 0)).val
    M (v 0) < κ → κ ≤ M (v n) →
      ∃ t ∈ Ioc (v 0) (v n), M t = κ ∧ (∀ s ∈ Ico (v 0) t, M s < κ) ∧
        IsGreatest (M '' Icc (v 0) t) κ ∧
        (κ - M (v 0)) * R ≤ 128 * (3 + 2 * Real.pi) * K * (t-v 0) := by
  intro e M R ha hb
  obtain ⟨δ,hδ,hfloor,H⟩ := first_angle_crossing_on_piecewise_quadratic_traversal
    hp hr hproper T p v n hv hK hpieces q hq hsafe
  obtain ⟨t,ht,he,hbefore,hmax,_⟩ := H κ ha hb
  refine ⟨t,ht,he,hbefore,hmax,?_⟩
  let A := (3 + 2 * Real.pi) * (K : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hR : 0 < R := hδ.trans_le (hfloor _ ⟨le_rfl,hv (Nat.zero_le n)⟩)
  have htime : 0 ≤ A * (t-v 0) := mul_nonneg hA (sub_nonneg.mpr ht.1.le)
  by_cases hlong : R / 2 ≤ A * (t-v 0)
  · have hgap : κ - M (v 0) ≤ 1 := by
      have hstart := (rootFarArcSineMax_mem_unit hp hr hproper (e q) (p (v 0)).val).1
      have hend := (rootFarArcSineMax_mem_unit hp hr hproper (e q) (p (v n)).val).2
      change 0 ≤ M (v 0) at hstart
      change M (v n) ≤ 1 at hend
      linarith only [hb,hstart,hend]
    calc
      _ ≤ R := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hgap hR.le
      _ ≤ 128 * (A * (t-v 0)) := by linarith only [hlong,htime]
      _ = _ := by dsimp [A]; ring
  · have hsmall (z : ℝ) (hz : z ∈ Icc (v 0) t) :
        R / 2 ≤ rootFarArcScale hp hr hproper q (p z).val := by
      have hdrop := scale_drop_on_quadratic_traversal hp hr hproper T p v n hv hK hpieces q
        (show z ∈ Icc (v 0) (v n) from ⟨hz.1,hz.2.trans ht.2⟩)
      change R - _ ≤ A * (z-v 0) at hdrop
      have hlen := mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2 (v 0)) hA
      linarith only [hdrop,hlen,lt_of_not_ge hlong]
    have hhalf : 0 < R / 2 := half_pos hR
    have hangle := sum_prefix_bound (g := M) v n hv (show t ∈ Icc (v 0) (v n) from ⟨ht.1.le,ht.2⟩)
      (L := 64 * (3 + 2 * Real.pi) * K / (R/2)) (by
        intro i hi u hu hut
        rcases eq_or_lt_of_le hu.1 with hue | hue
        · simp [hue]
        obtain ⟨f,hf,hinj,hcont,hparam,hdir⟩ := hpieces i hi
        have hsub : Icc (v i) u ⊆ Icc (v 0) (v n) :=
          Icc_subset_Icc (hv (Nat.zero_le _)) (hu.2.trans (hv (Nat.succ_le_of_lt hi)))
        exact angle_rise_across_quadratic_edge hp hr hproper hf hinj hcont T p hue (hK.mono hsub)
          (fun z hz => hparam z ⟨hz.1,hz.2.trans hu.2⟩)
          (fun z hz => hdir z ⟨hz.1,hz.2.trans hu.2⟩) q hq hsafe hhalf
          (fun z hz => hsmall z ⟨(hv (Nat.zero_le i)).trans hz.1.le,hz.2.le.trans hut⟩))
    change M t = κ at he
    rw [he,div_mul_eq_mul_div,le_div_iff₀ hhalf] at hangle
    linarith only [hangle]

end

end Mo510489
