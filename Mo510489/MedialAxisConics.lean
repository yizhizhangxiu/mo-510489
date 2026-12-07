import Mo510489.MedialAxisMaximality
import Mathlib.Topology.Algebra.Polynomial

/-!
# Line and parabola candidates for polygonal medial axes

The active feature of an edge is an endpoint or its supporting line.
Two distinct closest points give a point–point, line–line, or
point–line bisector. The resulting parametrizations have degree at most two.
-/

namespace Mo510489

open Set Metric
open scoped InnerProductSpace
open OMA.S_mo_510489

noncomputable section

private def rot (u : Plane) : Plane := WithLp.toLp 2 ![-u 1, u 0]

@[simp] private theorem rot_zero_coord (u : Plane) : rot u 0 = -u 1 := rfl
@[simp] private theorem rot_one_coord (u : Plane) : rot u 1 = u 0 := rfl

private theorem plane_inner (u w : Plane) :
    ⟪u, w⟫_ℝ = u 0 * w 0 + u 1 * w 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]

private theorem plane_sq (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, plane_inner]
  ring

private theorem rot_inner (u : Plane) : ⟪u, rot u⟫_ℝ = 0 := by
  rw [plane_inner]; simp; ring

private theorem rot_norm (u : Plane) : ‖rot u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [plane_sq, plane_sq]; simp; ring

private theorem frame_sq (u x : Plane) :
    ‖u‖ ^ 2 * ‖x‖ ^ 2 = ⟪u, x⟫_ℝ ^ 2 + ⟪rot u, x⟫_ℝ ^ 2 := by
  rw [plane_sq, plane_sq, plane_inner, plane_inner]
  simp
  ring

private theorem frame_expansion {u : Plane} (hu : u ≠ 0) (x : Plane) :
    x = (⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u + (⟪rot u, x⟫_ℝ / ‖u‖ ^ 2) • rot u := by
  have hv := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  let z := (⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u + (⟪rot u, x⟫_ℝ / ‖u‖ ^ 2) • rot u
  have h0 : x 0 = z 0 := by
    simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, plane_inner,
      rot_zero_coord, rot_one_coord]
    field_simp [hv]
    rw [plane_sq]
    ring
  have h1 : x 1 = z 1 := by
    simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, plane_inner,
      rot_zero_coord, rot_one_coord]
    field_simp [hv]
    rw [plane_sq]
    ring
  change x = z
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- A line perpendicular to a nonzero direction meets a support circle
in at most two points. -/
theorem eq_or_eq_of_common_circle_projection {u x a b z : Plane} {r : ℝ}
    (hu : u ≠ 0) (ha : a ∈ sphere x r) (hb : b ∈ sphere x r) (hz : z ∈ sphere x r)
    (hab : a ≠ b) (hp : ⟪u, b-x⟫_ℝ = ⟪u, a-x⟫_ℝ)
    (hzp : ⟪u, z-x⟫_ℝ = ⟪u, a-x⟫_ℝ) : z = a ∨ z = b := by
  have hsq {c : Plane} (hc : c ∈ sphere x r) (h : ⟪u, c-x⟫_ℝ = ⟪u, a-x⟫_ℝ) :
      ⟪rot u, c-x⟫_ℝ ^ 2 = ⟪rot u, a-x⟫_ℝ ^ 2 := by
    have hc' := frame_sq u (c-x)
    have ha' := frame_sq u (a-x)
    rw [← dist_eq_norm, mem_sphere.mp hc, h] at hc'
    rw [← dist_eq_norm, mem_sphere.mp ha] at ha'
    linarith
  have eq_of {c d : Plane} (h : ⟪u,c-x⟫_ℝ = ⟪u,d-x⟫_ℝ)
      (h' : ⟪rot u,c-x⟫_ℝ = ⟪rot u,d-x⟫_ℝ) : c = d := by
    apply sub_left_injective (b := x)
    calc
      c-x = _ := frame_expansion hu _
      _ = d-x := by rw [h, h']; exact (frame_expansion hu _).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq hb hp) with h | h
  · exact False.elim (hab (eq_of hp h).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq hz hzp) with h' | h'
  · exact Or.inl (eq_of hzp h')
  · exact Or.inr (eq_of (hzp.trans hp.symm) (h'.trans h.symm))

private def lineParam (n : Plane) (k t : ℝ) : Plane :=
  (k / ‖n‖ ^ 2) • n + t • rot n

private theorem exists_lineParam {n x : Plane} (hn : n ≠ 0) {k : ℝ}
    (hx : ⟪n, x⟫_ℝ = k) : ∃ t, lineParam n k t = x := by
  exact ⟨⟪rot n, x⟫_ℝ / ‖n‖ ^ 2, by simpa only [lineParam, hx] using (frame_expansion hn x).symm⟩

private theorem lineParam_injective {n : Plane} (hn : n ≠ 0) (k : ℝ) :
    Function.Injective (lineParam n k) := by
  intro s t h
  have hrot : rot n ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [rot_norm]
    exact norm_ne_zero_iff.mpr hn
  exact (smul_left_injective ℝ hrot) (add_left_cancel h)

private def parabolaParam (p u : Plane) (h t : ℝ) : Plane :=
  p + (t / ‖u‖ ^ 2) • u + (((t ^ 2 - h ^ 2) / (2 * h)) / ‖u‖ ^ 2) • rot u

private theorem parabolaParam_injective {u : Plane} (hu : u ≠ 0) (p : Plane) (h : ℝ) :
    Function.Injective (parabolaParam p u h) := by
  intro s t he
  have hA := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hi := congrArg (inner ℝ u) he
  simp only [parabolaParam, inner_add_right, real_inner_smul_right, rot_inner,
    mul_zero, add_zero, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hA] at hi
  exact add_left_cancel hi

private def unitNormal (a b : Plane) : Plane := ‖b - a‖⁻¹ • rot (b - a)

private theorem inner_unitNormal (a b x : Plane) :
    ⟪unitNormal a b, x - a⟫_ℝ = ⟪rot (b - a), x - a⟫_ℝ / ‖b - a‖ := by
  rw [unitNormal, real_inner_smul_left, div_eq_mul_inv, mul_comm]

private theorem closest_eq_sub_normal_of_inner {a b x : Plane} (hab : a ≠ b)
    (h₀ : 0 ≤ edgeProjectionParam x a b) (h₁ : edgeProjectionParam x a b ≤ 1) :
    closestOnEdge x a b = x - ⟪unitNormal a b, x - a⟫_ℝ • unitNormal a b := by
  let u := b - a
  let q := (⟪rot u, x - a⟫_ℝ / ‖u‖ ^ 2) • rot u
  have hu : u ≠ 0 := sub_ne_zero.mpr hab.symm
  have hx : x - a = (edgeProjectionParam x a b) • u + q := by
    simpa only [edgeProjectionParam, real_inner_comm (x - a) u] using frame_expansion hu (x - a)
  have hq : ⟪unitNormal a b, x - a⟫_ℝ • unitNormal a b = q := by
    rw [inner_unitNormal, unitNormal, smul_smul]
    change (⟪rot u, x - a⟫_ℝ / ‖u‖ * ‖u‖⁻¹) • rot u =
      (⟪rot u, x - a⟫_ℝ / ‖u‖ ^ 2) • rot u
    rw [div_eq_mul_inv, pow_two, div_eq_mul_inv, mul_inv, mul_assoc]
  rw [hq, closestOnEdge, min_eq_right h₁, max_eq_right h₀, AffineMap.lineMap_apply_module']
  have he : (edgeProjectionParam x a b) • u = x - a - q := by rw [hx]; abel
  change (edgeProjectionParam x a b) • u + a = x - q
  rw [he]; abel

private theorem dist_sq_inner_projection {a b x : Plane} (hab : a ≠ b)
    (h₀ : 0 ≤ edgeProjectionParam x a b) (h₁ : edgeProjectionParam x a b ≤ 1) :
    dist x (closestOnEdge x a b) ^ 2 = ⟪unitNormal a b, x - a⟫_ℝ ^ 2 := by
  have hn : ‖unitNormal a b‖ = 1 := by
    unfold unitNormal
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), rot_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))]
  rw [closest_eq_sub_normal_of_inner hab h₀ h₁, dist_eq_norm, sub_sub_cancel, norm_smul,
    Real.norm_eq_abs, hn, mul_one, sq_abs]

private def pointBisectorLevel (a b : Plane) : ℝ := (‖b‖ ^ 2 - ‖a‖ ^ 2) / 2

private theorem point_bisector_eq {a b x : Plane} (h : dist x a = dist x b) :
    ⟪b - a, x⟫_ℝ = pointBisectorLevel a b := by
  have h' := congrArg (fun d : ℝ => d ^ 2) h
  rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real] at h'
  rw [inner_sub_left, real_inner_comm x b, real_inner_comm x a, pointBisectorLevel]
  linarith

private def combinedNormal (u w : Plane) (addNormals : Bool) : Plane :=
  if addNormals then u + w else u - w

private def combinedLevel (u w a c : Plane) (addNormals : Bool) : ℝ :=
  if addNormals then ⟪u, a⟫_ℝ + ⟪w, c⟫_ℝ else ⟪u, a⟫_ℝ - ⟪w, c⟫_ℝ

private theorem support_bisector_eq {a b c d x : Plane} (hab : a ≠ b) (hcd : c ≠ d)
    (hₐ₀ : 0 ≤ edgeProjectionParam x a b) (hₐ₁ : edgeProjectionParam x a b ≤ 1)
    (hc₀ : 0 ≤ edgeProjectionParam x c d) (hc₁ : edgeProjectionParam x c d ≤ 1)
    (hne : closestOnEdge x a b ≠ closestOnEdge x c d)
    (heq : dist x (closestOnEdge x a b) = dist x (closestOnEdge x c d)) :
    ∃ addNormals : Bool,
      combinedNormal (unitNormal a b) (unitNormal c d) addNormals ≠ 0 ∧
      ⟪combinedNormal (unitNormal a b) (unitNormal c d) addNormals, x⟫_ℝ =
        combinedLevel (unitNormal a b) (unitNormal c d) a c addNormals := by
  let u := unitNormal a b
  let w := unitNormal c d
  let s := ⟪u, x - a⟫_ℝ
  let t := ⟪w, x - c⟫_ℝ
  have hs : closestOnEdge x a b = x - s • u := closest_eq_sub_normal_of_inner hab hₐ₀ hₐ₁
  have ht : closestOnEdge x c d = x - t • w := closest_eq_sub_normal_of_inner hcd hc₀ hc₁
  have hsq : s ^ 2 = t ^ 2 :=
    (dist_sq_inner_projection hab hₐ₀ hₐ₁).symm.trans
      ((congrArg (· ^ 2 : ℝ → ℝ) heq).trans (dist_sq_inner_projection hcd hc₀ hc₁))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · refine ⟨false, ?_, ?_⟩
    · intro hn
      have huw : u = w := sub_eq_zero.mp hn
      exact hne (by rw [hs, ht, h, huw])
    · change ⟪u - w, x⟫_ℝ = ⟪u, a⟫_ℝ - ⟪w, c⟫_ℝ
      dsimp [s, t] at h
      rw [inner_sub_right, inner_sub_right] at h
      rw [inner_sub_left]
      linarith
  · refine ⟨true, ?_, ?_⟩
    · intro hn
      have huw : u = -w := eq_neg_of_add_eq_zero_left hn
      exact hne (by rw [hs, ht, h, huw, neg_smul_neg])
    · change ⟪u + w, x⟫_ℝ = ⟪u, a⟫_ℝ + ⟪w, c⟫_ℝ
      dsimp [s, t] at h
      rw [inner_sub_right, inner_sub_right] at h
      rw [inner_add_left]
      linarith

private def focusOffset (p a b : Plane) : ℝ := ⟪rot (b - a), p - a⟫_ℝ

private theorem point_support_bisector_eq {a b p x : Plane} (hab : a ≠ b)
    (h₀ : 0 ≤ edgeProjectionParam x a b) (h₁ : edgeProjectionParam x a b ≤ 1)
    (hne : p ≠ closestOnEdge x a b)
    (heq : dist x p = dist x (closestOnEdge x a b)) :
    focusOffset p a b ≠ 0 ∧ ∃ t, parabolaParam p (b - a) (focusOffset p a b) t = x := by
  let u := b - a
  let h := focusOffset p a b
  let s := ⟪u, x - p⟫_ℝ
  let t := ⟪rot u, x - p⟫_ℝ
  have hu : u ≠ 0 := sub_ne_zero.mpr hab.symm
  have hu' := norm_ne_zero_iff.mpr hu
  have hth : ⟪rot u, x - a⟫_ℝ = t + h := by
    rw [show x - a = (x - p) + (p - a) by abel, inner_add_right]
    rfl
  have hsq := (congrArg (· ^ 2 : ℝ → ℝ) heq).trans (dist_sq_inner_projection hab h₀ h₁)
  rw [dist_eq_norm, inner_unitNormal] at hsq
  change ‖x - p‖ ^ 2 = (⟪rot u, x - a⟫_ℝ / ‖u‖) ^ 2 at hsq
  rw [hth, div_pow] at hsq
  have hs₁ := frame_sq u (x - p)
  change ‖u‖ ^ 2 * ‖x - p‖ ^ 2 = s ^ 2 + t ^ 2 at hs₁
  rw [hsq, mul_div_cancel₀ _ (pow_ne_zero 2 hu')] at hs₁
  have hg : s ^ 2 - h ^ 2 = 2 * h * t := by nlinarith only [hs₁]
  have hh : h ≠ 0 := by
    intro hh'
    have hs0 : s = 0 := by rw [hh'] at hg; nlinarith only [hg]
    have he : edgeProjectionParam x a b = ⟪u, p - a⟫_ℝ / ‖u‖ ^ 2 := by
      change ⟪x - a, u⟫_ℝ / ‖u‖ ^ 2 = _
      rw [real_inner_comm u (x - a), show x - a = (x - p) + (p - a) by abel,
        inner_add_right, show ⟪u, x - p⟫_ℝ = 0 from hs0, zero_add]
    have hp := frame_expansion hu (p - a)
    change p - a = (⟪u, p - a⟫_ℝ / ‖u‖ ^ 2) • u + (h / ‖u‖ ^ 2) • rot u at hp
    rw [hh', zero_div, zero_smul, add_zero, ← he] at hp
    apply hne
    rw [closestOnEdge, min_eq_right h₁, max_eq_right h₀, AffineMap.lineMap_apply_module', ← hp]
    abel
  have htv : (s ^ 2 - h ^ 2) / (2 * h) = t := (div_eq_iff (mul_ne_zero (by norm_num) hh)).mpr
    (by simpa only [mul_comm t] using hg)
  refine ⟨hh, s, ?_⟩
  change p + (s / ‖u‖ ^ 2) • u + (((s ^ 2 - h ^ 2) / (2 * h)) / ‖u‖ ^ 2) • rot u = x
  rw [htv]
  have hx := frame_expansion hu (x - p)
  change x - p = (s / ‖u‖ ^ 2) • u + (t / ‖u‖ ^ 2) • rot u at hx
  rw [add_assoc, ← hx]
  abel

/-- Point pairs, pairs of supporting lines with a choice of sign, or one
point and one supporting line. -/
abbrev BisectorCode (m : ℕ) :=
  (Fin (m + 1) × Fin (m + 1)) ⊕ ((Fin m × Fin m × Bool) ⊕ (Fin (m + 1) × Fin m))

/-- The candidate line or parabola for a pair of boundary features. -/
def bisectorParam {m : ℕ} (v : Fin (m + 1) → Plane) : BisectorCode m → ℝ → Plane
  | .inl (i, j) => lineParam (v j - v i) (pointBisectorLevel (v i) (v j))
  | .inr (.inl (i, j, addNormals)) =>
      let a := v i.castSucc
      let b := v i.succ
      let c := v j.castSucc
      let d := v j.succ
      lineParam (combinedNormal (unitNormal a b) (unitNormal c d) addNormals)
        (combinedLevel (unitNormal a b) (unitNormal c d) a c addNormals)
  | .inr (.inr (k, i)) =>
      parabolaParam (v k) (v i.succ - v i.castSucc) (focusOffset (v k) (v i.castSucc) (v i.succ))


/-- A plane curve given by vector coefficients of degree at most two. -/
def HasQuadraticParam (f : ℝ → Plane) : Prop :=
  ∃ c u v : Plane, ∀ t, f t = c + t • u + t ^ 2 • v

private theorem lineParam_hasQuadraticParam (n : Plane) (k : ℝ) :
    HasQuadraticParam (lineParam n k) := by
  refine ⟨(k / ‖n‖ ^ 2) • n, rot n, 0, fun t => ?_⟩
  simp [lineParam]

/-- The candidate parametrizations retain their straight or quadratic
form, including the degenerate candidates. -/
theorem bisectorParam_hasQuadraticParam {m : ℕ} (v : Fin (m + 1) → Plane)
    (k : BisectorCode m) : HasQuadraticParam (bisectorParam v k) := by
  rcases k with ⟨i, j⟩ | ⟨i, j, s⟩ | ⟨i, j⟩
  · exact lineParam_hasQuadraticParam _ _
  · exact lineParam_hasQuadraticParam _ _
  · let p := v i
    let u := v j.succ - v j.castSucc
    let h := focusOffset p (v j.castSucc) (v j.succ)
    change HasQuadraticParam (parabolaParam p u h)
    refine ⟨p + ((-h ^ 2 / (2 * h)) / ‖u‖ ^ 2) • rot u,
      (‖u‖ ^ 2)⁻¹ • u, ((2 * h)⁻¹ / ‖u‖ ^ 2) • rot u, fun t => ?_⟩
    rw [parabolaParam, smul_smul, smul_smul]
    rw [sub_div, sub_div, sub_smul]
    simp only [div_eq_mul_inv, neg_mul, neg_smul]
    abel_nf
    rw [mul_assoc]
    abel

private theorem exists_endpoint_or_supported {m : ℕ} (v : Fin (m + 1) → Plane)
    (x : Plane) (i : Fin m) :
    (∃ k : Fin (m + 1), closestOnEdge x (v i.castSucc) (v i.succ) = v k) ∨
      (0 ≤ edgeProjectionParam x (v i.castSucc) (v i.succ) ∧
        edgeProjectionParam x (v i.castSucc) (v i.succ) ≤ 1) := by
  let t := edgeProjectionParam x (v i.castSucc) (v i.succ)
  by_cases h₀ : t ≤ 0
  · left
    refine ⟨i.castSucc, ?_⟩
    change AffineMap.lineMap (v i.castSucc) (v i.succ) (max 0 (min 1 t)) = _
    rw [min_eq_right (h₀.trans zero_le_one), max_eq_left h₀, AffineMap.lineMap_apply_zero]
  · by_cases h₁ : 1 ≤ t
    · left
      refine ⟨i.succ, ?_⟩
      change AffineMap.lineMap (v i.castSucc) (v i.succ) (max 0 (min 1 t)) = _
      rw [min_eq_left h₁, max_eq_right zero_le_one, AffineMap.lineMap_apply_one]
    · exact Or.inr ⟨(lt_of_not_ge h₀).le, (lt_of_not_ge h₁).le⟩

/-- A tie of two distinct nearest projections lies on an injective
point–point, line–line, or point–line bisector parametrization. -/
theorem exists_bisectorParam_of_two_projections {m : ℕ} (v : Fin (m + 1) → Plane)
    (hne : ∀ i : Fin m, v i.castSucc ≠ v i.succ)
    {x : Plane} (i j : Fin m)
    (hij : closestOnEdge x (v i.castSucc) (v i.succ) ≠ closestOnEdge x (v j.castSucc) (v j.succ))
    (hd : dist x (closestOnEdge x (v i.castSucc) (v i.succ)) =
      dist x (closestOnEdge x (v j.castSucc) (v j.succ))) :
    ∃ k : BisectorCode m, Function.Injective (bisectorParam v k) ∧ x ∈ range (bisectorParam v k) := by
  have mixed (k : Fin (m + 1)) (l : Fin m)
      (h₀ : 0 ≤ edgeProjectionParam x (v l.castSucc) (v l.succ))
      (h₁ : edgeProjectionParam x (v l.castSucc) (v l.succ) ≤ 1)
      (hneq : v k ≠ closestOnEdge x (v l.castSucc) (v l.succ))
      (he : dist x (v k) = dist x (closestOnEdge x (v l.castSucc) (v l.succ))) :
      ∃ c : BisectorCode m, Function.Injective (bisectorParam v c) ∧
        x ∈ range (bisectorParam v c) := by
    obtain ⟨_, t, ht⟩ := point_support_bisector_eq (hne l) h₀ h₁ hneq he
    exact ⟨.inr (.inr (k, l)), parabolaParam_injective (sub_ne_zero.mpr (hne l).symm) _ _, t, ht⟩
  rcases exists_endpoint_or_supported v x i with ⟨a, ha⟩ | ⟨hi₀, hi₁⟩ <;>
    rcases exists_endpoint_or_supported v x j with ⟨b, hb⟩ | ⟨hj₀, hj₁⟩
  · rw [ha, hb] at hij hd
    have hn : v b - v a ≠ 0 := sub_ne_zero.mpr hij.symm
    obtain ⟨t, ht⟩ := exists_lineParam hn (point_bisector_eq hd)
    exact ⟨.inl (a, b), lineParam_injective hn _, t, ht⟩
  · rw [ha] at hij hd
    exact mixed a j hj₀ hj₁ hij hd
  · rw [hb] at hij hd
    exact mixed b i hi₀ hi₁ hij.symm hd.symm
  · obtain ⟨s, hnormal, hs⟩ := support_bisector_eq (hne i) (hne j) hi₀ hi₁ hj₀ hj₁ hij hd
    obtain ⟨t, ht⟩ := exists_lineParam hnormal hs
    exact ⟨.inr (.inl (i, j, s)), lineParam_injective hnormal _, t, ht⟩

/-- The medial axis of a Jordan polygon is covered by finitely many
injectively parametrized lines and parabolas. -/
theorem JordanPolygon.exists_medialAxis_bisector_cover {P : Set Plane} (hp : JordanPolygon P) :
    ∃ (m : ℕ) (v : Fin (m + 1) → Plane),
      (frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ)) ∧
      ∀ x ∈ medialAxis P, ∃ k : BisectorCode m, Function.Injective (bisectorParam v k) ∧
        x ∈ range (bisectorParam v k) := by
  obtain ⟨m, v, _, _, hF, hne, _⟩ := hp.exists_indexed_frontier
  refine ⟨m, v, hF, ?_⟩
  intro x hx
  obtain ⟨i, j, _, hij, hd⟩ := medialAxis_exists_bisector_of_indexed_frontier hp.1 hF hx
  exact exists_bisectorParam_of_two_projections v hne i j hij hd

open Polynomial in
theorem bisectorParam_has_polynomial_coordinates {m : ℕ} (v : Fin (m + 1) → Plane)
    (k : BisectorCode m) :
    ∃ f : Fin 2 → Polynomial ℝ, ∀ t i, bisectorParam v k t i = (f i).eval t := by
  have line (n : Plane) (s : ℝ) : ∃ f : Fin 2 → Polynomial ℝ,
      ∀ t i, lineParam n s t i = (f i).eval t := by
    exact ⟨fun i => C ((s / ‖n‖ ^ 2) * n i) + X * C (rot n i), by
      intro t i
      simp only [lineParam, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eval_add,
        eval_mul, eval_C, eval_X]⟩
  rcases k with ⟨i, j⟩ | ⟨i, j, s⟩ | ⟨k, i⟩
  · apply line
  · apply line
  · let a := v k
    let u := v i.succ - v i.castSucc
    let h := focusOffset a (v i.castSucc) (v i.succ)
    refine ⟨fun j => C (a j) + X * C ((‖u‖ ^ 2)⁻¹ * u j) +
      (X ^ 2 - C (h ^ 2)) * C ((2 * h)⁻¹ * (‖u‖ ^ 2)⁻¹ * rot u j), ?_⟩
    intro t j
    change parabolaParam a u h t j = _
    simp only [parabolaParam, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eval_add,
      eval_mul, eval_C, eval_X, eval_sub, eval_pow, div_eq_mul_inv]
    ring

/-- A nondegenerate candidate has an affine inverse on its image.
This also gives its inverse parameter a continuous extension to the plane. -/
theorem bisectorParam_has_affine_inverse {m : ℕ} {v : Fin (m + 1) → Plane}
    {k : BisectorCode m} (hinj : Function.Injective (bisectorParam v k)) :
    ∃ (u : Plane) (c : ℝ), ∀ t, ⟪u, bisectorParam v k t⟫_ℝ + c = t := by
  have hrot0 : rot (0 : Plane) = 0 := norm_eq_zero.mp (by rw [rot_norm, norm_zero])
  have line (n : Plane) (s : ℝ) (hi : Function.Injective (lineParam n s)) :
      ∃ (u : Plane) (c : ℝ), ∀ t, ⟪u, lineParam n s t⟫_ℝ + c = t := by
    have hn : n ≠ 0 := by
      rintro rfl
      exact hi.ne (zero_ne_one : (0 : ℝ) ≠ 1) (by simp [lineParam, hrot0])
    have hnorm : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
    refine ⟨(‖n‖ ^ 2)⁻¹ • rot n, 0, fun t => ?_⟩
    rw [add_zero, lineParam, real_inner_smul_left, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm n (rot n), rot_inner, mul_zero, zero_add,
      real_inner_self_eq_norm_sq, rot_norm, mul_comm t, ← mul_assoc, inv_mul_cancel₀ hnorm, one_mul]
  rcases k with ⟨i, j⟩ | ⟨i, j, s⟩ | ⟨k, i⟩
  · exact line _ _ hinj
  · exact line _ _ hinj
  · let p := v k
    let u := v i.succ - v i.castSucc
    let h := focusOffset p (v i.castSucc) (v i.succ)
    change Function.Injective (parabolaParam p u h) at hinj
    have hu : u ≠ 0 := by
      intro he
      apply hinj.ne (zero_ne_one : (0 : ℝ) ≠ 1)
      simp [parabolaParam, he, hrot0]
    have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    refine ⟨u, -⟪u, p⟫_ℝ, fun t => ?_⟩
    change ⟪u, parabolaParam p u h t⟫_ℝ + -⟪u, p⟫_ℝ = t
    rw [parabolaParam, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, rot_inner, mul_zero, add_zero, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm]
    ring

end

end Mo510489
