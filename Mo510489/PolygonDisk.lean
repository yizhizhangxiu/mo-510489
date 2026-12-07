import Mo510489.PolygonOuterBoundary
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# From the polygonal boundary to a disk

The boundary parametrization descends to a homeomorphism from the circle.
An ambient extension carries the open disk onto the bounded region and
transports its based contractions.
-/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489

noncomputable section

/-- A parametrized simple closed curve is homeomorphic to the additive circle. -/
def simpleLoopHomeomorph {γ : Curve} (hc : ContinuousOn γ interval)
    (hi : InjOn γ (Ico 0 1)) (hl : γ 0 = γ 1) :
    AddCircle (1 : ℝ) ≃ₜ (γ '' interval) := by
  let lift : AddCircle (1 : ℝ) → Plane := AddCircle.liftIco 1 0 γ
  have hlt (x : AddCircle (1 : ℝ)) : ((AddCircle.equivIco 1 0 x : ℝ)) ∈ Ico 0 1 := by
    simpa only [zero_add] using (AddCircle.equivIco 1 0 x).property
  have hmem (x : AddCircle (1 : ℝ)) : lift x ∈ γ '' interval :=
    ⟨_, ⟨(hlt x).1, (hlt x).2.le⟩, rfl⟩
  let f (x : AddCircle (1 : ℝ)) : γ '' interval := ⟨lift x, hmem x⟩
  have hin : Function.Injective f := by
    intro x y hxy
    apply (AddCircle.equivIco 1 0).injective
    apply Subtype.ext
    exact hi (hlt x) (hlt y) (congrArg Subtype.val hxy)
  have hsur : Function.Surjective f := by
    rintro ⟨z, t, ht, rfl⟩
    have hpar {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
        lift (u : AddCircle (1 : ℝ)) = γ u := AddCircle.liftIco_zero_coe_apply hu
    rcases lt_or_eq_of_le ht.2 with h | rfl
    · exact ⟨t, Subtype.ext (hpar ⟨ht.1, h⟩)⟩
    · exact ⟨0, Subtype.ext ((hpar ⟨le_rfl, zero_lt_one⟩).trans hl)⟩
  have hcont : Continuous f :=
    (AddCircle.liftIco_zero_continuous hl hc).subtype_mk hmem
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hin, hsur⟩) hcont

/-- The unit sphere in the registered plane is homeomorphic to the usual
complex circle. -/
def planeUnitSphereHomeomorph : (sphere (0 : Plane) 1) ≃ₜ Circle := by
  let l := Complex.orthonormalBasisOneI.repr.symm
  have h : l '' sphere (0 : Plane) 1 = sphere (0 : ℂ) 1 := by rw [l.image_sphere, map_zero]
  exact (l.toHomeomorph.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr h)

/-- A set homeomorphic to the unit sphere has a simple closed interval
parametrization, in the form used by Jordan–Schönflies. -/
theorem exists_simpleLoop_of_sphereHomeomorph {C : Set Plane} (e : (sphere (0 : Plane) 1) ≃ₜ C) :
    ∃ γ : Curve, ContinuousOn γ interval ∧ γ 0 = γ 1 ∧ InjOn γ (Ico 0 1) ∧
      γ '' interval = C := by
  let h := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).trans
    (planeUnitSphereHomeomorph.symm.trans e)
  let γ (t : ℝ) : Plane := (h (t : AddCircle (1 : ℝ))).val
  have hγ : Continuous γ := continuous_subtype_val.comp
    (h.continuous.comp (AddCircle.continuous_mk' (1 : ℝ)))
  refine ⟨γ, hγ.continuousOn, ?_, ?_, ?_⟩
  · simp [γ, AddCircle.coe_period]
  · intro x hx y hy hxy
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (p := 1)
      (by simpa using hx) (by simpa using hy)).mp
    exact h.injective (Subtype.ext hxy)
  · apply subset_antisymm
    · rintro _ ⟨t, _, rfl⟩
      exact (h (t : AddCircle (1 : ℝ))).property
    · intro x hx
      let q := h.symm ⟨x, hx⟩
      let t := AddCircle.equivIco 1 0 q
      have ht : (t : ℝ) ∈ Ico 0 1 := by simpa only [zero_add] using t.property
      have htq : ((t : ℝ) : AddCircle (1 : ℝ)) = q :=
        (AddCircle.equivIco 1 0).symm_apply_apply q
      exact ⟨t, ⟨ht.1, ht.2.le⟩, by simp [γ, htq, q]⟩

/-- The registered based-loop condition holds on every nonempty convex
plane set by straight-line interpolation. -/
theorem registered_simplyConnected_of_convex {V : Set Plane} (hc : Convex ℝ V)
    (hne : V.Nonempty) : OMA.S_mo_510489.IsSimplyConnected V := by
  refine ⟨hne, ?_, ?_⟩
  · intro x hx y hy
    refine ⟨AffineMap.lineMap x y, ?_, ?_, AffineMap.lineMap_apply_zero _ _,
      AffineMap.lineMap_apply_one _ _⟩
    · apply Continuous.continuousOn
      change Continuous fun t : ℝ => AffineMap.lineMap x y t
      simp only [AffineMap.lineMap_apply_module]
      fun_prop
    · exact fun _ ht => hc.segment_subset hx hy (lineMap_mem_segment ℝ x y ht)
  · intro x hx γ hγ
    let H (p : ℝ × ℝ) := AffineMap.lineMap (γ p.2) x p.1
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    · have hγ' : ContinuousOn (fun p : ℝ × ℝ => γ p.2) (interval ×ˢ interval) :=
        hγ.1.comp continuous_snd.continuousOn (fun _ ht => ht.2)
      unfold H
      simp only [AffineMap.lineMap_apply_module]
      exact (((continuous_const.sub continuous_fst).continuousOn.smul hγ').add
        (continuous_fst.smul continuous_const).continuousOn)
    · exact fun _ ht => hc.segment_subset (hγ.2.1 ht.2) hx (lineMap_mem_segment ℝ _ _ ht.1)
    · exact fun _ _ => ⟨AffineMap.lineMap_apply_zero _ _, AffineMap.lineMap_apply_one _ _⟩
    · intro t _
      change AffineMap.lineMap (γ 0) x t = x ∧ AffineMap.lineMap (γ 1) x t = x
      simp [hγ.2.2.1, hγ.2.2.2]

private theorem eq_ball_of_frontier_sphere {V : Set Plane} (ho : IsOpen V)
    (hb : Bornology.IsBounded V) (hne : V.Nonempty) (hF : frontier V = sphere (0 : Plane) 1) :
    V = ball (0 : Plane) 1 := by
  have hside {S : Set Plane} (hs : IsPreconnected S) (hds : Disjoint S (sphere (0 : Plane) 1))
      (hmeet : (S ∩ V).Nonempty) : S ⊆ V := by
    apply hs.subset_of_closure_inter_subset ho hmeet
    intro y hy
    by_contra hout
    exact disjoint_left.mp hds hy.2 (hF ▸ (ho.frontier_eq.symm ▸ ⟨hy.1, hout⟩))
  have hin : V ⊆ ball (0 : Plane) 1 := by
    intro x hx
    rw [mem_ball_zero_iff]
    by_contra! hle
    have hlt : 1 < ‖x‖ := lt_of_le_of_ne hle (fun heq =>
      disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho)
        (hF.symm ▸ mem_sphere_zero_iff_norm.mpr heq.symm) hx)
    let S := (fun t : ℝ => t • x) '' Ici (1 : ℝ)
    have hs : IsPreconnected S := isPreconnected_Ici.image _ (continuous_id.smul continuous_const).continuousOn
    have hdis : Disjoint S (sphere (0 : Plane) 1) := by
      apply disjoint_left.mpr
      rintro _ ⟨t, ht, rfl⟩ hrs
      have htn : 0 ≤ t := zero_le_one.trans ht
      have heq := mem_sphere_zero_iff_norm.mp hrs
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htn] at heq
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (norm_nonneg x)]
    have hmeet : (S ∩ V).Nonempty := ⟨x, ⟨1, self_mem_Ici, one_smul ℝ x⟩, hx⟩
    have hSV := hside hs hdis hmeet
    obtain ⟨R, hR⟩ := hb.exists_norm_le
    let t := max 1 (R + 1)
    have ht : 1 ≤ t := le_max_left _ _
    have hlt' : R + 1 ≤ t := le_max_right _ _
    have hlarge := hR (t • x) (hSV ⟨t, ht, rfl⟩)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ht)] at hlarge
    nlinarith [mul_nonneg (zero_le_one.trans ht) (sub_nonneg.mpr hle)]
  apply subset_antisymm hin
  apply hside (convex_ball _ _).isPreconnected
  · exact disjoint_left.mpr (fun _ hx hy =>
      (mem_ball_zero_iff.mp hx).ne (mem_sphere_zero_iff_norm.mp hy))
  · exact hne.mono (fun _ hx => ⟨hin hx, hx⟩)

/-- A plane homeomorphism carrying the unit sphere onto the boundary of a
bounded open domain carries the disk onto that domain. -/
theorem image_ball_of_sphere_extension {V : Set Plane} (ho : IsOpen V)
    (hc : IsCompact (closure V)) (hne : V.Nonempty)
    (F : Plane ≃ₜ Plane) (hF : F '' sphere (0 : Plane) 1 = frontier V) :
    F '' ball (0 : Plane) 1 = V := by
  let W := F.symm '' V
  have hw : IsOpen W := F.symm.isOpenMap V ho
  have hWc : IsCompact (closure W) := by
    rw [← F.symm.image_closure]
    exact hc.image F.symm.continuous
  have hWne : W.Nonempty := hne.image _
  have hf : frontier W = sphere (0 : Plane) 1 := by
    rw [← F.symm.image_frontier, ← hF, ← image_comp]
    simp
  have hWB := eq_ball_of_frontier_sphere hw (hWc.isBounded.subset subset_closure) hWne hf
  rw [← hWB, ← image_comp]
  simp

theorem registered_simplyConnected_of_sphere_extension {V : Set Plane} (ho : IsOpen V)
    (hc : IsCompact (closure V)) (hne : V.Nonempty)
    (F : Plane ≃ₜ Plane) (hF : F '' sphere (0 : Plane) 1 = frontier V) :
    OMA.S_mo_510489.IsSimplyConnected V := by
  rw [← image_ball_of_sphere_extension ho hc hne F hF]
  exact simplyConnected_image F (registered_simplyConnected_of_convex (convex_ball _ _)
    ⟨0, mem_ball_self zero_lt_one⟩)

/-- The form of ambient Jordan–Schönflies used by the polygon construction. -/
def PolygonSphereExtension : Prop :=
  ∀ {C : Set Plane}, (sphere (0 : Plane) 1 ≃ₜ C) →
    ∃ F : Plane ≃ₜ Plane, F '' sphere (0 : Plane) 1 = C

/-- An ambient extension theorem supplies the missing simply connected
interiors of the polygonal exhaustion. -/
theorem jordanEnclosure_of_sphere_extension (extend : PolygonSphereExtension)
    {U : Set Plane} (hU : IsOpen U) (hsc : OMA.S_mo_510489.IsSimplyConnected U) :
    JordanEnclosure U := by
  intro W _ _ hWc hWU
  obtain ⟨V, ho, hWV, hVc, hVU, hconn, _, γ, m, t, hm, ht, ht0, ht1, hc, hi, hl, him, he⟩ :=
    exists_relativelyCompact_simple_polygon_boundary hU hsc hWc hWU
  have hb := hVc.isBounded.subset (subset_closure : V ⊆ closure V)
  let e := planeUnitSphereHomeomorph.trans
    ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.trans
      ((simpleLoopHomeomorph hc hi hl).trans (Homeomorph.setCongr him)))
  obtain ⟨F, hF⟩ := extend e
  have hsim := registered_simplyConnected_of_sphere_extension ho hVc hconn.nonempty F hF
  exact ⟨V, ⟨ho, hb, hsim, γ, m, t, hm, ht, ht0, ht1, hc, hi, hl, him, he⟩, hWV, hVc, hVU⟩

/-- A sphere extension and the normalized Bishop decomposition imply the
registered conjecture through the verified polygonal exhaustion. -/
theorem crosscutDecomposition_of_sphere_extension_and_bishop
    (extend : PolygonSphereExtension) (bishop : NormalizedBishopPolygonInput) :
    CrosscutDecomposition :=
  crosscutDecomposition_of_normalized_polygon_inputs
    (fun _ hU hsc _ => jordanEnclosure_of_sphere_extension extend hU hsc) bishop

end

end Mo510489
