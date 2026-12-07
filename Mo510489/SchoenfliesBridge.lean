import Schoenflies.JordanSchoenflies
import Mo510489.PolygonDisk

namespace Mo510489

open Set Metric
open OMA.S_mo_510489

private theorem isJordanCurve_of_sphereHomeomorph {C : Set Plane}
    (e : (sphere (0 : Plane) 1) ≃ₜ C) : Schoenflies.IsJordanCurve C := by
  obtain ⟨γ, hc, hl, hi, hC⟩ := exists_simpleLoop_of_sphereHomeomorph e
  exact ⟨γ, ⟨hc, hl, hi⟩, hC⟩

theorem polygonSphereExtension_of_schoenflies : PolygonSphereExtension := by
  intro C e
  have hS := isJordanCurve_of_sphereHomeomorph (Homeomorph.refl (sphere (0 : Plane) 1))
  obtain ⟨F, hF⟩ := Schoenflies.jordan_schoenflies_of_homeomorph hS
    (isJordanCurve_of_sphereHomeomorph e) e
  refine ⟨F, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hF ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  · intro y hy
    let x := e.symm ⟨y, hy⟩
    have he : e x = ⟨y, hy⟩ := e.apply_symm_apply _
    exact ⟨x.val, x.property, (hF x).trans (congrArg Subtype.val he)⟩

theorem jordanEnclosure_of_schoenflies {U : Set Plane} (ho : IsOpen U)
    (hs : OMA.S_mo_510489.IsSimplyConnected U) : JordanEnclosure U :=
  jordanEnclosure_of_sphere_extension polygonSphereExtension_of_schoenflies ho hs

/-- An arbitrary Jordan polygon is the image of the open unit disk under a
homeomorphism of the plane. -/
theorem JordanPolygon.exists_planeHomeomorph_image_ball {P : Set Plane} (hp : JordanPolygon P) :
    ∃ F : Plane ≃ₜ Plane, F '' ball (0 : Plane) 1 = P := by
  obtain ⟨ho, hb, hs, γ, _, _, _, _, _, _, hc, hi, he, hF, _⟩ := hp
  let e := simpleLoopHomeomorph hc hi he
  have hfront : (sphere (0 : Plane) 1) ≃ₜ frontier P :=
    (planeUnitSphereHomeomorph.trans (AddCircle.homeomorphCircle one_ne_zero).symm).trans
      (e.trans (Homeomorph.setCongr hF))
  obtain ⟨F, h⟩ := polygonSphereExtension_of_schoenflies hfront
  exact ⟨F, image_ball_of_sphere_extension ho hb.isCompact_closure hs.1 F h⟩

theorem exists_jordan_polygon_exhaustion {U : Set Plane} (ho : IsOpen U)
    (hs : OMA.S_mo_510489.IsSimplyConnected U) :
    ∃ P : ℕ → Set Plane, (∀ n, JordanPolygon (P n) ∧ IsOpen (P n) ∧ IsCompact (closure (P n))) ∧
      (∀ n, closure (P n) ⊆ P (n + 1)) ∧ (⋃ n, P n) = U :=
  exists_nested_jordan_polygons_of_enclosure ho hs (jordanEnclosure_of_schoenflies ho hs)

theorem crosscutDecomposition_of_normalized_bishop (bishop : NormalizedBishopPolygonInput) :
    CrosscutDecomposition :=
  crosscutDecomposition_of_sphere_extension_and_bishop polygonSphereExtension_of_schoenflies bishop

end Mo510489
