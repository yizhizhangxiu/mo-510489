import Mo510489.BishopInput
import Mathlib.Analysis.Convex.StrictConvexBetween

/-!
# Inscribed disks and medial contacts

The distance to the complement gives the largest inscribed disk at a fixed
center. Two distinct points of contact make that disk maximal under inclusion.
-/

namespace Mo510489

open Set Metric
open scoped InnerProductSpace
open OMA.S_mo_510489

noncomputable section

/-- The radius of the largest open disk with given center. -/
def clearance (P : Set Plane) (x : Plane) : ℝ := infDist x Pᶜ

/-- Contacts of the centered inscribed disk with the domain boundary. -/
def medialContacts (P : Set Plane) (x : Plane) : Set Plane :=
  frontier P ∩ sphere x (clearance P x)

/-- Points with at least two distinct nearest boundary contacts. -/
def medialAxis (P : Set Plane) : Set Plane :=
  {x ∈ P | ∃ a ∈ medialContacts P x, ∃ b ∈ medialContacts P x, a ≠ b}

theorem ball_clearance_subset (P : Set Plane) (x : Plane) :
    ball x (clearance P x) ⊆ P := ball_infDist_compl_subset

theorem clearance_pos {P : Set Plane} (ho : IsOpen P) (hproper : P ≠ univ)
    {x : Plane} (hx : x ∈ P) : 0 < clearance P x :=
  (ho.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr hproper)).mp
    (fun h => h hx)

theorem medialContacts_nonempty {P : Set Plane} (hproper : P ≠ univ) {x : Plane} (hx : x ∈ P) :
    (medialContacts P x).Nonempty := by
  obtain ⟨z, hz, hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hproper
  exact ⟨z, hz, mem_sphere.mpr ((dist_comm z x).trans hdist.symm)⟩

theorem clearance_eq_infDist_frontier {P : Set Plane} (ho : IsOpen P) (hproper : P ≠ univ)
    {x : Plane} (hx : x ∈ P) : clearance P x = infDist x (frontier P) := by
  obtain ⟨z, hz, hd⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hproper
  apply le_antisymm
  · exact infDist_le_infDist_of_subset
      (fun _ hw hP => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) hw hP) ⟨z, hz⟩
  · rw [show clearance P x = dist x z from hd]
    exact infDist_le_dist_of_mem hz

/-- Inclusion of nonempty open Euclidean balls forces the larger radius
to be at least the distance between the centers plus the smaller radius. -/
theorem dist_add_le_of_ball_subset {x c : Plane} {r R : ℝ} (hr : 0 < r)
    (hsub : ball x r ⊆ ball c R) : dist x c + r ≤ R := by
  have hclosed : closedBall x r ⊆ closedBall c R := by
    rw [← closure_ball x hr.ne']
    exact closure_minimal (hsub.trans ball_subset_closedBall) isClosed_closedBall
  by_cases hxc : x = c
  · subst c
    let u : Plane := EuclideanSpace.single 0 1
    have hu : ‖u‖ = 1 := by simp [u]
    have hz : x + r • u ∈ closedBall x r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, hu, mul_one]
    have hR := mem_closedBall.mp (hclosed hz)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one] at hR
    simpa using hR
  · have hd : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
    let t := r / ‖x - c‖
    let z := x + t • (x - c)
    have ht : 0 < t := div_pos hr hd
    have hmul : t * ‖x - c‖ = r := div_mul_cancel₀ _ hd.ne'
    have hz : z ∈ closedBall x r := by
      rw [mem_closedBall, dist_eq_norm]
      change ‖x + t • (x - c) - x‖ ≤ r
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hmul]
    have hR := mem_closedBall.mp (hclosed hz)
    rw [dist_eq_norm] at hR ⊢
    have hz' : z - c = (1 + t) • (x - c) := by dsimp [z]; rw [add_smul, one_smul]; abel
    rw [hz', norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + t), add_mul,
      one_mul, hmul] at hR
    exact hR

/-- A containing inscribed disk is still tangent at each old contact.
Its center lies on the inward ray through the original center. -/
theorem containing_ball_center_ray {P : Set Plane} (ho : IsOpen P) (hproper : P ≠ univ)
    {x c z : Plane} (hx : x ∈ P) (hz : z ∈ medialContacts P x) {R : ℝ}
    (hsmall : ball x (clearance P x) ⊆ ball c R) (hlarge : ball c R ⊆ P) :
    R = dist c x + clearance P x ∧
      clearance P x • (c - x) = ‖c - x‖ • (x - z) := by
  let r := clearance P x
  have hr : 0 < r := clearance_pos ho hproper hx
  have hc : dist x c + r ≤ R := dist_add_le_of_ball_subset hr hsmall
  have hne : z ∉ P := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) hz.1 h
  have hR : R ≤ dist c z := by
    by_contra! h
    exact hne (hlarge (mem_ball.mpr (by rwa [dist_comm])))
  have hzx : dist x z = r := (dist_comm x z).trans (mem_sphere.mp hz.2)
  have htri := dist_triangle c x z
  rw [hzx] at htri
  have hcr : dist c x + r ≤ R := by simpa only [dist_comm c x] using hc
  have hcontact : dist c z = dist c x + r := htri.antisymm (hcr.trans hR)
  refine ⟨(hR.trans htri).antisymm hcr, ?_⟩
  have hnorm : ‖x - z‖ = r := (dist_eq_norm x z).symm.trans hzx
  have hsum : (c - x) + (x - z) = c - z := by abel
  have hs : ‖(c - x) + (x - z)‖ = ‖c - x‖ + ‖x - z‖ := by
    rw [hsum, ← dist_eq_norm, ← dist_eq_norm, hnorm]
    exact hcontact
  simpa only [hnorm] using (norm_add_eq_iff_real.mp hs)

/-- An inscribed disk at a medial center cannot be strictly enlarged, even
if the center is allowed to change. -/
theorem medialAxis_ball_maximal {P : Set Plane} (ho : IsOpen P) (hproper : P ≠ univ)
    {x c : Plane} (hx : x ∈ medialAxis P) {R : ℝ}
    (hsmall : ball x (clearance P x) ⊆ ball c R) (hlarge : ball c R ⊆ P) :
    c = x ∧ R = clearance P x := by
  obtain ⟨hxP, a, ha, b, hb, hab⟩ := hx
  obtain ⟨hR, hveca⟩ := containing_ball_center_ray ho hproper hxP ha hsmall hlarge
  have hvecb := (containing_ball_center_ray ho hproper hxP hb hsmall hlarge).2
  have heq : c = x := by
    by_contra hne
    have hsame : x - a = x - b := by
      exact (smul_right_injective _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
        (hveca.symm.trans hvecb)
    exact hab (by simpa using hsame)
  subst c
  exact ⟨rfl, by simpa using hR⟩

end

end Mo510489
