import Mo510489.MedialContactTransitions
import Mathlib.Topology.Semicontinuity.Basic

/-! # Directional contact limits at a medial branch point -/

namespace Mo510489

open Set Metric Filter
open scoped Topology InnerProductSpace
open OMA.S_mo_510489 (Plane)

noncomputable section

set_option maxHeartbeats 500000

private theorem dist_sq_shift (x y z : Plane) :
    dist y z ^ 2 =
      dist x z ^ 2 + ‖y - x‖ ^ 2 - 2 * ⟪y - x, z - x⟫_ℝ := by
  rw [dist_eq_norm, dist_eq_norm x z, show y - z = (y - x) - (z - x) by abel,
    norm_sub_sq_real, norm_sub_rev x z]
  ring

private theorem contact_dist_eq {P : Set Plane} {x a : Plane}
    (ha : a ∈ medialContacts P x) : dist x a = clearance P x :=
  (dist_comm _ _).trans (mem_sphere.mp ha.2)

private theorem le_dist_of_mem_frontier {P : Set Plane} (ho : IsOpen P)
    {x a : Plane} (ha : a ∈ frontier P) : clearance P x ≤ dist x a :=
  infDist_le_dist_of_mem (fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) ha h)

/-- A contact of a displaced disk has at least as large a projection on
the displacement direction as every contact of the original disk. -/
theorem medialContact_displacement_inner_ge {P : Set Plane} (ho : IsOpen P)
    {x y a b : Plane} (ha : a ∈ medialContacts P x) (hb : b ∈ medialContacts P y) :
    ⟪y - x, a - x⟫_ℝ ≤ ⟪y - x, b - x⟫_ℝ := by
  have h₁ := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr
    (show dist y b ≤ dist y a from (contact_dist_eq hb).trans_le (le_dist_of_mem_frontier ho ha.1))
  have h₂ := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr
    (show dist x a ≤ dist x b from (contact_dist_eq ha).trans_le (le_dist_of_mem_frontier ho hb.1))
  rw [dist_sq_shift x y b, dist_sq_shift x y a] at h₁
  linarith

/-- A support-circle point with larger projection than a displaced
contact lies in the displaced open disk. -/
theorem mem_ball_of_medialContact_displacement_inner_lt {P : Set Plane} (ho : IsOpen P)
    {x y b w : Plane} (hb : b ∈ medialContacts P y)
    (hw : w ∈ sphere x (clearance P x))
    (h : ⟪y - x, b - x⟫_ℝ < ⟪y - x, w - x⟫_ℝ) :
    w ∈ ball y (clearance P y) := by
  have hwb : dist x w ≤ dist x b :=
    ((dist_comm _ _).trans (mem_sphere.mp hw)).trans_le (le_dist_of_mem_frontier ho hb.1)
  have hdist : dist y w < dist y b := by
    apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq_shift x y w, dist_sq_shift x y b]
    linarith [(sq_le_sq₀ dist_nonneg dist_nonneg).mpr hwb]
  exact mem_ball.mpr ((dist_comm _ _).trans_lt (hdist.trans_eq (contact_dist_eq hb)))

/-- A converging contact on a directed approach lies on the exposed
part of the original contact set in the limiting direction. -/
theorem medialContact_limit_maximizes_direction {ι : Type*} {L : Filter ι} [NeBot L]
    {P : Set Plane} (ho : IsOpen P) {x z v : Plane}
    {y a d : ι → Plane} {k : ι → ℝ}
    (hy : Tendsto y L (𝓝 x)) (ha : Tendsto a L (𝓝 z))
    (hd : Tendsto d L (𝓝 v))
    (hcontact : ∀ᶠ i in L, a i ∈ medialContacts P (y i))
    (hdir : ∀ᶠ i in L, 0 < k i ∧ y i - x = k i • d i) :
    z ∈ medialContacts P x ∧ ∀ w ∈ medialContacts P x,
      ⟪v, w - x⟫_ℝ ≤ ⟪v, z - x⟫_ℝ := by
  have hzF : z ∈ frontier P := isClosed_frontier.mem_of_tendsto ha
    (hcontact.mono fun _ h => h.1)
  have hr : Tendsto (fun i => clearance P (y i)) L (𝓝 (clearance P x)) :=
    ((continuous_infDist_pt Pᶜ).tendsto x).comp hy
  have hdist : dist z x = clearance P x := tendsto_nhds_unique_of_eventuallyEq
    (ha.dist hy) hr (hcontact.mono fun _ h => mem_sphere.mp h.2)
  refine ⟨⟨hzF, mem_sphere.mpr hdist⟩, fun w hw => ?_⟩
  have hineq : ∀ᶠ i in L, ⟪d i, w - x⟫_ℝ ≤ ⟪d i, a i - x⟫_ℝ := by
    filter_upwards [hcontact, hdir] with i hc hk
    have h := medialContact_displacement_inner_ge ho hw hc
    rw [hk.2, real_inner_smul_left, real_inner_smul_left] at h
    exact (mul_le_mul_iff_of_pos_left hk.1).mp h
  have hw' : Tendsto (fun _ : ι => w - x) L (𝓝 (w - x)) := tendsto_const_nhds
  have ha' : Tendsto (fun i => a i - x) L (𝓝 (z - x)) := ha.sub tendsto_const_nhds
  exact le_of_tendsto_of_tendsto (hd.inner hw') (hd.inner ha') hineq

/-- A strictly exposed support-circle point lies in the approaching
disks eventually. The conclusion does not require a derivative of the
clearance function. -/
theorem eventually_mem_ball_of_direction_inner_lt {ι : Type*} {L : Filter ι}
    {P : Set Plane} (ho : IsOpen P) {x z v w : Plane}
    {y a d : ι → Plane} {k : ι → ℝ}
    (ha : Tendsto a L (𝓝 z)) (hd : Tendsto d L (𝓝 v))
    (hcontact : ∀ᶠ i in L, a i ∈ medialContacts P (y i))
    (hdir : ∀ᶠ i in L, 0 < k i ∧ y i - x = k i • d i)
    (hw : w ∈ sphere x (clearance P x)) (h : ⟪v, z - x⟫_ℝ < ⟪v, w - x⟫_ℝ) :
    ∀ᶠ i in L, w ∈ ball (y i) (clearance P (y i)) := by
  have hlt : ∀ᶠ i in L, ⟪d i, a i - x⟫_ℝ < ⟪d i, w - x⟫_ℝ :=
    (hd.inner (ha.sub tendsto_const_nhds)).eventually_lt (hd.inner tendsto_const_nhds) h
  filter_upwards [hcontact, hdir, hlt] with i hc hk hi
  apply mem_ball_of_medialContact_displacement_inner_lt ho hc hw
  rw [hk.2, real_inner_smul_left, real_inner_smul_left]
  exact mul_lt_mul_of_pos_left hi hk.1


private theorem sphere_level_eq_endpoints {x a b w v : Plane} {r : ℝ}
    (hv : v ≠ 0) (hab : a ≠ b)
    (ha : a ∈ sphere x r) (hb : b ∈ sphere x r) (hw : w ∈ sphere x r)
    (hbv : ⟪v, b - x⟫_ℝ = ⟪v, a - x⟫_ℝ)
    (hwv : ⟪v, w - x⟫_ℝ = ⟪v, a - x⟫_ℝ) :
    w = a ∨ w = b := by
  let : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩
  have hsub (z : Plane) (hz : ⟪v, z - x⟫_ℝ = ⟪v, a - x⟫_ℝ) :
      ⟪v, z - a⟫_ℝ = 0 := by
    rw [show z - a = (z - x) - (a - x) by abel, inner_sub_right, hz, sub_self]
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hv
      (sub_ne_zero.mpr hab.symm) (hsub w hwv) (hsub b hbv))
  have hnorm {z : Plane} (hz : z ∈ sphere x r) : ‖z - x‖ = r :=
    (dist_eq_norm _ _).symm.trans (mem_sphere.mp hz)
  have hd : ‖b - a‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))
  have hlin : ‖b - a‖ ^ 2 + 2 * ⟪a - x, b - a⟫_ℝ = 0 := by
    have he : ‖(a - x) + (b - a)‖ ^ 2 = r ^ 2 := by
      rw [show (a - x) + (b - a) = b - x by abel, hnorm hb]
    rw [norm_add_sq_real, hnorm ha] at he
    linarith
  have hquad : t ^ 2 * ‖b - a‖ ^ 2 + 2 * t * ⟪a - x, b - a⟫_ℝ = 0 := by
    have he : ‖(a - x) + t • (b - a)‖ ^ 2 = r ^ 2 := by
      rw [ht, show (a - x) + (w - a) = w - x by abel, hnorm hw]
    rw [norm_add_sq_real, hnorm ha, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right] at he
    linarith
  have hm : (t * (t - 1)) * ‖b - a‖ ^ 2 = 0 := by
    linear_combination hquad - t * hlin
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hd) with h | h
  · left
    rw [h, zero_smul] at ht
    exact sub_eq_zero.mp ht.symm
  · right
    rw [sub_eq_zero.mp h, one_smul] at ht
    exact sub_left_injective ht.symm

private theorem exposed_cap_nonempty {x a b v : Plane} {r : ℝ}
    (hr : 0 < r) (hv : ‖v‖ = 1) (hab : a ≠ b)
    (ha : a ∈ sphere x r) (hb : b ∈ sphere x r)
    (he : ⟪v, b - x⟫_ℝ = ⟪v, a - x⟫_ℝ) :
    (sphere x r ∩ {w | ⟪v, a - x⟫_ℝ < ⟪v, w - x⟫_ℝ}).Nonempty := by
  let w := x + r • v
  have haN : ‖a - x‖ = r := (dist_eq_norm _ _).symm.trans (mem_sphere.mp ha)
  have hbN : ‖b - x‖ = r := (dist_eq_norm _ _).symm.trans (mem_sphere.mp hb)
  have hle : ⟪v, a - x⟫_ℝ ≤ r := by
    simpa [hv, haN] using real_inner_le_norm v (a - x)
  have hlt : ⟪v, a - x⟫_ℝ < r := by
    refine lt_of_le_of_ne hle (fun h => hab ?_)
    have heq (z : Plane) (hz : ‖z - x‖ = r) (hi : ⟪v, z - x⟫_ℝ = r) : z - x = r • v := by
      have hn : ‖(z - x) - r • v‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hv, mul_one,
          real_inner_smul_right, real_inner_comm v (z - x), hi, hz]
        ring
      have hn' : ‖(z - x) - r • v‖ = 0 := by nlinarith only [hn]
      exact sub_eq_zero.mp (norm_eq_zero.mp hn')
    have hh := (heq a haN h).trans (heq b hbN (he.trans h)).symm
    exact sub_left_injective hh
  refine ⟨w, ?_, ?_⟩
  · rw [mem_sphere, dist_eq_norm]
    change ‖x + r • v - x‖ = r
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hv, mul_one]
  · change ⟪v, a - x⟫_ℝ < ⟪v, x + r • v - x⟫_ℝ
    rwa [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]

private theorem connectedComponentIn_subset_exposed_cap {x a b v p : Plane} {r : ℝ}
    {C : Set Plane} (hv : v ≠ 0) (hab : a ≠ b)
    (ha : a ∈ sphere x r) (hb : b ∈ sphere x r) (haC : a ∈ C) (hbC : b ∈ C)
    (he : ⟪v, b - x⟫_ℝ = ⟪v, a - x⟫_ℝ)
    (hp : p ∈ sphere x r \ C) (hpv : ⟪v, a - x⟫_ℝ < ⟪v, p - x⟫_ℝ) :
    connectedComponentIn (sphere x r \ C) p ⊆
      sphere x r ∩ {w | ⟪v, a - x⟫_ℝ < ⟪v, w - x⟫_ℝ} := by
  let K := connectedComponentIn (sphere x r \ C) p
  let f (w : Plane) := ⟪v, w - x⟫_ℝ
  have hf : Continuous f := by unfold f; fun_prop
  have hin : IsPreconnected (f '' K) :=
    isPreconnected_connectedComponentIn.image f hf.continuousOn
  intro w hw
  have hwS := connectedComponentIn_subset _ _ hw
  refine ⟨hwS.1, ?_⟩
  change f a < f w
  by_contra! hwv
  have hβ := hin.Icc_subset (mem_image_of_mem f hw)
    (mem_image_of_mem f (mem_connectedComponentIn hp)) ⟨hwv, hpv.le⟩
  obtain ⟨z, hz, heq⟩ := hβ
  have hzS := connectedComponentIn_subset _ _ hz
  rcases sphere_level_eq_endpoints hv hab ha hb hzS.1 he heq with h | h
  · exact hzS.2 (h.symm ▸ haC)
  · exact hzS.2 (h.symm ▸ hbC)

/-- The root-side near arc at an arrival point is exactly the exposed
gap between the two distinct limiting contacts of the incoming disks. -/
theorem medialNearArc_eq_exposed_cap_of_arrival {ι : Type*} {L : Filter ι} [NeBot L]
    {P : Set Plane} (hp : JordanPolygon P) {x root a₀ b₀ v : Plane}
    (hx : x ∈ medialAxis P) (hroot : root ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hv : ‖v‖ = 1) (hab : a₀ ≠ b₀) {y a b d : ι → Plane} {k : ι → ℝ}
    (hy : Tendsto y L (𝓝 x)) (ha : Tendsto a L (𝓝 a₀)) (hb : Tendsto b L (𝓝 b₀))
    (hd : Tendsto d L (𝓝 v))
    (hcontact : ∀ᶠ i in L, a i ∈ medialContacts P (y i) ∧ b i ∈ medialContacts P (y i))
    (hdir : ∀ᶠ i in L, 0 < k i ∧ y i - x = k i • d i)
    (hbranch : ∀ᶠ i in L, y i ∈ connectedComponentIn (medialAxis P \ {x}) root) :
    let S := sphere x (clearance P x)
    let A := S ∩ {w | ⟪v, a₀ - x⟫_ℝ < ⟪v, w - x⟫_ℝ}
    a₀ ∈ medialContacts P x ∧ b₀ ∈ medialContacts P x ∧ A.Nonempty ∧
    medialNearArc hp hx hroot hproper = A ∧
    ∀ p ∈ A, connectedComponentIn (S \ ({a₀, b₀} : Set Plane)) p = A := by
  let S := sphere x (clearance P x)
  let C := medialContacts P x
  let A := S ∩ {w | ⟪v, a₀ - x⟫_ℝ < ⟪v, w - x⟫_ℝ}
  have hrv := clearance_pos hp.1 hproper hx.1
  have hvn : v ≠ 0 := norm_ne_zero_iff.mp (hv ▸ one_ne_zero)
  obtain ⟨ha₀, hmaxA⟩ := medialContact_limit_maximizes_direction hp.1 hy ha hd
    (hcontact.mono fun _ h => h.1) hdir
  obtain ⟨hb₀, hmaxB⟩ := medialContact_limit_maximizes_direction hp.1 hy hb hd
    (hcontact.mono fun _ h => h.2) hdir
  have hlevel := le_antisymm (hmaxA b₀ hb₀) (hmaxB a₀ ha₀)
  have hAne : A.Nonempty := exposed_cap_nonempty hrv hv hab ha₀.2 hb₀.2 hlevel
  have hAS : A ⊆ S \ C := fun w hw => ⟨hw.1, fun hc => hw.2.not_ge (hmaxA w hc)⟩
  have hAN : A ⊆ medialNearArc hp hx hroot hproper := by
    intro w hw
    have hhit := eventually_mem_ball_of_direction_inner_lt hp.1 ha hd
      (hcontact.mono fun _ h => h.1) hdir hw.1 hw.2
    obtain ⟨i, hiB, hiw⟩ := (hbranch.and hhit).exists
    have hi := connectedComponentIn_subset _ _ hiB
    have hne : x ≠ y i := fun h => hi.2 h.symm
    have hdist : dist x (y i) < clearance P x + clearance P (y i) := by
      have ht := dist_triangle x w (y i)
      rw [dist_comm x w, mem_sphere.mp hw.1] at ht
      exact ht.trans_lt (add_lt_add_right (mem_ball.mp hiw) _)
    let z : overlappingMedialCenters P x := ⟨y i, hi.1, hne, hdist⟩
    have hN := (medialNearArc_eq_iff_puncturedMedialComponent hp hx hroot hi hproper).mpr hiB
    rw [hN, medialNearArc_eq_overlapNearArc hp hx hproper z hi]
    have hu := existsUnique_nearArc_of_medialDisks_overlap hp.1 hproper hx hi.1 hne hdist
    have hEq := hu.unique (overlapNearArc_spec hp.1 hproper hx z)
      ⟨⟨w, hAS hw, rfl⟩, ⟨w, mem_connectedComponentIn (hAS hw), hiw⟩⟩
    rw [hEq]
    exact mem_connectedComponentIn (hAS hw)
  obtain ⟨p, hpA⟩ := hAne
  obtain ⟨z, _, he⟩ := medialNearArc_spec hp hx hroot hproper
  obtain ⟨⟨s, _, hs⟩, _⟩ := overlapNearArc_spec hp.1 hproper hx z
  have hN : medialNearArc hp hx hroot hproper = connectedComponentIn (S \ C) p := by
    have hps := hAN hpA
    rw [← he, hs] at hps ⊢
    exact connectedComponentIn_eq hps
  have hNA : medialNearArc hp hx hroot hproper ⊆ A := by
    rw [hN]
    exact connectedComponentIn_subset_exposed_cap hvn hab ha₀.2 hb₀.2 ha₀ hb₀
      hlevel (hAS hpA) hpA.2
  refine ⟨ha₀, hb₀, ⟨p, hpA⟩, hNA.antisymm hAN, fun q hq => ?_⟩
  have hpair : ({a₀, b₀} : Set Plane) ⊆ C := by
    intro w hw
    rcases mem_insert_iff.mp hw with h | h
    · exact h.symm ▸ ha₀
    · exact (mem_singleton_iff.mp h).symm ▸ hb₀
  have hsPair : S \ C ⊆ S \ ({a₀, b₀} : Set Plane) :=
    fun _ h => ⟨h.1, fun he => h.2 (hpair he)⟩
  refine (connectedComponentIn_subset_exposed_cap hvn hab ha₀.2 hb₀.2 (by simp) (by simp)
    hlevel (hsPair (hAS hq)) hq.2).antisymm ?_
  have hqN := hAN hq
  rw [hN] at hqN
  intro w hw
  apply connectedComponentIn_mono q hsPair
  rw [← connectedComponentIn_eq hqN, ← hN]
  exact hAN hw


private theorem medialNearArc_subset_contactFreeCircle {P : Set Plane}
    (hp : JordanPolygon P) {x y : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) :
    medialNearArc hp hx hy hproper ⊆ sphere x (clearance P x) \ medialContacts P x := by
  obtain ⟨z, _, he⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨p, _, hp'⟩, _⟩ := overlapNearArc_spec hp.1 hproper hx z
  rw [← he, hp']
  exact connectedComponentIn_subset _ _

/-- Every far-arc point at a branch arrival is a limit of far-arc
points of the approaching disks when two distinct incoming contacts
converge. The incoming disks may have additional contacts. -/
theorem rootMedialFarArc_point_approximated_of_arrival {ι : Type*} {L : Filter ι} [NeBot L]
    {P : Set Plane} (hp : JordanPolygon P) {root : Plane} (hroot : root ∈ medialAxis P)
    (hproper : P ≠ univ) {x : ↥(medialAxis P \ {root})} {y : ι → ↥(medialAxis P \ {root})}
    {a₀ b₀ v : Plane} (hv : ‖v‖ = 1) (hab : a₀ ≠ b₀)
    {a b d : ι → Plane} {k : ι → ℝ}
    (hy : Tendsto (fun i => (y i).val) L (𝓝 x.val))
    (ha : Tendsto a L (𝓝 a₀)) (hb : Tendsto b L (𝓝 b₀))
    (hd : Tendsto d L (𝓝 v))
    (hcontact : ∀ᶠ i in L, a i ∈ medialContacts P (y i).val ∧
      b i ∈ medialContacts P (y i).val)
    (hdir : ∀ᶠ i in L, 0 < k i ∧ (y i).val - x.val = k i • d i)
    (hbranch : ∀ᶠ i in L, (y i).val ∈ connectedComponentIn (medialAxis P \ {x.val}) root)
    {w : Plane} (hw : w ∈ rootMedialFarArc hp hroot hproper x) :
    ∃ z : ι → Plane, Tendsto z L (𝓝 w) ∧
      ∀ᶠ i in L, z i ∈ rootMedialFarArc hp hroot hproper (y i) := by
  let c (i : ι) : Plane := (y i).val
  let r := clearance P x.val
  let R (i : ι) := clearance P (c i)
  have hr : 0 < r := clearance_pos hp.1 hproper x.property.1.1
  have hR (i : ι) : 0 < R i := clearance_pos hp.1 hproper (y i).property.1.1
  have hxroot : root ∈ medialAxis P \ {x.val} := ⟨hroot, fun h => x.property.2 h.symm⟩
  have hyroot (i : ι) : root ∈ medialAxis P \ {c i} := ⟨hroot, fun h => (y i).property.2 h.symm⟩
  let N (i : ι) := medialNearArc hp (y i).property.1 (hyroot i) hproper
  obtain ⟨ha₀, hb₀, ⟨p, hp'⟩, heN, _⟩ := medialNearArc_eq_exposed_cap_of_arrival
    hp x.property.1 hxroot hproper hv hab hy ha hb hd hcontact hdir hbranch
  obtain ⟨_, hmaxA⟩ := medialContact_limit_maximizes_direction hp.1 hy ha hd
    (hcontact.mono fun _ h => h.1) hdir
  obtain ⟨_, hmaxB⟩ := medialContact_limit_maximizes_direction hp.1 hy hb hd
    (hcontact.mono fun _ h => h.2) hdir
  have hlevel := le_antisymm (hmaxA b₀ hb₀) (hmaxB a₀ ha₀)
  have hwle : ⟪v, w - x.val⟫_ℝ ≤ ⟪v, a₀ - x.val⟫_ℝ := le_of_not_gt fun h =>
    hw.2 (show w ∈ medialNearArc hp x.property.1 hxroot hproper by rw [heN]; exact ⟨hw.1, h⟩)
  rcases lt_or_eq_of_le hwle with hlt | he
  · let e (i : ι) := b i - a i
    let e₀ := b₀ - a₀
    let n (i : ι) := v - (⟪v, e i⟫_ℝ / ‖e i‖ ^ 2) • e i
    have he₀ : e₀ ≠ 0 := sub_ne_zero.mpr hab.symm
    have horth : ⟪v, e₀⟫_ℝ = 0 := by
      change ⟪v, b₀ - a₀⟫_ℝ = 0
      rw [show b₀ - a₀ = (b₀ - x.val) - (a₀ - x.val) by abel,
        inner_sub_right, hlevel, sub_self]
    have heT : Tendsto e L (𝓝 e₀) := hb.sub ha
    have hnT : Tendsto n L (𝓝 v) := by
      let f (u : Plane) := v - (⟪v, u⟫_ℝ / ‖u‖ ^ 2) • u
      have hd : ContinuousAt (fun u : Plane => ⟪v, u⟫_ℝ / ‖u‖ ^ 2) e₀ :=
        (continuous_const.inner continuous_id).continuousAt.div (by fun_prop)
          (pow_ne_zero _ (norm_ne_zero_iff.mpr he₀))
      have hf : ContinuousAt f e₀ :=
        continuousAt_const.sub (hd.smul continuousAt_id)
      have hf₀ : f e₀ = v := by simp [f, horth]
      have h := hf.tendsto.comp heT
      rw [hf₀] at h
      exact h
    have hnz : ∀ᶠ i in L, n i ≠ 0 := hnT
      (isOpen_ne.mem_nhds (norm_ne_zero_iff.mp (hv ▸ one_ne_zero)))
    have hez : ∀ᶠ i in L, e i ≠ 0 := heT (isOpen_ne.mem_nhds he₀)
    let move (z : Plane) (i : ι) := c i + (R i / r) • (z - x.val)
    have hmove (z : Plane) : Tendsto (move z) L (𝓝 z) := by
      have hRT : Tendsto R L (𝓝 r) := ((continuous_infDist_pt Pᶜ).tendsto x.val).comp hy
      have hratio : Tendsto (fun i => R i / r) L (𝓝 (r / r)) :=
        hRT.div_const r
      have h := hy.add (hratio.smul (show Tendsto (fun _ : ι => z - x.val) L (𝓝 (z - x.val))
        from tendsto_const_nhds))
      rw [div_self hr.ne', one_smul, show x.val + (z - x.val) = z by abel] at h
      exact h
    have hms (z : Plane) (hz : z ∈ sphere x.val r) (i : ι) :
        move z i ∈ sphere (c i) (R i) := by
      have hnorm : ‖z - x.val‖ = r := (dist_eq_norm _ _).symm.trans (mem_sphere.mp hz)
      rw [mem_sphere, dist_eq_norm]
      change ‖c i + (R i / r) • (z - x.val) - c i‖ = R i
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (hR i) hr), hnorm, div_mul_cancel₀ _ hr.ne']
    have hpN : p ∈ medialNearArc hp x.property.1 hxroot hproper := heN.symm ▸ hp'
    obtain ⟨δ, hδ, hstable⟩ := hp.exists_neighborhood_mem_medialNearArc x.property.1 hxroot hproper hpN
    have hcp : ∀ᶠ i in L, c i ∈ ball x.val δ := hy (ball_mem_nhds _ hδ)
    have hmp : ∀ᶠ i in L, move p i ∈ ball p δ := hmove p (ball_mem_nhds _ hδ)
    have hpNear : ∀ᶠ i in L, move p i ∈ N i := by
      filter_upwards [hcp, hmp] with i hi hj
      exact hstable (y i).property.1 (hyroot i) (mem_ball.mp hi) (mem_ball.mp hj) (hms p hp'.1 i)
    have hbase : Tendsto (fun i => ⟪n i, a i - c i⟫_ℝ) L (𝓝 ⟪v, a₀ - x.val⟫_ℝ) :=
      hnT.inner (ha.sub hy)
    have hpHi : ∀ᶠ i in L, ⟪n i, a i - c i⟫_ℝ < ⟪n i, move p i - c i⟫_ℝ :=
      hbase.eventually_lt (hnT.inner ((hmove p).sub hy)) hp'.2
    have hwLo : ∀ᶠ i in L, ⟪n i, move w i - c i⟫_ℝ < ⟪n i, a i - c i⟫_ℝ :=
      (hnT.inner ((hmove w).sub hy)).eventually_lt hbase hlt
    refine ⟨move w, hmove w, ?_⟩
    filter_upwards [hcontact, hez, hnz, hpNear, hpHi, hwLo] with i hi hie hin hpN' hpHi' hwLo'
    refine ⟨hms w hw.1 i, fun hwN => ?_⟩
    have hnorm : ⟪n i, e i⟫_ℝ = 0 := by
      change ⟪v - (⟪v, e i⟫_ℝ / ‖e i‖ ^ 2) • e i, e i⟫_ℝ = 0
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hie)), sub_self]
    have hequal : ⟪n i, b i - c i⟫_ℝ = ⟪n i, a i - c i⟫_ℝ := by
      rw [show b i - c i = e i + (a i - c i) by dsimp [e]; abel, inner_add_right, hnorm, zero_add]
    let g (z : Plane) := ⟪n i, z - c i⟫_ℝ
    have hg : Continuous g := by unfold g; fun_prop
    obtain ⟨o, _, heo⟩ := medialNearArc_spec hp (y i).property.1 (hyroot i) hproper
    obtain ⟨⟨s, _, heo'⟩, _⟩ := overlapNearArc_spec hp.1 hproper (y i).property.1 o
    have hNpre : IsPreconnected (N i) := by
      change IsPreconnected (medialNearArc hp (y i).property.1 (hyroot i) hproper)
      rw [← heo, heo']
      exact isPreconnected_connectedComponentIn
    have hgpre := hNpre.image g hg.continuousOn
    have hwimg : g (move w i) ∈ g '' N i := mem_image_of_mem g hwN
    have hpimg : g (move p i) ∈ g '' N i := mem_image_of_mem g hpN'
    obtain ⟨z, hz, hze⟩ := hgpre.Icc_subset hwimg hpimg
      (show g (a i) ∈ Icc (g (move w i)) (g (move p i)) from ⟨hwLo'.le, hpHi'.le⟩)
    have hzS := medialNearArc_subset_contactFreeCircle hp (y i).property.1 (hyroot i) hproper hz
    rcases sphere_level_eq_endpoints hin (sub_ne_zero.mp hie).symm hi.1.2 hi.2.2 hzS.1
      hequal hze with h | h
    · exact hzS.2 (h.symm ▸ hi.1)
    · exact hzS.2 (h.symm ▸ hi.2)
  · rcases sphere_level_eq_endpoints (norm_ne_zero_iff.mp (hv ▸ one_ne_zero)) hab
      ha₀.2 hb₀.2 hw.1 hlevel he with rfl | rfl
    · exact ⟨a, ha, hcontact.mono fun _ hi =>
        ⟨hi.1.2, fun h => (medialNearArc_subset_contactFreeCircle hp _ _ hproper h).2 hi.1⟩⟩
    · exact ⟨b, hb, hcontact.mono fun _ hi =>
        ⟨hi.2.2, fun h => (medialNearArc_subset_contactFreeCircle hp _ _ hproper h).2 hi.2⟩⟩


/-- At a directed arrival with two distinct limiting contacts, the true
maximum tangent sine tends to its value at the branch point. -/
theorem tendsto_rootFarArcSineMax_of_arrival {ι : Type*} {L : Filter ι} [NeBot L]
    {P : Set Plane} (hp : JordanPolygon P) {root : Plane} (hroot : root ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {root})) {x : T} {y : ι → T}
    {a₀ b₀ v : Plane} (hv : ‖v‖ = 1) (hab : a₀ ≠ b₀)
    {a b d : ι → Plane} {k : ι → ℝ}
    (hy : Tendsto y L (𝓝 x))
    (ha : Tendsto a L (𝓝 a₀)) (hb : Tendsto b L (𝓝 b₀))
    (hd : Tendsto d L (𝓝 v))
    (hcontact : ∀ᶠ i in L, a i ∈ medialContacts P (y i).val.val ∧
      b i ∈ medialContacts P (y i).val.val)
    (hdir : ∀ᶠ i in L, 0 < k i ∧ (y i).val.val - x.val.val = k i • d i)
    (hbranch : ∀ᶠ i in L, (y i).val.val ∈
      connectedComponentIn (medialAxis P \ {x.val.val}) root)
    {q : ℂ} (hqu : q ≠ Complex.orthonormalBasisOneI.repr.symm root)
    (hq : ∀ t : T, q ∉ Complex.orthonormalBasisOneI.repr.symm ''
      rootMedialFarArc hp hroot hproper t.val) :
    Tendsto (fun i => rootFarArcSineMax hp hroot hproper q (y i).val) L
      (𝓝 (rootFarArcSineMax hp hroot hproper q x.val)) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let F (s : T) := rootMedialFarArc hp hroot hproper s.val
  let M (s : T) := rootFarArcSineMax hp hroot hproper q s.val
  let g (s : T) (z : Plane) := bishopTangentSine (e root) q (e z)
    (Complex.I * (e z - e s.val.val))
  change Tendsto (fun i => M (y i)) L (𝓝 (M x))
  have hmax (s : T) : ∃ z ∈ F s, M s = g s z ∧ ∀ w ∈ F s, g s w ≤ M s := by
    have hr : root ∈ medialAxis P \ {s.val.val} :=
      ⟨hroot, fun h => s.val.property.2 h.symm⟩
    obtain ⟨z, hz, h⟩ := exists_isMaxOn_bishopFarArcSine hp s.val.property.1 hr hproper hqu (hq s)
    have he : IsGreatest (g s '' F s) (g s z) := by
      refine ⟨mem_image_of_mem _ hz, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact h hw
    refine ⟨z, hz, he.csSup_eq, fun w hw => ?_⟩
    change g s w ≤ sSup (g s '' F s)
    rw [he.csSup_eq]
    exact h hw
  apply tendsto_order.mpr
  constructor
  · intro B hB
    obtain ⟨w, hw, hew, _⟩ := hmax x
    have hy' : Tendsto (fun i => (y i).val.val) L (𝓝 x.val.val) :=
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt.tendsto.comp hy
    obtain ⟨z, hz, hzfar⟩ := rootMedialFarArc_point_approximated_of_arrival hp hroot hproper
      (x := x.val) (y := fun i => (y i).val) hv hab hy' ha hb hd hcontact hdir hbranch hw
    let Q (i : ι) := (e root, q, e (z i), Complex.I * (e (z i) - e (y i).val.val))
    let Q₀ := (e root, q, e w, Complex.I * (e w - e x.val.val))
    have hze : Tendsto (fun i => e (z i)) L (𝓝 (e w)) := (e.continuous.tendsto w).comp hz
    have hye : Tendsto (fun i => e (y i).val.val) L (𝓝 (e x.val.val)) :=
      (e.continuous.tendsto x.val.val).comp hy'
    have hQ : Tendsto Q L (𝓝 Q₀) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        (hze.prodMk_nhds (tendsto_const_nhds.mul (hze.sub hye))))
    let S : Set (ℂ × ℂ × ℂ × ℂ) :=
      {p | p.2.1 ≠ p.1 ∧ p.2.2.1 ≠ p.2.1 ∧ p.2.2.2 ≠ 0}
    have hS : IsOpen S :=
      (isClosed_eq continuous_snd.fst continuous_fst).isOpen_compl.inter
      ((isClosed_eq continuous_snd.snd.fst continuous_snd.fst).isOpen_compl.inter
        (isClosed_eq continuous_snd.snd.snd continuous_const).isOpen_compl)
    have hQ₀ : Q₀ ∈ S := by
      change q ≠ e root ∧ e w ≠ q ∧ Complex.I * (e w - e x.val.val) ≠ 0
      refine ⟨hqu, fun h => hq x ⟨w, hw, h⟩,
        mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr ?_)⟩
      intro h
      have hdw := mem_sphere.mp hw.1
      rw [e.injective h, dist_self] at hdw
      exact (clearance_pos hp.1 hproper x.val.property.1.1).ne' hdw.symm
    let f (p : ℂ × ℂ × ℂ × ℂ) := bishopTangentSine p.1 p.2.1 p.2.2.1 p.2.2.2
    have hf : ContinuousAt f Q₀ :=
      continuousOn_bishopTangentSine.continuousAt (hS.mem_nhds hQ₀)
    have hG : Tendsto (fun i => g (y i) (z i)) L (𝓝 (g x w)) := by
      change Tendsto (f ∘ Q) L (𝓝 (f Q₀))
      exact hf.tendsto.comp hQ
    have hBG : B < g x w := by rwa [← hew]
    have hev : ∀ᶠ i in L, B < g (y i) (z i) := hG (Ioi_mem_nhds hBG)
    filter_upwards [hev, hzfar] with i hi hzi
    obtain ⟨_, _, _, hm⟩ := hmax (y i)
    exact hi.trans_le (hm (z i) hzi)
  · intro B hB
    have hclosed := isClosed_superlevel_rootFarArcSineMax hp hroot hproper hqu T hq B
    have hh : {s : T | M s < B} ∈ 𝓝 x :=
      Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds (not_le.mpr hB))
        (fun s hs => lt_of_not_ge (show ¬ B ≤ M s from hs))
    exact hy hh


/-- Along a sequence of disks arriving at an interior point, pairs of
distinct contacts have a subsequence with distinct limiting points. -/
theorem JordanPolygon.exists_subseq_distinct_contact_limits {P : Set Plane}
    (hp : JordanPolygon P) {x : Plane} (hx : x ∈ P) {y a b : ℕ → Plane}
    (hy : Tendsto y atTop (𝓝 x))
    (ha : ∀ n, a n ∈ medialContacts P (y n))
    (hb : ∀ n, b n ∈ medialContacts P (y n))
    (hab : ∀ n, a n ≠ b n) :
    ∃ a₀ b₀ : Plane, ∃ φ : ℕ → ℕ, StrictMono φ ∧ a₀ ≠ b₀ ∧
      Tendsto (a ∘ φ) atTop (𝓝 a₀) ∧ Tendsto (b ∘ φ) atTop (𝓝 b₀) := by
  have hF : IsCompact (frontier P) := hp.2.1.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  have hK : IsCompact (frontier P ×ˢ frontier P) := hF.prod hF
  obtain ⟨p, hpK, φ, hφ, hlim⟩ := hK.tendsto_subseq
    (x := fun n => (a n, b n)) (fun n => ⟨(ha n).1, (hb n).1⟩)
  have hA : Tendsto (a ∘ φ) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hB : Tendsto (b ∘ φ) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  obtain ⟨ε, hε, hsep⟩ := hp.exists_local_medialContact_separation hx
  have hnear : ∀ᶠ n in atTop, ε ≤ dist (a (φ n)) (b (φ n)) := by
    have hv := (hy.comp hφ.tendsto_atTop) hsep
    filter_upwards [hv] with n hn
    exact hn (a (φ n)) (ha (φ n)) (b (φ n)) (hb (φ n)) (hab (φ n))
  have hdist : ε ≤ dist p.1 p.2 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hA.dist hB) hnear
  exact ⟨p.1, p.2, φ, hφ, dist_pos.mp (hε.trans_le hdist), hA, hB⟩


/-- Along a directed sequence entering from the root component, the
maximum angle converges at the arrival point. No choice or convergence
of contact labels is required in the statement. -/
theorem tendsto_rootFarArcSineMax_of_directed_sequence {P : Set Plane}
    (hp : JordanPolygon P) {root : Plane} (hroot : root ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {root})) {x : T} {y : ℕ → T}
    {v : Plane} (hv : ‖v‖ = 1) {d : ℕ → Plane} {k : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 x)) (hd : Tendsto d atTop (𝓝 v))
    (hdir : ∀ᶠ i in atTop, 0 < k i ∧ (y i).val.val - x.val.val = k i • d i)
    (hbranch : ∀ᶠ i in atTop, (y i).val.val ∈
      connectedComponentIn (medialAxis P \ {x.val.val}) root)
    {q : ℂ} (hqu : q ≠ Complex.orthonormalBasisOneI.repr.symm root)
    (hq : ∀ t : T, q ∉ Complex.orthonormalBasisOneI.repr.symm ''
      rootMedialFarArc hp hroot hproper t.val) :
    Tendsto (fun i => rootFarArcSineMax hp hroot hproper q (y i).val) atTop
      (𝓝 (rootFarArcSineMax hp hroot hproper q x.val)) := by
  classical
  let M (t : T) := rootFarArcSineMax hp hroot hproper q t.val
  change Tendsto (M ∘ y) atTop (𝓝 (M x))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra he
  have hbad : ∃ᶠ i in atTop, ε ≤ dist (M (y i)) (M x) := by
    apply (not_eventually.mp he).mono
    intro i hi
    exact not_lt.mp hi
  obtain ⟨ψ, hψ, hψbad⟩ := extraction_of_frequently_atTop hbad
  have hcontacts (n : ℕ) : ∃ a b, a ∈ medialContacts P (y (ψ n)).val.val ∧
      b ∈ medialContacts P (y (ψ n)).val.val ∧ a ≠ b := by
    obtain ⟨a, ha, b, hb, hne⟩ := (y (ψ n)).val.property.1.2
    exact ⟨a, b, ha, hb, hne⟩
  choose a b ha hb hab using hcontacts
  have hy' : Tendsto (fun i => (y (ψ i)).val.val) atTop (𝓝 x.val.val) :=
    ((continuous_subtype_val.comp continuous_subtype_val).tendsto x).comp
      (hy.comp hψ.tendsto_atTop)
  obtain ⟨a₀, b₀, φ, hφ, hab₀, ha₀, hb₀⟩ :=
    hp.exists_subseq_distinct_contact_limits x.val.property.1.1 hy' ha hb hab
  have hφψ : Tendsto (ψ ∘ φ) atTop atTop := hψ.tendsto_atTop.comp hφ.tendsto_atTop
  have hlimit := tendsto_rootFarArcSineMax_of_arrival hp hroot hproper T
    (x := x) (y := y ∘ ψ ∘ φ) hv hab₀ (hy.comp hφψ) ha₀ hb₀ (hd.comp hφψ)
    (Filter.Eventually.of_forall (fun n => ⟨ha (φ n), hb (φ n)⟩))
    (hφψ hdir) (hφψ hbranch) hqu hq
  have hnear := Metric.tendsto_nhds.mp hlimit ε hε
  obtain ⟨n, hn⟩ := hnear.exists
  exact (hψbad (φ n)).not_gt hn

/-- The pole distance to the moving far arc cannot jump down on departing
a vertex. Its sublevels project a closed graph over a compact pole ball. -/
theorem lowerSemicontinuous_rootFarArc_infDist {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ) (q : Plane) :
    LowerSemicontinuous (fun x => infDist q (rootMedialFarArc hp hr hproper x)) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro r
  let X := ↥(medialAxis P \ {root})
  let B := closedBall q r
  let G : Set (X × B) := {p | p.2.val ∈ rootMedialFarArc hp hr hproper p.1}
  have hG : IsClosed G := (isClosed_graph_rootMedialFarArc hp hr hproper).preimage
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall q r)
  convert isClosedMap_fst_of_compactSpace G hG using 1
  ext x
  constructor
  · intro hx
    obtain ⟨hc, hn⟩ := medialFarArc_compact_nonempty hp x.property.1
      (show root ∈ medialAxis P \ {x.val} from ⟨hr, fun h => x.property.2 h.symm⟩) hproper
    obtain ⟨w, hw, he⟩ := hc.exists_infDist_eq_dist hn q
    have hB : w ∈ B := by
      change dist w q ≤ r
      rw [dist_comm, ← he]
      exact hx
    exact ⟨(x, ⟨w,hB⟩), hw, rfl⟩
  · rintro ⟨⟨x, w⟩, hw, rfl⟩
    change infDist q _ ≤ r
    change w.val ∈ rootMedialFarArc hp hr hproper x at hw
    exact (infDist_le_dist_of_mem hw).trans ((dist_comm q w.val).le.trans w.property)

/-- The same starting scale as in the angle-growth bound, written in
plane coordinates. -/
def rootFarArcScale {P : Set Plane} (hp : JordanPolygon P) {root : Plane}
    (hr : root ∈ medialAxis P) (hproper : P ≠ univ) (q : Plane)
    (x : ↥(medialAxis P \ {root})) : ℝ :=
  min (clearance P x.val) (infDist q (rootMedialFarArc hp hr hproper x))

theorem lowerSemicontinuous_rootFarArcScale {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ) (q : Plane) :
    LowerSemicontinuous (rootFarArcScale hp hr hproper q) :=
  ((continuous_infDist_pt Pᶜ).comp continuous_subtype_val).lowerSemicontinuous.inf
    (lowerSemicontinuous_rootFarArc_infDist hp hr hproper q)

/-- A compact traversal avoiding the pole on every far arc has one
positive scale floor, including at vertices of any valence. -/
theorem exists_uniform_rootFarArcScale_on_compact {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ) (q : Plane)
    {K : Set ↥(medialAxis P \ {root})} (hc : IsCompact K)
    (hq : ∀ x ∈ K, q ∉ rootMedialFarArc hp hr hproper x) :
    ∃ δ > 0, ∀ x ∈ K, δ ≤ rootFarArcScale hp hr hproper q x := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · exact ⟨1, zero_lt_one, by simp⟩
  obtain ⟨x, hx, hm⟩ := LowerSemicontinuousOn.exists_isMinOn hn hc
    ((lowerSemicontinuous_rootFarArcScale hp hr hproper q).lowerSemicontinuousOn K)
  obtain ⟨hF, hne⟩ := medialFarArc_compact_nonempty hp x.property.1
    (show root ∈ medialAxis P \ {x.val} from ⟨hr, fun h => x.property.2 h.symm⟩) hproper
  exact ⟨_, lt_min (clearance_pos hp.1 hproper x.property.1.1)
    ((hF.isClosed.notMem_iff_infDist_pos hne).mp (hq x hx)), fun _ hz => hm hz⟩

theorem tendsto_rootFarArcScale_of_arrival {ι : Type*} {L : Filter ι} [NeBot L]
    {P : Set Plane} (hp : JordanPolygon P) {root : Plane} (hroot : root ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {root})) {x : T} {y : ι → T}
    {a₀ b₀ v : Plane} (hv : ‖v‖ = 1) (hab : a₀ ≠ b₀)
    {a b d : ι → Plane} {k : ι → ℝ}
    (hy : Tendsto y L (𝓝 x))
    (ha : Tendsto a L (𝓝 a₀)) (hb : Tendsto b L (𝓝 b₀))
    (hd : Tendsto d L (𝓝 v))
    (hcontact : ∀ᶠ i in L, a i ∈ medialContacts P (y i).val.val ∧
      b i ∈ medialContacts P (y i).val.val)
    (hdir : ∀ᶠ i in L, 0 < k i ∧ (y i).val.val - x.val.val = k i • d i)
    (hbranch : ∀ᶠ i in L, (y i).val.val ∈
      connectedComponentIn (medialAxis P \ {x.val.val}) root)
    (q : Plane) :
    Tendsto (fun i => rootFarArcScale hp hroot hproper q (y i).val) L
      (𝓝 (rootFarArcScale hp hroot hproper q x.val)) := by
  let F (s : T) := rootMedialFarArc hp hroot hproper s.val
  have hy' := (continuous_subtype_val.tendsto x).comp hy
  have hyc := (continuous_subtype_val.tendsto x.val).comp hy'
  obtain ⟨hc, hn⟩ := medialFarArc_compact_nonempty hp x.val.property.1
    (show root ∈ medialAxis P \ {x.val.val} from ⟨hroot, fun h => x.val.property.2 h.symm⟩) hproper
  obtain ⟨w, hw, he⟩ := hc.exists_infDist_eq_dist hn q
  obtain ⟨z, hz, hzF⟩ := rootMedialFarArc_point_approximated_of_arrival hp hroot hproper
    (x := x.val) (y := fun i => (y i).val) hv hab hyc ha hb hd hcontact hdir hbranch hw
  have hdist : Tendsto (fun i => infDist q (F (y i))) L (𝓝 (infDist q (F x))) := by
    apply tendsto_order.mpr
    constructor
    · intro B hB
      exact hy' ((lowerSemicontinuous_rootFarArc_infDist hp hroot hproper q) x.val B hB)
    · intro B hB
      rw [show infDist q (F x) = dist q w from he] at hB
      have hlim : Tendsto (fun i => dist q (z i)) L (𝓝 (dist q w)) := tendsto_const_nhds.dist hz
      filter_upwards [hlim (Iio_mem_nhds hB), hzF] with i hi hiF
      exact (infDist_le_dist_of_mem hiF).trans_lt hi
  exact (((continuous_infDist_pt Pᶜ).tendsto x.val.val).comp hyc).min hdist

theorem tendsto_rootFarArcScale_of_directed_sequence {P : Set Plane}
    (hp : JordanPolygon P) {root : Plane} (hroot : root ∈ medialAxis P)
    (hproper : P ≠ univ) (T : Set ↥(medialAxis P \ {root})) {x : T} {y : ℕ → T}
    {v : Plane} (hv : ‖v‖ = 1) {d : ℕ → Plane} {k : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 x)) (hd : Tendsto d atTop (𝓝 v))
    (hdir : ∀ᶠ i in atTop, 0 < k i ∧ (y i).val.val - x.val.val = k i • d i)
    (hbranch : ∀ᶠ i in atTop, (y i).val.val ∈
      connectedComponentIn (medialAxis P \ {x.val.val}) root)
    (q : Plane) :
    Tendsto (fun i => rootFarArcScale hp hroot hproper q (y i).val) atTop
      (𝓝 (rootFarArcScale hp hroot hproper q x.val)) := by
  classical
  let M (t : T) := rootFarArcScale hp hroot hproper q t.val
  change Tendsto (M ∘ y) atTop (𝓝 (M x))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra he
  have hbad : ∃ᶠ i in atTop, ε ≤ dist (M (y i)) (M x) := by
    apply (not_eventually.mp he).mono
    intro i hi
    exact not_lt.mp hi
  obtain ⟨ψ, hψ, hψbad⟩ := extraction_of_frequently_atTop hbad
  have hcontacts (n : ℕ) : ∃ a b, a ∈ medialContacts P (y (ψ n)).val.val ∧
      b ∈ medialContacts P (y (ψ n)).val.val ∧ a ≠ b := by
    obtain ⟨a, ha, b, hb, hne⟩ := (y (ψ n)).val.property.1.2
    exact ⟨a, b, ha, hb, hne⟩
  choose a b ha hb hab using hcontacts
  have hy' : Tendsto (fun i => (y (ψ i)).val.val) atTop (𝓝 x.val.val) :=
    ((continuous_subtype_val.comp continuous_subtype_val).tendsto x).comp
      (hy.comp hψ.tendsto_atTop)
  obtain ⟨a₀, b₀, φ, hφ, hab₀, ha₀, hb₀⟩ :=
    hp.exists_subseq_distinct_contact_limits x.val.property.1.1 hy' ha hb hab
  have hφψ : Tendsto (ψ ∘ φ) atTop atTop := hψ.tendsto_atTop.comp hφ.tendsto_atTop
  have hlimit := tendsto_rootFarArcScale_of_arrival hp hroot hproper T
    (x := x) (y := y ∘ ψ ∘ φ) hv hab₀ (hy.comp hφψ) ha₀ hb₀ (hd.comp hφψ)
    (Filter.Eventually.of_forall (fun n => ⟨ha (φ n), hb (φ n)⟩))
    (hφψ hdir) (hφψ hbranch) q
  have hnear := Metric.tendsto_nhds.mp hlimit ε hε
  obtain ⟨n, hn⟩ := hnear.exists
  exact (hψbad (φ n)).not_gt hn

end

end Mo510489
