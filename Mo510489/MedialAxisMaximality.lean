import Mo510489.MedialAxisPolygons
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Maximality and distinct contacts for polygonal disks

At a unique contact the center can move a little farther along the
inward radius. The finitely many other edges have positive clearance
slack, so the larger disk stays in the polygon.
-/

namespace Mo510489

open Set Metric
open scoped InnerProductSpace
open OMA.S_mo_510489

noncomputable section

theorem dist_closestOnEdge_le {x a b y : Plane} (hy : y ∈ segment ℝ a b) :
    dist x (closestOnEdge x a b) ≤ dist x y := by
  by_cases h : y = closestOnEdge x a b
  · rw [h]
  · exact (dist_closestOnEdge_lt hy h).le

/-- The displacement from the projection makes a nonacute angle with
every direction from the projection into the segment. -/
theorem inner_le_zero_of_closestOnEdge (x a b : Plane) {y : Plane}
    (hy : y ∈ segment ℝ a b) :
    ⟪x - closestOnEdge x a b, y - closestOnEdge x a b⟫_ℝ ≤ 0 := by
  let K := segment ℝ a b
  let z := closestOnEdge x a b
  have hz : z ∈ K := closestOnEdge_mem x a b
  have : Nonempty K := ⟨⟨z, hz⟩⟩
  have hmin : ‖x - z‖ = ⨅ w : K, ‖x - w.val‖ := by
    apply le_antisymm
    · refine le_ciInf (fun w => ?_)
      simpa only [dist_eq_norm] using dist_closestOnEdge_le (x := x) w.property
    · have hb : BddBelow (range (fun w : K => ‖x - w.val‖)) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨w, rfl⟩
        exact norm_nonneg _
      exact ciInf_le hb ⟨z, hz⟩
  have hchar := norm_eq_iInf_iff_real_inner_le_zero (K := K) (u := x) (v := z)
    (convex_segment a b) hz
  exact hchar.mp hmin y hy

private theorem dist_radialMove_ge {x a z : Plane} {t : ℝ} (ht : 0 ≤ t)
    (hangle : ⟪x - a, z - a⟫_ℝ ≤ 0) :
    (1 + t) * dist x a ≤ dist (x + t • (x - a)) z := by
  have ht' : 0 ≤ 1 + t := by linarith
  rw [dist_eq_norm, dist_eq_norm]
  rw [show x + t • (x - a) - z = (1 + t) • (x - a) - (z - a) by
    rw [add_smul, one_smul]; abel]
  apply (sq_le_sq₀ (mul_nonneg ht' (norm_nonneg _)) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht']
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos ht' hangle, sq_nonneg ‖z - a‖]

/-- A centered inscribed disk of a polygonal domain is maximal exactly
when it has two distinct boundary contacts. -/
theorem medialAxis_iff_maximal_ball_of_indexed_frontier {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {x : Plane} (hx : x ∈ P) :
    x ∈ medialAxis P ↔
      ∀ (c : Plane) (R : ℝ), ball x (clearance P x) ⊆ ball c R → ball c R ⊆ P →
        c = x ∧ R = clearance P x := by
  refine ⟨fun h c R => medialAxis_ball_maximal ho hproper h, ?_⟩
  intro hmax
  by_contra hnot
  obtain ⟨a, ha⟩ := medialContacts_nonempty hproper hx
  let r := clearance P x
  have hr : 0 < r := clearance_pos ho hproper hx
  have har : dist x a = r := (dist_comm x a).trans (mem_sphere.mp ha.2)
  have huniq {b : Plane} (hb : b ∈ medialContacts P x) : b = a :=
    Classical.byContradiction fun hn => hnot ⟨hx, b, hb, a, ha, hn⟩
  let p (i : Fin m) := closestOnEdge x (v i.castSucc) (v i.succ)
  have hpiece (i : Fin m) : segment ℝ (v i.castSucc) (v i.succ) ⊆ frontier P := by
    rw [hF]
    exact fun z hz => mem_iUnion.mpr ⟨i, hz⟩
  have hp (i : Fin m) : p i ∈ frontier P := hpiece i (closestOnEdge_mem _ _ _)
  have hpdist (i : Fin m) (hi : p i ≠ a) : r < dist x (p i) := by
    have hle : r ≤ dist x (p i) := infDist_le_dist_of_mem (fun hP =>
      disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) (hp i) hP)
    refine lt_of_le_of_ne hle (fun he => hi (huniq ⟨hp i, mem_sphere.mpr ?_⟩))
    exact (dist_comm (p i) x).trans he.symm
  let δ (i : Fin m) := if p i = a then 1 else (dist x (p i) - r) / (2 * r)
  classical
  let D : Finset ℝ := insert 1 (Finset.univ.image δ)
  have hD : D.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let d := D.min' hD
  have hd : 0 < d := by
    rcases Finset.mem_insert.mp (D.min'_mem hD) with h | h
    · rw [show d = 1 from h]
      norm_num
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      rw [show d = δ i from hi.symm]
      change 0 < if p i = a then 1 else (dist x (p i) - r) / (2 * r)
      split_ifs with ha'
      · norm_num
      · exact div_pos (sub_pos.mpr (hpdist i ha')) (by positivity)
  have hd1 : d ≤ 1 := D.min'_le _ (Finset.mem_insert_self _ _)
  let t := d / 2
  have ht : 0 < t := half_pos hd
  have ht1 : t < 1 := (half_lt_self hd).trans_le hd1
  have htδ (i : Fin m) : t < δ i :=
    (half_lt_self hd).trans_le (D.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  let c := x + t • (x - a)
  let R := (1 + t) * r
  have hcx : dist c x = t * r := by
    simp only [dist_eq_norm, c, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    rw [← dist_eq_norm, har]
  have hc : c ∈ P := ball_clearance_subset P x (mem_ball.mpr
    (hcx ▸ (mul_lt_of_lt_one_left hr ht1)))
  have hR : R ≤ clearance P c := by
    rw [clearance_eq_infDist_frontier ho hproper hc]
    apply (le_infDist ⟨a, ha.1⟩).mpr
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ hz)
    by_cases he : p i = a
    · have hang : ⟪x - a, z - a⟫_ℝ ≤ 0 := by
        simpa only [← he] using inner_le_zero_of_closestOnEdge x _ _ hi
      exact (by simpa only [R, c, har] using dist_radialMove_ge ht.le hang)
    · have hδ := htδ i
      change t < (if p i = a then 1 else (dist x (p i) - r) / (2 * r)) at hδ
      rw [if_neg he, lt_div_iff₀ (by positivity : 0 < 2 * r)] at hδ
      have hle := dist_closestOnEdge_le (x := x) hi
      have htri := dist_triangle x c z
      rw [dist_comm x c, hcx] at htri
      dsimp [p] at hδ
      dsimp [R]
      nlinarith only [hδ, htri, hle]
  have hlarge : ball c R ⊆ P :=
    (ball_subset_ball hR).trans (ball_clearance_subset P c)
  have hinc : ball x r ⊆ ball c R := by
    apply ball_subset_ball'
    rw [dist_comm x c, hcx]
    dsimp [R]
    ring_nf
    exact le_rfl
  have heq := (hmax c R hinc hlarge).2
  have hlt : r < R := by dsimp [R]; nlinarith only [mul_pos ht hr]
  exact hlt.ne heq.symm

/-- Every centered inscribed disk is contained in a disk with a medial
center. A positive disk about the point can be expanded by maximizing
the radius on a compact feasible set of centers. -/
theorem exists_medialDisk_extension_of_indexed_frontier {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) (hb : Bornology.IsBounded P) {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {x : Plane} (hx : x ∈ P) :
    ∃ c ∈ medialAxis P, ball x (clearance P x) ⊆ ball c (clearance P c) := by
  let r := clearance P x
  have hr : 0 < r := clearance_pos ho hproper hx
  let S := closure P ∩ {y : Plane | dist x y + r ≤ clearance P y}
  have hcont : Continuous (clearance P) := continuous_infDist_pt Pᶜ
  have hS : IsCompact S := hb.isCompact_closure.inter_right
    (isClosed_le ((continuous_const.dist continuous_id).add continuous_const) hcont)
  have hxS : x ∈ S := ⟨subset_closure hx, by change dist x x + r ≤ r; simp⟩
  obtain ⟨c, hc, hmax⟩ := hS.exists_isMaxOn ⟨x, hxS⟩ hcont.continuousOn
  have hcpos : 0 < clearance P c := hr.trans_le ((le_add_of_nonneg_left dist_nonneg).trans hc.2)
  have hcP : c ∈ P := ball_clearance_subset _ _ (mem_ball_self hcpos)
  refine ⟨c, (medialAxis_iff_maximal_ball_of_indexed_frontier ho hproper hF hcP).mpr ?_,
    ball_subset_ball' (add_comm (dist x c) r ▸ hc.2)⟩
  intro y R hcy hyP
  have hdist : dist c y + clearance P c ≤ R := dist_add_le_of_ball_subset hcpos hcy
  have hRp : 0 < R := hcpos.trans_le ((le_add_of_nonneg_left dist_nonneg).trans hdist)
  have hy : y ∈ P := hyP (mem_ball_self hRp)
  obtain ⟨p, hp⟩ := medialContacts_nonempty hproper hy
  have hR : R ≤ clearance P y := by
    by_contra! hlt
    have hpP : p ∈ P := hyP (mem_ball.mpr ((mem_sphere.mp hp.2).trans_lt hlt))
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) hp.1 hpP
  have hyS : y ∈ S := by
    refine ⟨subset_closure hy, ?_⟩
    have htri := dist_triangle x c y
    change dist x y + r ≤ clearance P y
    have h := hc.2
    change dist x c + r ≤ clearance P c at h
    linarith
  have hle : clearance P y ≤ clearance P c := hmax hyS
  have hd : dist c y = 0 := le_antisymm (by linarith) dist_nonneg
  exact ⟨(dist_eq_zero.mp hd).symm, le_antisymm (hR.trans hle) (by linarith [dist_nonneg (x := c) (y := y)])⟩

theorem exists_mem_medialDisk_of_indexed_frontier {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) (hb : Bornology.IsBounded P) {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {x : Plane} (hx : x ∈ P) :
    ∃ c ∈ medialAxis P, x ∈ ball c (clearance P c) := by
  obtain ⟨c, hc, hsub⟩ := exists_medialDisk_extension_of_indexed_frontier ho hproper hb hF hx
  exact ⟨c, hc, hsub (mem_ball_self (clearance_pos ho hproper hx))⟩

/-- The family of maximal medial disks covers the polygon. -/
theorem JordanPolygon.iUnion_medialDisks {P : Set Plane} (hp : JordanPolygon P) :
    (⋃ x ∈ medialAxis P, ball x (clearance P x)) = P := by
  obtain ⟨m, v, hm, _, hF, _, _⟩ := hp.exists_indexed_frontier
  have hproper : P ≠ univ := by
    intro h
    let i : Fin m := ⟨0, by omega⟩
    have hpt : v i.castSucc ∈ frontier P := hF.symm ▸
      mem_iUnion.mpr ⟨i, left_mem_segment ℝ (v i.castSucc) (v i.succ)⟩
    rw [h, frontier_univ] at hpt
    exact hpt
  apply subset_antisymm
  · intro z hz
    obtain ⟨x, hx⟩ := mem_iUnion.mp hz
    obtain ⟨_, hx'⟩ := mem_iUnion.mp hx
    exact ball_clearance_subset P x hx'
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := exists_mem_medialDisk_of_indexed_frontier hp.1 hproper hp.2.1 hF hz
    exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, hzx⟩⟩

/-- A point lies on the medial axis precisely when two distinct edge
projections tie for the minimum distance over every edge. -/
theorem medialAxis_iff_minimal_edge_projections {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {m : ℕ} {v : Fin (m + 1) → Plane}
    (hF : frontier P = ⋃ i : Fin m, segment ℝ (v i.castSucc) (v i.succ))
    {x : Plane} (hx : x ∈ P) :
    let p (i : Fin m) := closestOnEdge x (v i.castSucc) (v i.succ)
    x ∈ medialAxis P ↔
      ∃ i j : Fin m, p i ≠ p j ∧ dist x (p i) = dist x (p j) ∧
        ∀ k : Fin m, dist x (p i) ≤ dist x (p k) := by
  let p (i : Fin m) := closestOnEdge x (v i.castSucc) (v i.succ)
  change x ∈ medialAxis P ↔ ∃ i j : Fin m, p i ≠ p j ∧
    dist x (p i) = dist x (p j) ∧ ∀ k : Fin m, dist x (p i) ≤ dist x (p k)
  have hsub (i : Fin m) : segment ℝ (v i.castSucc) (v i.succ) ⊆ frontier P := by
    rw [hF]
    exact fun _ hz => mem_iUnion.mpr ⟨i, hz⟩
  have hpf (i : Fin m) : p i ∈ frontier P := hsub i (closestOnEdge_mem _ _ _)
  have hr : clearance P x = infDist x (frontier P) := clearance_eq_infDist_frontier ho hproper hx
  have hmin (i : Fin m) : clearance P x ≤ dist x (p i) := hr.trans_le
    (infDist_le_dist_of_mem (hpf i))
  have choose_side {a : Plane} (ha : a ∈ medialContacts P x) :
      ∃ i, a = p i := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ ha.1)
    exact ⟨i, medialContact_eq_closestOnEdge ho ha (hsub i) hi⟩
  constructor
  · rintro ⟨_, a, ha, b, hb, hab⟩
    obtain ⟨i, hi⟩ := choose_side ha
    obtain ⟨j, hj⟩ := choose_side hb
    have h₁ : dist x (p i) = clearance P x :=
      (congrArg (dist x) hi).symm.trans ((dist_comm x a).trans (mem_sphere.mp ha.2))
    have h₂ : dist x (p j) = clearance P x :=
      (congrArg (dist x) hj).symm.trans ((dist_comm x b).trans (mem_sphere.mp hb.2))
    exact ⟨i, j, fun h => hab (hi.trans (h.trans hj.symm)), h₁.trans h₂.symm,
      fun k => h₁.trans_le (hmin k)⟩
  · rintro ⟨i, j, hij, hd, hall⟩
    have h₁ : dist x (p i) ≤ clearance P x := by
      rw [hr, le_infDist ⟨p i, hpf i⟩]
      intro y hy
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hF ▸ hy)
      exact (hall k).trans (dist_closestOnEdge_le hk)
    have h₂ : dist x (p i) = clearance P x := h₁.antisymm (hmin i)
    exact ⟨hx, p i, ⟨hpf i, mem_sphere.mpr ((dist_comm _ _).trans h₂)⟩,
      p j, ⟨hpf j, mem_sphere.mpr ((dist_comm _ _).trans (hd.symm.trans h₂))⟩, hij⟩

end

end Mo510489
