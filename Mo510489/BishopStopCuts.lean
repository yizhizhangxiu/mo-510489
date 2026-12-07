import Mo510489.BishopBentArcLength
import Mo510489.BishopNearArcSeparation
import Mo510489.BishopStartScale

/-! # A finite family of bent crosscuts at one non-root medial center -/

namespace Mo510489

open Set Metric Complex Filter
open scoped Topology NNReal
open OMA.S_mo_510489

noncomputable section

/-- Real coordinate in the half-plane chart of the support disk at `x`, with pole `q`. -/
def diskPoleCoordinate (x q z : Plane) : ℝ :=
  let e := Complex.orthonormalBasisOneI.repr.symm
  (bishopMobius (e x) (e q) (e z)).re

theorem diskPoleCoordinate_injOn_contacts {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {x q : Plane} (hx : x ∈ P) (hq : q ∈ sphere x (clearance P x))
    (hnq : q ∉ medialContacts P x) :
    InjOn (diskPoleCoordinate x q) (medialContacts P x) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hnorm {z : Plane} (hz : z ∈ sphere x (clearance P x)) :
      ‖e z - e x‖ = clearance P x := by
    rw [← dist_eq_norm, e.isometry.dist_eq]
    exact mem_sphere.mp hz
  have hqx : e q ≠ e x := by
    intro h
    have hh := hnorm hq
    rw [h, sub_self, norm_zero] at hh
    exact (clearance_pos ho hproper hx).ne' hh.symm
  have hne {z : Plane} (hz : z ∈ medialContacts P x) : e z ≠ e q :=
    fun he => hnq (e.injective he ▸ hz)
  have hreal {z : Plane} (hz : z ∈ medialContacts P x) :
      bishopMobius (e x) (e q) (e z) = (diskPoleCoordinate x q z : ℂ) := by
    have him := (bishopMobius_im_eq_zero_iff (hne hz)).mpr ((hnorm hz.2).trans (hnorm hq).symm)
    exact Complex.ext rfl (by simpa using him)
  intro a ha b hb hab
  have he := (hreal ha).trans ((congrArg Complex.ofReal hab).trans (hreal hb).symm)
  have h := congrArg (bishopMobiusInverse (e x) (e q)) he
  rw [bishopMobiusInverse_bishopMobius hqx (hne ha), bishopMobiusInverse_bishopMobius hqx (hne hb)] at h
  exact e.injective h

/-- Bounded gaps between successive values of a finite real contact set. -/
def boundedContactGaps (S : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 ∧ ∀ r ∈ S, r ∉ Ioo p.1 p.2}

theorem finite_boundedContactGaps {S : Set ℝ} (hS : S.Finite) :
    (boundedContactGaps S).Finite :=
  (hS.prod hS).subset fun _ hp => ⟨hp.1, hp.2.1⟩

/-- Every nonmaximal contact begins a bounded gap. -/
theorem exists_boundedContactGap_from {S : Set ℝ} (hS : S.Finite) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    ∃ u, (a, u) ∈ boundedContactGaps S := by
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image (S ∩ Ioi a) id (hS.inter_of_left _)
    ⟨b, hb, hab⟩
  exact ⟨u, ha, hu.1, hu.2, fun r hr h => (not_lt_of_ge (hmin r ⟨hr, h.1⟩)) h.2⟩

theorem disjoint_boundedContactGaps {S : Set ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ boundedContactGaps S) (hq : q ∈ boundedContactGaps S) (hne : p ≠ q) :
    Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2) := by
  apply Set.disjoint_left.mpr
  intro r hr hs
  have hl : p.1 = q.1 := le_antisymm
    (le_of_not_gt fun h => hq.2.2.2 p.1 hp.1 ⟨h, hr.1.trans hs.2⟩)
    (le_of_not_gt fun h => hp.2.2.2 q.1 hq.1 ⟨h, hs.1.trans hr.2⟩)
  have hu : p.2 = q.2 := le_antisymm
    (le_of_not_gt fun h => hp.2.2.2 q.2 hq.2.1 ⟨hr.1.trans hs.2, h⟩)
    (le_of_not_gt fun h => hq.2.2.2 p.2 hp.2.1 ⟨hs.1.trans hr.2, h⟩)
  exact hne (Prod.ext hl hu)

private theorem re_halfPlaneBentArc_mem {a b α t : ℝ} (hab : a < b)
    (hα : 0 < α) (hαπ : α < Real.pi / 2) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (halfPlaneBentArc a b α t).re ∈ Ioo a b := by
  have hmem (s : ℝ) (hs : s ∈ interval) :
      α * (2 * s - 1) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hmono : StrictMonoOn (fun s => (halfPlaneBentArc a b α s).re) interval := by
    intro s hs u hu hsu
    exact add_lt_add_right (mul_lt_mul_of_pos_left
      (Real.strictMonoOn_sin (hmem s hs) (hmem u hu)
        (mul_lt_mul_of_pos_left (by linarith) hα)) (arcRadius_pos hab hα hαπ)) _
  obtain ⟨h₀, h₁⟩ := halfPlaneBentArc_start_end (a := a) (b := b) hα hαπ
  have hL := hmono (show (0 : ℝ) ∈ interval from ⟨le_rfl, zero_le_one⟩) (mem_Icc_of_Ioo ht) ht.1
  have hU := hmono (mem_Icc_of_Ioo ht) (show (1 : ℝ) ∈ interval from ⟨zero_le_one, le_rfl⟩) ht.2
  exact ⟨by simpa [h₀] using hL, by simpa [h₁] using hU⟩

/-- In the half-plane chart the bent arc is strictly inside the semicircle on its
contact interval. This selects the side of the geodesic away from the pole. -/
theorem halfPlaneBentArc_inside_diameter_disk {a b α t : ℝ} (hab : a < b)
    (hα : 0 < α) (hαπ : α < Real.pi / 2) (ht : t ∈ Ioo (0 : ℝ) 1) :
    halfPlaneBentArc a b α t ∈ ball (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2) := by
  let r := arcRadius a b α
  let u := α * (2 * t - 1)
  have hr : 0 < r := arcRadius_pos hab hα hαπ
  have hsin := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hscale : (b - a) / 2 = r * Real.sin α := by
    dsimp [r, arcRadius]
    field_simp
  have hcos := Real.cos_pos_of_mem_Ioo
    (show α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [Real.pi_pos], hαπ⟩)
  have him : 0 < r * (Real.cos u - Real.cos α) := halfPlaneBentArc_im_pos hab hα hαπ ht
  have hgap : 0 < 2 * (r * Real.cos α) * (r * (Real.cos u - Real.cos α)) := by positivity
  rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by linarith), Complex.sq_norm,
    Complex.normSq_apply]
  change ((a + b) / 2 + r * Real.sin u - (a + b) / 2) *
      ((a + b) / 2 + r * Real.sin u - (a + b) / 2) +
      (r * (Real.cos u - Real.cos α) - 0) * (r * (Real.cos u - Real.cos α) - 0) <
      ((b - a) / 2) ^ 2
  rw [hscale]
  nlinarith only [hgap, congrArg (fun z : ℝ => r ^ 2 * z) (Real.sin_sq_add_cos_sq u),
    congrArg (fun z : ℝ => r ^ 2 * z) (Real.sin_sq_add_cos_sq α)]

/-- The open half-disk under the contact geodesic, pulled back to the support disk. -/
def stopGapCap (x q : Plane) (p : ℝ × ℝ) : Set Plane :=
  let e := Complex.orthonormalBasisOneI.repr.symm
  {w | bishopMobius (e x) (e q) (e w) ∈ ball (((p.1+p.2)/2 : ℝ) : ℂ) ((p.2-p.1)/2) ∧
    0 < (bishopMobius (e x) (e q) (e w)).im}

private theorem crosscut_endpoints_from_interior {P : Set Plane} (ho : IsOpen P) {γ : Curve}
    (hγ : IsCrosscut P γ) :
    closure (cutInterior γ) ∩ frontier P = {γ 0, γ 1} := by
  have hc : closure (Ioo (0 : ℝ) 1) = interval := closure_Ioo (by norm_num)
  have himg : γ '' interval = closure (cutInterior γ) := by
    simpa only [hc, cutInterior] using image_closure_of_isCompact (f := γ)
      (s := Ioo (0 : ℝ) 1) (hc ▸ isCompact_Icc) (hc ▸ hγ.1)
  rw [← himg]
  ext z
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hf⟩
    obtain h | h := eq_or_lt_of_le ht.1
    · simp [← h]
    obtain h' | h' := lt_or_eq_of_le ht.2
    · exact False.elim (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) hf
        (hγ.2.2.2.2 ⟨h, h'⟩))
    · simp [h']
  · rintro (rfl | h)
    · exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hγ.2.2.1⟩
    · obtain rfl : z = γ 1 := h
      exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, hγ.2.2.2.1⟩

/-- Every bounded contact gap in the chart has a normalized crosscut whose horizontal
coordinate stays strictly between the two endpoints throughout its interior. -/
theorem exists_normalized_stopGap_cut_with_image {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {x q : Plane} (hx : x ∈ P) (hq : q ∈ sphere x (clearance P x))
    (hnq : q ∉ medialContacts P x) {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi / 2)
    {p : ℝ × ℝ} (hp : p ∈ boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x)) :
    ∃ σ : Curve, IsCrosscut P σ ∧ Nonempty (NormalizedCut P σ (Real.pi ^ 2 / (2 * α)) (Real.sin α)) ∧
      (∃ a ∈ medialContacts P x, ∃ b ∈ medialContacts P x, diskPoleCoordinate x q a = p.1 ∧
        diskPoleCoordinate x q b = p.2 ∧ ({σ 0, σ 1} : Set Plane) = {a, b}) ∧
      cutInterior σ ⊆ ball x (clearance P x) ∧
      cutInterior σ ⊆ stopGapCap x q p ∧
      MapsTo (diskPoleCoordinate x q) (cutInterior σ) (Ioo p.1 p.2) ∧
      cutInterior σ = cutInterior (planeBentCrosscut
        (Complex.orthonormalBasisOneI.repr.symm x) (Complex.orthonormalBasisOneI.repr.symm q)
        p.1 p.2 α) := by
  let e := Complex.orthonormalBasisOneI.repr
  obtain ⟨a, ha, haR⟩ := hp.1
  obtain ⟨b, hb, hbR⟩ := hp.2.1
  have hnorm {z : Plane} (hz : z ∈ sphere x (clearance P x)) :
      ‖e.symm z - e.symm x‖ = clearance P x := by
    rw [← dist_eq_norm, e.symm.isometry.dist_eq]
    exact mem_sphere.mp hz
  have hqx : e.symm q ≠ e.symm x := by
    intro h
    have hh := hnorm hq
    rw [h, sub_self, norm_zero] at hh
    exact (clearance_pos ho hproper hx).ne' hh.symm
  have hne {z : Plane} (hz : z ∈ medialContacts P x) : e.symm z ≠ e.symm q :=
    fun he => hnq (e.symm.injective he ▸ hz)
  have hreal {z : Plane} (hz : z ∈ medialContacts P x) :
      bishopMobius (e.symm x) (e.symm q) (e.symm z) = (diskPoleCoordinate x q z : ℂ) := by
    have him := (bishopMobius_im_eq_zero_iff (hne hz)).mpr ((hnorm hz.2).trans (hnorm hq).symm)
    exact Complex.ext rfl (by simpa using him)
  have hD : ball (e (e.symm x)) ‖e.symm q - e.symm x‖ ⊆ P := by
    rw [e.apply_symm_apply, hnorm hq]
    exact ball_clearance_subset P x
  have haF : e (e.symm a) ∈ frontier P := by simpa using ha.1
  have hbF : e (e.symm b) ∈ frontier P := by simpa using hb.1
  have ha' := (hreal ha).trans (congrArg Complex.ofReal haR)
  have hb' := (hreal hb).trans (congrArg Complex.ofReal hbR)
  have hab := hp.2.2.1
  obtain ⟨σ, hσ, hcert, he⟩ := exists_normalized_planeBentCrosscut hqx (hne ha) (hne hb) hab hα hαπ
    ha' hb' haF hbF hD
  obtain ⟨hγ, hball, h₀, h₁⟩ := isCrosscut_planeBentCrosscut hqx (hne ha) (hne hb) hab hα hαπ
    ha' hb' haF hbF hD
  have hmap {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
      bishopMobius (e.symm x) (e.symm q)
        (e.symm (planeBentCrosscut (e.symm x) (e.symm q) p.1 p.2 α t)) = halfPlaneBentArc p.1 p.2 α t := by
    have hreg : halfPlaneBentArc p.1 p.2 α t ≠ -Complex.I := by
      intro hh
      have him := halfPlaneBentArc_im_pos hab hα hαπ ht
      rw [hh] at him
      norm_num at him
    change bishopMobius _ _ (e.symm (e (bishopMobiusInverse _ _ _))) = _
    rw [e.symm_apply_apply, bishopMobius_bishopMobiusInverse hqx hreg]
  refine ⟨σ, hσ, hcert, ⟨a, ha, b, hb, haR, hbR, ?_⟩, ?_, ?_, ?_, he⟩
  · rw [← crosscut_endpoints_from_interior ho hσ, he, crosscut_endpoints_from_interior ho hγ, h₀, h₁]
    change ({e (e.symm a), e (e.symm b)} : Set Plane) = {a, b}
    rw [e.apply_symm_apply, e.apply_symm_apply]
  · rw [he]
    rintro _ ⟨t, ht, rfl⟩
    have hh := hball ht
    change _ ∈ ball (e (e.symm x)) ‖e.symm q - e.symm x‖ at hh
    rwa [e.apply_symm_apply, hnorm hq] at hh
  · rw [he]
    rintro _ ⟨t, ht, rfl⟩
    change bishopMobius (e.symm x) (e.symm q) _ ∈ _ ∧ 0 < (bishopMobius (e.symm x) (e.symm q) _).im
    rw [hmap ht]
    exact ⟨halfPlaneBentArc_inside_diameter_disk hab hα hαπ ht, halfPlaneBentArc_im_pos hab hα hαπ ht⟩
  · rw [he]
    rintro _ ⟨t, ht, rfl⟩
    change (bishopMobius (e.symm x) (e.symm q) _).re ∈ _
    rw [hmap ht]
    exact re_halfPlaneBentArc_mem hab hα hαπ ht

theorem exists_normalized_stopGap_cut {P : Set Plane} (ho : IsOpen P)
    (hproper : P ≠ univ) {x q : Plane} (hx : x ∈ P) (hq : q ∈ sphere x (clearance P x))
    (hnq : q ∉ medialContacts P x) {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi / 2)
    {p : ℝ × ℝ} (hp : p ∈ boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x)) :
    ∃ σ : Curve, IsCrosscut P σ ∧ Nonempty (NormalizedCut P σ (Real.pi ^ 2 / (2 * α)) (Real.sin α)) ∧
      (∃ a ∈ medialContacts P x, ∃ b ∈ medialContacts P x, diskPoleCoordinate x q a = p.1 ∧
        diskPoleCoordinate x q b = p.2 ∧ ({σ 0, σ 1} : Set Plane) = {a, b}) ∧
      cutInterior σ ⊆ ball x (clearance P x) ∧
      cutInterior σ ⊆ stopGapCap x q p ∧
      MapsTo (diskPoleCoordinate x q) (cutInterior σ) (Ioo p.1 p.2) := by
  obtain ⟨σ,hσ,hcert,hends,hball,hcap,hstrip,_⟩ :=
    exists_normalized_stopGap_cut_with_image ho hproper hx hq hnq hα hαπ hp
  exact ⟨σ,hσ,hcert,hends,hball,hcap,hstrip⟩

/-- With the pole in the near arc towards the root, all bounded consecutive contact
pairs admit simultaneous disjoint normalized crosscuts in the stopping disk. -/
def HasNonrootStopCuts {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (α : ℝ) : Prop :=
    ∃ q ∈ medialNearArc hp hx hy hproper,
      let G := boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x)
      G.Finite ∧ G.Nonempty ∧ ∃ σ : G → Curve,
        (∀ i, IsCrosscut P (σ i) ∧ Nonempty (NormalizedCut P (σ i) (Real.pi ^ 2 / (2 * α)) (Real.sin α)) ∧
          (∃ a ∈ medialContacts P x, ∃ b ∈ medialContacts P x, diskPoleCoordinate x q a = i.val.1 ∧
            diskPoleCoordinate x q b = i.val.2 ∧ ({σ i 0, σ i 1} : Set Plane) = {a, b}) ∧
          cutInterior (σ i) ⊆ ball x (clearance P x) ∧ cutInterior (σ i) ⊆ stopGapCap x q i.val) ∧
        Pairwise (fun i j => Disjoint (cutInterior (σ i)) (cutInterior (σ j)))

theorem exists_nonroot_stopGap_cuts {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    HasNonrootStopCuts hp hx hy hproper α := by
  classical
  obtain ⟨w, _, hw⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨q, hq, hqcomp⟩, _⟩ := overlapNearArc_spec hp.1 hproper hx w
  refine ⟨q, ?_, ?_⟩
  · rw [← hw, hqcomp]
    exact mem_connectedComponentIn hq
  let G := boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x)
  obtain ⟨_, _, _, _, hF, _, _⟩ := hp.exists_indexed_frontier
  have hfin := (medialContacts_finite_of_indexed_frontier hp.1 hF x).1
  have hf := hfin.image (diskPoleCoordinate x q)
  refine ⟨finite_boundedContactGaps hf, ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := hx.2
    have hD := diskPoleCoordinate_injOn_contacts hp.1 hproper hx.1 hq.1 hq.2
    have hne : diskPoleCoordinate x q a ≠ diskPoleCoordinate x q b := fun he => hab (hD ha hb he)
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨u, hu⟩ := exists_boundedContactGap_from hf (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) h
      exact ⟨(_,u), hu⟩
    · obtain ⟨u, hu⟩ := exists_boundedContactGap_from hf (mem_image_of_mem _ hb) (mem_image_of_mem _ ha) h
      exact ⟨(_,u), hu⟩
  choose σ hcut hcert hend hball hcap hstrip using fun i : G =>
    exists_normalized_stopGap_cut hp.1 hproper hx.1 hq.1 hq.2 hα hαπ i.property
  refine ⟨σ, fun i => ⟨hcut i, hcert i, hend i, hball i, hcap i⟩, ?_⟩
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hi hj =>
    Set.disjoint_left.mp (disjoint_boundedContactGaps i.property j.property
      (fun he => hij (Subtype.ext he))) (hstrip i hi) (hstrip j hj)

/-- Insert the whole nonempty family at the first angle crossing along an oriented
piecewise quadratic traversal, retaining the lower bound in the initial scale. -/
theorem first_angle_crossing_with_stopCuts {P : Set Plane} (hp : JordanPolygon P)
    {root : Plane} (hr : root ∈ medialAxis P) (hproper : P ≠ univ)
    (T : Set ↥(medialAxis P \ {root})) (p : ℝ → T) (v : ℕ → ℝ) (n : ℕ) (hv : Monotone v)
    {K : ℝ≥0} (hK : LipschitzOnWith K p (Icc (v 0) (v n)))
    (hpieces : ∀ i < n, ∃ f : ℝ → Plane, HasQuadraticParam f ∧ Function.Injective f ∧
      Continuous f ∧ (∀ t ∈ Icc (v i) (v (i+1)), (p t).val.val = f t) ∧
      ∀ t ∈ Ioc (v i) (v (i+1)), ∀ᶠ s in 𝓝[Ioo (v i) t] t,
        (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) root)
    (q : Plane) (hq : q ≠ root) (hsafe : ∀ x : T, q ∉ rootMedialFarArc hp hr hproper x.val)
    {κ α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi / 2) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let M u := rootFarArcSineMax hp hr hproper (e q) (p u).val
    let R := rootFarArcScale hp hr hproper q (p (v 0)).val
    M (v 0) < κ → κ ≤ M (v n) →
      ∃ t ∈ Ioc (v 0) (v n), M t = κ ∧ (∀ s ∈ Ico (v 0) t, M s < κ) ∧
        IsGreatest (M '' Icc (v 0) t) κ ∧
        (κ - M (v 0)) * R ≤ 128 * (3 + 2 * Real.pi) * K * (t-v 0) ∧
        HasNonrootStopCuts hp (p t).val.property.1
          (show root ∈ medialAxis P \ {(p t).val.val} from ⟨hr, Ne.symm (p t).val.property.2⟩) hproper α := by
  intro e M R ha hb
  obtain ⟨t, ht, he, hbefore, hmax, hscale⟩ := first_angle_crossing_at_initial_scale
    hp hr hproper T p v n hv hK hpieces q hq hsafe ha hb
  exact ⟨t, ht, he, hbefore, hmax, hscale,
    exists_nonroot_stopGap_cuts hp _ _ hproper hα hαπ⟩

end

end Mo510489
