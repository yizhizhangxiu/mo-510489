import Mo510489.BishopRootBranchChart
import Mo510489.BishopChildForwardSide

/-! The local child geometry is valid at the original root as well.
The parent is any medial center, and the chart is the actual child branch pole.
Candidate, not kernel checked here. -/
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₉ := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

theorem RegularMedialStoppingTree.branch_child_chord_bound₁₀ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (X : medialAxis P) (y : T.StopNode) (hxy : y.val ∈ T.child X.val)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {τ : Curve} (hτ : τ ∈ T.cuts y) {p q : Plane} (hpτ : p ∈ cutInterior τ) (hqτ : q ∈ cutInterior τ) :
    let Y : ↥(medialAxis P \ {X.val}) := ⟨y.val,((T.child_spec X).2.1 y.val hxy).1.1⟩
    let J := signedSupportChart X.val (T.pole X (medialBranchOf Y))
    |(J p-J q).im| ≤ (1/Real.cos (2*α))*|(J p-J q).re| := by
  intro Y J
  obtain ⟨hout,_,⟨a,b,_,hpair⟩,_⟩ := (T.child_spec X).2.1 y.val hxy
  obtain ⟨z,hz⟩ := hp.exists_outward_at_two_contacts
    ⟨T.root.property,Ne.symm y.property.2⟩ y.property.1 hproper hpair
  have hθ₀ := hlo.trans (T.threshold_bounds X).1
  have hθ₁ := (T.threshold_bounds X).2.trans_le hgap
  have hε : Real.arcsin (T.threshold X) < α := by
    have hh := Real.arcsin_lt_arcsin (show -1 ≤ T.threshold X by linarith) hθ₁ (Real.sin_le_one _)
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) hαπ.le] at hh
  have hlow := T.child_farArc_lower₆ hhi X Y hxy
  obtain ⟨δ,φ,hδ,hε',hh,_,_,_,hcap⟩ :=
    T.lower_child_cut_is_upward_cap hhi hαπ X Y hxy z hz hlow hε
  have hτ' : τ ∈ T.cuts ⟨Y.val,Y.property.1,hout.child_ne_root T.root.property⟩ := hτ
  obtain ⟨p',⟨s,hs,rfl⟩,hp'⟩ := hcap τ hτ' (mem_image_of_mem _ hpτ)
  obtain ⟨q',⟨t,ht,rfl⟩,hq'⟩ := hcap τ hτ' (mem_image_of_mem _ hqτ)
  have hpEq := hp'.symm
  have hqEq := hq'.symm
  change |(signedSupportChart X.val (T.pole X (medialBranchOf Y)) p-signedSupportChart X.val (T.pole X (medialBranchOf Y)) q).im| ≤
    (1/Real.cos (2*α))*|(signedSupportChart X.val (T.pole X (medialBranchOf Y)) p-signedSupportChart X.val (T.pole X (medialBranchOf Y)) q).re|
  unfold signedSupportChart
  rw [hpEq,hqEq]
  exact rotated_cap_chord_bound₈ (α := 2*α) hh (by linarith [abs_nonneg φ]) (by linarith) hsmall (mem_Icc_of_Ioo hs) (mem_Icc_of_Ioo ht)


theorem RegularMedialStoppingTree.branch_child_other_forward₁₀ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (X : medialAxis P) {y : T.StopNode} (B : ActiveSignedNode₃ T y)
    (hxy : y.val ∈ T.child X.val)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    (K : ℝ≥0) (hK : 1/Real.cos (2*α) ≤ (K:ℝ))
    {w : Plane} (hw : w ∈ cutInterior B.σ) (d : ℂ) (hd : SteepUp₇ K d) :
    let Y : ↥(medialAxis P \ {X.val}) := ⟨y.val,((T.child_spec X).2.1 y.val hxy).1.1⟩
    let s := T.pole X (medialBranchOf Y)
    let J := signedSupportChart X.val s
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ,
      J w+(t:ℂ)*d ∈ J '' ((B.chart.toOpenCutSide hα hαπ).other ∩ ball y.val (clearance P y.val)) := by
  intro Y s J
  have hout := ((T.child_spec X).2.1 y.val hxy).1
  have hs := T.pole_spec X (medialBranchOf Y)
  have hsafe := hs.2 Y (mem_connectedComponentIn Y.property)
  have hr := clearance_pos hp.1 hproper X.property.1
  have hy := clearance_pos hp.1 hproper y.property.1.1
  let C := bishopDiskCenter (e₉.symm X.val) (e₉.symm s) (e₉.symm y.val) (clearance P y.val)
  let R := bishopDiskRadius (e₉.symm X.val) (e₉.symm s) (e₉.symm y.val) (clearance P y.val)
  obtain ⟨hR,hb,hc,hf⟩ := signed_chart_child_disk₉ hr hs.1.1 hy hsafe
  have hwB := (B.chart.cut_zero hα hαπ).1 hw
  have hwJ : J w ∈ ball C R := hb ▸ mem_image_of_mem J hwB
  obtain ⟨v,hv,hvre,hvim,hvup⟩ := upper_circle_vertical_point₉ hR hwJ
  obtain ⟨p,hps,hpv⟩ := hf.symm ▸ hv
  have hlow := T.child_farArc_lower₆ hhi X Y hxy
  have hlow' : ∀ z ∈ rootMedialFarArc hp X.property hproper Y, (J z-C).im < 0 := by
    intro z hz
    have h := hlow z hz
    exact hlow z hz
  have hpfar : p ∉ rootMedialFarArc hp X.property hproper Y := by
    intro h
    have hh := hlow' p h
    rw [show J p = v from by simpa only [J] using hpv] at hh
    exact hh.not_gt hvup
  have hfree : p ∉ medialContacts P y.val := fun h => hpfar (contact_mem_rootMedialFarArc hp X.property hproper Y h)
  have hpP : p ∈ P := ((sphere_inter_eq_sdiff_medialContacts hp.1 hy).symm ▸
    (show p ∈ sphere y.val (clearance P y.val) \ medialContacts P y.val from ⟨hps,hfree⟩)).2
  have hdiff : B.z.val ∉ connectedComponentIn (medialAxis P \ {y.val}) X.val := by
    rw [← connectedComponentIn_eq (hout.parent_on_root_side hp T.root.property X.property)]
    exact B.outward.2
  have hnear : p ∉ medialNearArc hp y.property.1 B.z.property hproper := fun h =>
    hpfar (hp.closed_outgoing_gap_subset_farArc X.property hproper Y.property B.z.property hdiff (subset_closure h))
  have hpB : p ∈ (B.chart.toOpenCutSide hα hαπ).other := by
    have houtside : p ∈ P \ ball y.val (clearance P y.val) := ⟨hpP,fun h => (mem_ball.mp h).ne (mem_sphere.mp hps)⟩
    have hns : p ∉ connectedComponentIn (P \ medialSpokes P y.val) B.z.val := fun h =>
      hnear ((hp.mem_medialNearArc_iff_spokeComponent y.property.1 B.z.property hproper ⟨hps,hfree⟩).mpr h)
    exact Or.inr ⟨houtside,outside_disk_mem_slit₂ hp hproper houtside,hns⟩
  have hup : SteepUp₇ K (J p-J w) := by
    rw [show J p = v from by simpa only [J] using hpv]
    unfold SteepUp₇
    rw [Complex.sub_re,hvre,sub_self,abs_zero,mul_zero,Complex.sub_im]
    exact sub_pos.mpr hvim
  have hslope : ∀ z ∈ cutInterior B.σ, |(J z-J w).im| ≤ (K:ℝ)*|(J z-J w).re| := by
    intro z hz
    exact (T.branch_child_chord_bound₁₀ X y hxy hlo hhi hα hαπ hgap hsmall B.σmem hz hw).trans
      (mul_le_mul_of_nonneg_right hK (abs_nonneg _))
  let g (t : ℝ) := J w+(t:ℂ)*d
  have hg : Continuous g := by dsimp [g]; fun_prop
  have h0 : g 0 ∈ ball C R := by simpa [g] using hwJ
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (isOpen_ball.preimage hg) 0 h0
  refine ⟨δ,hδ,fun t ht => ?_⟩
  have htB : g t ∈ ball C R := hball (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]; exact ht.2)
  have htup : SteepUp₇ K (g t-J w) := by
    have he : g t-J w = (t:ℂ)*d := by dsimp [g]; ring
    rw [he]
    unfold SteepUp₇ at hd ⊢
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    rw [abs_mul,abs_of_pos ht.1]
    calc
      _ = t*((K:ℝ)*|d.re|) := by ring
      _ < t*d.im := mul_lt_mul_of_pos_left hd ht.1
  exact chart_child_upper_side₉ (B.chart.toOpenCutSide hα hαπ) hr hs.1.1 hsafe
    (ball_clearance_subset P y.val) hb hc hw hpB (sphere_subset_closedBall hps) hup hslope htB htup

end
end Mo510489
