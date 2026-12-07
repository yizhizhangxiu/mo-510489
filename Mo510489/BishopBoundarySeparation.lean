import Mo510489.BishopInput
import Mo510489.HoleFilling
import Mo510489.MedialAxisNearArc

/-! # Euclidean separation from bounded turning on the piece boundaries -/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489 (Plane Curve IsCrosscut remainder interval)

noncomputable section

/-- Two closed sets met by a segment have consecutive hits of opposite colors
whenever they are disjoint along that segment. Between these hits the segment
lies entirely in one complementary component. -/
private theorem exists_segment_gap {A B : Set Plane} (hA : IsClosed A) (hB : IsClosed B)
    {x y : Plane} (hx : x ∈ A) (hy : y ∈ B)
    (hoff : ∀ t ∈ interval, AffineMap.lineMap x y t ∉ A ∩ B) :
    let f : ℝ → Plane := AffineMap.lineMap x y
    ∃ a ∈ interval, ∃ b ∈ interval, a < b ∧ f a ∈ A ∧ f b ∈ B ∧
      ∃ w ∈ (A ∪ B)ᶜ, f a ∈ frontier (connectedComponentIn (A ∪ B)ᶜ w) ∧
        f b ∈ frontier (connectedComponentIn (A ∪ B)ᶜ w) := by
  intro f
  have hf : Continuous f := (lipschitzWith_lineMap x y).continuous
  obtain ⟨b,hb⟩ := (isCompact_Icc.inter_right (hB.preimage hf)).exists_isLeast
    (show (interval ∩ f ⁻¹' B).Nonempty from ⟨1,⟨zero_le_one,le_rfl⟩,by simpa [f] using hy⟩)
  obtain ⟨a,ha⟩ := (isCompact_Icc.inter_right (hA.preimage hf)).exists_isGreatest
    (show (Icc 0 b ∩ f ⁻¹' A).Nonempty from ⟨0,⟨le_rfl,hb.1.1.1⟩,by simpa [f] using hx⟩)
  have hab : a < b := lt_of_le_of_ne ha.1.1.2 (by
    intro he
    exact hoff b hb.1.1 ⟨he ▸ ha.1.2,hb.1.2⟩)
  have hgap : f '' Ioo a b ⊆ (A ∪ B)ᶜ := by
    rintro _ ⟨s,hs,rfl⟩ (h | h)
    · exact hs.1.not_ge (ha.2 ⟨⟨ha.1.1.1.trans hs.1.le,hs.2.le⟩,h⟩)
    · exact hs.2.not_ge (hb.2 ⟨⟨ha.1.1.1.trans hs.1.le,hs.2.le.trans hb.1.1.2⟩,h⟩)
  obtain ⟨u,hu⟩ := exists_between hab
  let W := connectedComponentIn (A ∪ B)ᶜ (f u)
  have hsub : f '' Ioo a b ⊆ W :=
    (isPreconnected_Ioo.image f hf.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hu) hgap
  have hfront (s : ℝ) (hs : s ∈ Icc a b) (hs' : f s ∈ A ∪ B) : f s ∈ frontier W := by
    refine ⟨?_,fun hi => (connectedComponentIn_subset _ _ (interior_subset hi)) hs'⟩
    apply closure_mono hsub
    apply image_closure_subset_closure_image hf
    exact ⟨s,by rwa [closure_Ioo hab.ne],rfl⟩
  exact ⟨a,⟨ha.1.1.1,ha.1.1.2.trans hb.1.1.2⟩,b,hb.1.1,hab,ha.1.2,hb.1.2,
    f u,hgap (mem_image_of_mem _ hu),hfront a ⟨le_rfl,hab.le⟩ (Or.inl ha.1.2),
    hfront b ⟨hab.le,le_rfl⟩ (Or.inr hb.1.2)⟩

/-- A quantitative bounded-turning condition on each component frontier
implies interior-scale separation for an already locally finite crosscut family.
The same estimate works for cuts on different supporting disks. -/
theorem cutSeparation_of_boundedTurning_frontiers {P : Set Plane} (hP : IsOpen P)
    {C : Set Curve} (hcross : ∀ γ ∈ C, IsCrosscut P γ)
    (hdis : ∀ γ ∈ C, ∀ η ∈ C, γ ≠ η → Disjoint (cutInterior γ) (cutInterior η))
    (hloc : LocallyFinite (fun γ : C => (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val))
    {M : ℝ} (hM : 0 ≤ M)
    (hturn : ∀ w ∈ remainder P C, let F := frontier (connectedComponentIn (remainder P C) w)
      ∀ a ∈ F, ∀ b ∈ F, ∃ S ⊆ F, IsPreconnected S ∧ a ∈ S ∧ b ∈ S ∧
        S ⊆ closedBall a (M * dist a b)) :
    CutSeparation P C (1 / (1 + M)) := by
  classical
  intro γ hγ η hη hne x hx y hy r hr hxP _
  let D := C \ {γ}
  let A := (remainder P {γ})ᶜ
  let B := (remainder P D)ᶜ
  have hopen (E : Set Curve) (hE : E ⊆ C) : IsOpen (remainder P E) := by
    apply isOpen_remainder_of_locallyFinite hP (fun σ hσ => hcross σ (hE hσ))
    exact hloc.comp_injective (g := Set.inclusion hE) (Set.inclusion_injective hE)
  have hA : IsClosed A := (hopen {γ} (singleton_subset_iff.mpr hγ)).isClosed_compl
  have hB : IsClosed B := (hopen D sdiff_subset).isClosed_compl
  have memR (E : Set Curve) (z : Plane) : z ∈ remainder P E ↔
      z ∈ P ∧ ∀ σ ∈ E, z ∉ cutInterior σ := by
    simp [remainder,cutInterior]
  have hcover : (A ∪ B)ᶜ = remainder P C := by
    ext z
    change ¬ (_ ∨ _) ↔ _
    simp only [not_or, A, B, mem_compl_iff, not_not, memR]
    constructor
    · rintro ⟨⟨hz,h₁⟩,_,h₂⟩
      refine ⟨hz,fun σ hσ => ?_⟩
      by_cases he : σ = γ
      · exact h₁ σ he
      · exact h₂ σ ⟨hσ,he⟩
    · exact fun ⟨hz,h⟩ => ⟨⟨hz,fun σ hσ => h σ (hσ ▸ hγ)⟩,hz,fun σ hσ => h σ hσ.1⟩
  have hsep {z : Plane} (hz : z ∈ P) : z ∉ A ∩ B := by
    rintro ⟨ha,hb⟩
    have hγz : z ∈ cutInterior γ := by
      by_contra h
      exact ha ((memR _ _).mpr ⟨hz,by simpa using h⟩)
    apply hb ((memR _ _).mpr ⟨hz,?_⟩)
    exact fun σ hσ => disjoint_left.mp (hdis γ hγ σ hσ.1 (Ne.symm hσ.2)) hγz
  have hxA : x ∈ A := fun h => (memR _ _).mp h |>.2 γ (mem_singleton _) hx
  have hyB : y ∈ B := fun h => (memR _ _).mp h |>.2 η ⟨hη,hne.symm⟩ hy
  have hpos : 0 < 1 + M := by linarith
  by_contra! hshort
  have hdist : (1+M) * dist x y < r := by
    rw [one_div_mul_eq_div,lt_div_iff₀ hpos] at hshort
    linarith only [hshort]
  have hxy : dist x y < r := by linarith [mul_nonneg hM (dist_nonneg (x := x) (y := y))]
  let f : ℝ → Plane := AffineMap.lineMap x y
  have hfx (t : ℝ) (ht : t ∈ interval) : dist (f t) x ≤ dist x y := by
    rw [show dist (f t) x = _ from dist_lineMap_left x y t, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left dist_nonneg ht.2
  obtain ⟨a,ha,b,hb,hab,haA,hbB,w,hw,haF,hbF⟩ := exists_segment_gap hA hB hxA hyB
    (fun t ht => hsep (hxP (mem_ball.mpr ((hfx t ht).trans_lt hxy))))
  rw [hcover] at hw haF hbF
  obtain ⟨S,hSF,hconn,haS,hbS,hSball⟩ := hturn w hw _ haF _ hbF
  have hab' : dist (f a) (f b) ≤ dist x y := by
    rw [show dist (f a) (f b) = _ from dist_lineMap_lineMap x y a b,Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr hab.le)]
    apply mul_le_of_le_one_left dist_nonneg
    linarith [ha.1,hb.2]
  have hSP {z : Plane} (hz : z ∈ S) : z ∈ P := by
    apply hxP
    apply mem_ball.mpr
    have hlead := hfx a ha
    have hzlen := (mem_closedBall.mp (hSball hz)).trans (mul_le_mul_of_nonneg_left hab' hM)
    linarith only [hzlen,hlead,hdist,dist_triangle z (f a) x]
  have hSC : S ⊆ A ∪ B := by
    have hfront := frontier_connectedComponentIn_subset_compl (hopen C Subset.rfl) w
    intro z hz
    by_contra hz'
    exact hfront (hSF hz) (hcover ▸ (show z ∈ (A ∪ B)ᶜ from hz'))
  have hsplit := isPreconnected_iff_subset_of_disjoint_closed.mp hconn A B hA hB hSC
    (eq_empty_iff_forall_notMem.mpr fun _ hz => hsep (hSP hz.1) hz.2)
  exact hsplit.elim (fun h => hsep (hSP hbS) ⟨h hbS,hbB⟩) (fun h => hsep (hSP haS) ⟨haA,h haS⟩)

/-- A chord based at a point of the unit circle cuts out a connected closed cap. -/
private theorem unit_circle_chord_cap {a b : Plane}
    (ha : a ∈ sphere (0 : Plane) 1) (hb : b ∈ sphere (0 : Plane) 1) :
    ∃ S ⊆ sphere (0 : Plane) 1, IsPreconnected S ∧ a ∈ S ∧ b ∈ S ∧
      S ⊆ closedBall a (dist a b) := by
  have hcen : dist (0 : Plane) a = 1 := (dist_comm _ _).trans (mem_sphere.mp ha)
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨{a},singleton_subset_iff.mpr ha,isPreconnected_singleton,mem_singleton _,
      mem_singleton _,singleton_subset_iff.mpr (mem_closedBall.mpr le_rfl)⟩
  have hd := dist_pos.mpr hab
  by_cases h : dist a b < 2
  · have h₁ : dist (0 : Plane) a < 1 + dist a b := by linarith
    have h₂ : (1:ℝ) < dist a b + dist (0 : Plane) a := by linarith
    have h₃ : dist a b < 1 + dist (0 : Plane) a := by linarith
    have hne : (0 : Plane) ≠ a := dist_pos.mp (by linarith)
    have hc := (isPathConnected_sphere_inter_ball zero_lt_one hd hne h₁ h₂ h₃).isConnected.isPreconnected.closure
    rw [closure_sphere_inter_ball zero_lt_one hd hne h₁ h₂ h₃] at hc
    exact ⟨_,inter_subset_left,hc,⟨ha,mem_closedBall_self hd.le⟩,
      ⟨hb,mem_closedBall.mpr (dist_comm b a).le⟩,inter_subset_right⟩
  · have hconn := isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num [Plane])
      (0 : Plane) (show (0:ℝ) ≤ 1 from zero_le_one)
    refine ⟨_,Subset.rfl,hconn.isConnected.isPreconnected,ha,hb,fun z hz => mem_closedBall.mpr ?_⟩
    linarith [dist_triangle z 0 a,mem_sphere.mp hz]

/-- A plane bi-Lipschitz disk model controls bounded turning on its boundary
by the product of its forward and inverse Lipschitz constants. -/
theorem boundedTurning_frontier_of_disk_model (F : Plane ≃ₜ Plane) {L J : ℝ≥0}
    (hF : LipschitzWith L F) (hI : LipschitzWith J F.symm)
    {a b : Plane} (ha : a ∈ frontier (F '' ball 0 1)) (hb : b ∈ frontier (F '' ball 0 1)) :
    ∃ S ⊆ frontier (F '' ball 0 1), IsPreconnected S ∧ a ∈ S ∧ b ∈ S ∧
      S ⊆ closedBall a (((L * J : ℝ≥0) : ℝ) * dist a b) := by
  have hfront : F '' sphere 0 1 = frontier (F '' ball 0 1) := by
    rw [← F.image_frontier,frontier_ball _ one_ne_zero]
  rw [← hfront] at ha hb
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  obtain ⟨S,hS,hconn,hxS,hyS,hB⟩ := unit_circle_chord_cap hx hy
  refine ⟨F '' S,hfront ▸ image_mono hS,hconn.image _ F.continuous.continuousOn,
    mem_image_of_mem _ hxS,mem_image_of_mem _ hyS,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hinv := hI.dist_le_mul (F x) (F y)
  rw [F.symm_apply_apply,F.symm_apply_apply] at hinv
  exact mem_closedBall.mpr ((hF.dist_le_mul z x).trans (by
    rw [NNReal.coe_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mem_closedBall.mp (hB hz)).trans hinv) L.coe_nonneg))

end

end Mo510489
