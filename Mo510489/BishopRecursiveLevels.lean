import Mo510489.BishopRootGeneration

/-! # Outward recursion of finite stopping generations -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 (Plane Curve)

noncomputable section

/-- A child is on the side of its parent away from the original root. At
the root itself the component of the deleted point is empty. -/
def OutwardMedialStep (P : Set Plane) (r x y : Plane) : Prop :=
  y ∈ medialAxis P \ {x} ∧ y ∉ connectedComponentIn (medialAxis P \ {x}) r

theorem OutwardMedialStep.parent_on_root_side {P : Set Plane} (hp : JordanPolygon P)
    {r x y : Plane} (hr : r ∈ medialAxis P) (hx : x ∈ medialAxis P)
    (h : OutwardMedialStep P r x y) :
    x ∈ connectedComponentIn (medialAxis P \ {y}) r := by
  have hx' : x ∈ medialAxis P \ {y} := ⟨hx,Ne.symm h.1.2⟩
  by_cases he : r = x
  · subst r
    exact mem_connectedComponentIn hx'
  have hr' : r ∈ medialAxis P \ {x} := ⟨hr,he⟩
  have hoff : r ∉ connectedComponentIn (medialAxis P \ {x}) y := by
    intro hc
    exact h.2 ((connectedComponentIn_eq hc) ▸ mem_connectedComponentIn h.1)
  have hroot := hp.opposite_branch_in_ancestor_component hx h.1 hr' hoff
  rw [← connectedComponentIn_eq hroot]
  exact mem_connectedComponentIn hx'

theorem OutwardMedialStep.child_ne_root {P : Set Plane} {r x y : Plane}
    (hr : r ∈ medialAxis P) (h : OutwardMedialStep P r x y) : y ≠ r := by
  rintro rfl
  exact h.2 (mem_connectedComponentIn ⟨hr,h.1.2⟩)

/-- An outward step moves away from every point on the root side of its parent. -/
theorem OutwardMedialStep.child_on_parent_side {P : Set Plane} (hp : JordanPolygon P)
    {r x y z : Plane} (hx : x ∈ medialAxis P) (h : OutwardMedialStep P r x y)
    (hz : z ∈ connectedComponentIn (medialAxis P \ {x}) r) :
    y ∈ connectedComponentIn (medialAxis P \ {z}) x := by
  have hz' := connectedComponentIn_subset _ _ hz
  apply hp.opposite_branch_in_ancestor_component hx hz' h.1
  rw [← connectedComponentIn_eq hz]
  exact h.2

/-- Children from two incomparable parents stay incomparable, even when
the children's support disks overlap. -/
theorem outward_children_on_root_side {P : Set Plane} (hp : JordanPolygon P) {r x u y z : Plane}
    (hr : r ∈ medialAxis P) (hx : x ∈ medialAxis P) (hu : u ∈ medialAxis P)
    (hxu : x ∈ connectedComponentIn (medialAxis P \ {u}) r)
    (hux : u ∈ connectedComponentIn (medialAxis P \ {x}) r)
    (hy : OutwardMedialStep P r x y) (hz : OutwardMedialStep P r u z) :
    z ∈ connectedComponentIn (medialAxis P \ {y}) r := by
  have hz' := hz.child_on_parent_side hp hu hxu
  rw [← connectedComponentIn_eq hux] at hz'
  have hzM := connectedComponentIn_subset _ _ hz'
  have hdiff : z ∉ connectedComponentIn (medialAxis P \ {x}) y := by
    intro hzy
    exact hy.2 ((connectedComponentIn_eq hz').symm ▸
      ((connectedComponentIn_eq hzy) ▸ mem_connectedComponentIn hy.1))
  have hc := hp.opposite_branch_in_ancestor_component hx hy.1 hzM hdiff
  rwa [← connectedComponentIn_eq (hy.parent_on_root_side hp hr hx)] at hc

/-- The root is level zero. Each subsequent level is the union of the
outgoing children of the preceding level. -/
def medialStopLevel (child : Plane → Set Plane) (r : Plane) : ℕ → Set Plane
  | 0 => {r}
  | n+1 => ⋃ x ∈ medialStopLevel child r n, child x

/-- Finite branching and outward choice give a finite antichain at every
depth, measured from the original root. -/
theorem finite_antichain_medialStopLevel {P : Set Plane} (hp : JordanPolygon P) {r : Plane}
    (hr : r ∈ medialAxis P) (child : Plane → Set Plane)
    (hchild : ∀ x ∈ medialAxis P, (child x).Finite ∧
      RootFacingMedialAntichain P x (child x) ∧ ∀ y ∈ child x, OutwardMedialStep P r x y) :
    ∀ n, (medialStopLevel child r n).Finite ∧ medialStopLevel child r n ⊆ medialAxis P ∧
      RootFacingMedialAntichain P r (medialStopLevel child r n) := by
  intro n
  induction n with
  | zero =>
    refine ⟨finite_singleton r,singleton_subset_iff.mpr hr,?_⟩
    intro i hi j hj hne
    exact (hne ((mem_singleton_iff.mp hi).trans (mem_singleton_iff.mp hj).symm)).elim
  | succ n ih =>
    obtain ⟨hfin,haxis,hanti⟩ := ih
    refine ⟨hfin.biUnion (fun c hc => (hchild c (haxis hc)).1),?_,?_⟩
    · rintro z hz
      obtain ⟨c,hc,hz⟩ := mem_iUnion₂.mp hz
      exact ((hchild c (haxis hc)).2.2 z hz).1.1
    · intro y hy z hz hyz
      obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp hy
      obtain ⟨u,hu,hz⟩ := mem_iUnion₂.mp hz
      have hstep := (hchild x (haxis hx)).2.2 y hy
      by_cases h : x = u
      · subst u
        have hs := (hchild x (haxis hx)).2.1 y hy z hz hyz
        rwa [← connectedComponentIn_eq (hstep.parent_on_root_side hp hr (haxis hx))] at hs
      · exact outward_children_on_root_side hp hr (haxis hx) (haxis hu)
          (hanti u hu x hx (Ne.symm h)) (hanti x hx u hu h) hstep ((hchild u (haxis hu)).2.2 z hz)

/-- An angular stopping rule is selected at each medial center. When it is
iterated, only the branches pointing away from the fixed original root are
used. A superlevel in an active branch therefore still has a selected child. -/
theorem JordanPolygon.exists_outward_stop_recursion_with {P : Set Plane} (hp : JordanPolygon P)
    {r : Plane} (hr : r ∈ medialAxis P) (hproper : P ≠ univ)
    (threshold : (x : medialAxis P) → (↥(medialBranches P x.val) → Plane) → ℝ)
    (hpos : ∀ x Q, 0 < threshold x Q) :
    ∃ (Q : (x : medialAxis P) → ↥(medialBranches P x.val) → Plane) (child : Plane → Set Plane),
      (∀ (x : medialAxis P) (B), IsBranchStopPole P x.val B.val (Q x B)) ∧
      (∀ x : medialAxis P, (child x.val).Finite ∧ RootFacingMedialAntichain P x.val (child x.val) ∧
        (∀ c ∈ child x.val, OutwardMedialStep P r x.val c ∧ ContactChordStep P (threshold x (Q x)) 96 x.val c ∧
          c ∈ Subtype.val '' rootStopGeneration hp x.property hproper (Q x) (threshold x (Q x))) ∧
        ∀ z : ↥(medialAxis P \ {x.val}), OutwardMedialStep P r x.val z.val →
          let q := Complex.orthonormalBasisOneI.repr.symm (Q x (medialBranchOf z))
          threshold x (Q x) ≤ rootFarArcSineMax hp x.property hproper q z →
          ∃ c ∈ child x.val, MedialFirstHitPath hp x.property hproper q (threshold x (Q x)) z.val c) ∧
      (∀ n, (medialStopLevel child r n).Finite ∧ medialStopLevel child r n ⊆ medialAxis P ∧
        RootFacingMedialAntichain P r (medialStopLevel child r n)) := by
  classical
  choose Q hQ H using fun x : medialAxis P => hp.exists_finite_first_stop_generation x.property hproper
  let candidates (x : medialAxis P) : Set Plane := Subtype.val '' rootStopGeneration hp x.property hproper (Q x) (threshold x (Q x))
  let child (x : Plane) : Set Plane := if hx : x ∈ medialAxis P then
    {c ∈ candidates ⟨x,hx⟩ | c ∉ connectedComponentIn (medialAxis P \ {x}) r} else ∅
  have hmem (x : medialAxis P) (c : Plane) :
      c ∈ child x.val ↔ c ∈ candidates x ∧ c ∉ connectedComponentIn (medialAxis P \ {x.val}) r := by
    simp only [child,dif_pos x.property]; rfl
  have hdata (x : medialAxis P) := H x (threshold x (Q x)) (Real.pi/4) (hpos x (Q x)) (by positivity) (by linarith [Real.pi_pos])
  have hsub (x : medialAxis P) : child x.val ⊆ candidates x := fun c hc => ((hmem x c).mp hc).1
  have hfinite (x : medialAxis P) := (hdata x).1.subset (hsub x)
  have hanti (x : medialAxis P) : RootFacingMedialAntichain P x.val (child x.val) :=
    fun c hc d hd hne => (hdata x).2.1 c (hsub x hc) d (hsub x hd) hne
  have hstep (x : medialAxis P) {c : Plane} (hc : c ∈ child x.val) : OutwardMedialStep P r x.val c := by
    obtain ⟨⟨w,_,rfl⟩,hside⟩ := (hmem x _).mp hc
    exact ⟨w.property,hside⟩
  refine ⟨Q,child,hQ,?_,finite_antichain_medialStopLevel hp hr child (fun x hx =>
    ⟨hfinite ⟨x,hx⟩,hanti ⟨x,hx⟩,fun _ hc => hstep ⟨x,hx⟩ hc⟩)⟩
  intro x
  refine ⟨hfinite x,hanti x,fun c hc => ⟨hstep x hc,(hdata x).2.2.1 c (hsub x hc),hsub x hc⟩,?_⟩
  intro z hz q hhit
  obtain ⟨c,hc,hB,hpath⟩ := (hdata x).2.2.2.2 z hhit
  refine ⟨c,(hmem x _).mpr ⟨hc,?_⟩,hpath⟩
  intro hc'
  have he := connectedComponentIn_eq (show c ∈ connectedComponentIn (medialAxis P \ {x.val}) z.val from hB)
  have he' := connectedComponentIn_eq hc'
  exact hz.2 ((he.trans he'.symm) ▸ mem_connectedComponentIn z.property)

/-- The same stopping threshold at every center. -/
theorem JordanPolygon.exists_outward_stop_recursion {P : Set Plane} (hp : JordanPolygon P)
    {r : Plane} (hr : r ∈ medialAxis P) (hproper : P ≠ univ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Q : (x : medialAxis P) → ↥(medialBranches P x.val) → Plane) (child : Plane → Set Plane),
      (∀ (x : medialAxis P) (B), IsBranchStopPole P x.val B.val (Q x B)) ∧
      (∀ x : medialAxis P, (child x.val).Finite ∧ RootFacingMedialAntichain P x.val (child x.val) ∧
        (∀ c ∈ child x.val, OutwardMedialStep P r x.val c ∧ ContactChordStep P κ 96 x.val c ∧
          c ∈ Subtype.val '' rootStopGeneration hp x.property hproper (Q x) κ) ∧
        ∀ z : ↥(medialAxis P \ {x.val}), OutwardMedialStep P r x.val z.val →
          let q := Complex.orthonormalBasisOneI.repr.symm (Q x (medialBranchOf z))
          κ ≤ rootFarArcSineMax hp x.property hproper q z →
          ∃ c ∈ child x.val, MedialFirstHitPath hp x.property hproper q κ z.val c) ∧
      (∀ n, (medialStopLevel child r n).Finite ∧ medialStopLevel child r n ⊆ medialAxis P ∧
        RootFacingMedialAntichain P r (medialStopLevel child r n)) :=
  hp.exists_outward_stop_recursion_with hr hproper (fun _ _ => κ) (fun _ _ => hκ)

/-- Fix one directed cut family per center, regardless of the number of walks
visiting it. On any antichain among the selected centers the interiors of all
these fixed curves are pairwise disjoint. -/
theorem JordanPolygon.exists_common_directed_cut_choice {P : Set Plane} (hp : JordanPolygon P)
    {r : Plane} (hr : r ∈ medialAxis P) (hproper : P ≠ univ) {α : ℝ}
    (hα : 0 < α) (hαπ : α < Real.pi/2) :
    ∃ F : ↥(medialAxis P \ {r}) → Set Curve,
      (∀ c, IsDirectedMedialStopFamily hp c.property.1
        ⟨hr,fun he => c.property.2 he.symm⟩ hproper α (F c)) ∧
      ∀ S : Set ↥(medialAxis P \ {r}), RootFacingMedialAntichain P r (Subtype.val '' S) →
        (⋃ c ∈ S, F c).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) := by
  classical
  choose F hF using fun c : ↥(medialAxis P \ {r}) => exists_directed_medialStopFamily hp c.property.1
    (show r ∈ medialAxis P \ {c.val} from ⟨hr,Ne.symm c.property.2⟩) hproper hα hαπ
  refine ⟨F,hF,?_⟩
  intro S hS γ hγ η hη hne
  obtain ⟨x,hx,hγ⟩ := mem_iUnion₂.mp hγ
  obtain ⟨y,hy,hη⟩ := mem_iUnion₂.mp hη
  by_cases h : x = y
  · subst y
    exact (hF x).1.2.2.2 hγ hη hne
  have hxy : x.val ≠ y.val := fun he => h (Subtype.ext he)
  have hx' := mem_image_of_mem (Subtype.val : ↥(medialAxis P \ {r}) → Plane) hx
  have hy' := mem_image_of_mem (Subtype.val : ↥(medialAxis P \ {r}) → Plane) hy
  exact disjoint_cuts_of_directed_medialStopFamilies hp hr x.property y.property hproper hxy
    (hS _ hx' _ hy' hxy) (hS _ hy' _ hx' hxy.symm) (hF x) (hF y) γ hγ η hη

end
end Mo510489
