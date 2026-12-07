import Mo510489.BishopRegularRoot
import Mo510489.BishopStoppingFamily

/-! # A locally finite stopping tree whose division points have two contacts -/

namespace Mo510489

open Set Metric
open OMA.S_mo_510489 (Plane Curve)

noncomputable section

private theorem exists_regular_level {P : Set Plane} (hp : JordanPolygon P) (x : medialAxis P)
    (hproper : P ≠ univ) (Q : ↥(medialBranches P x.val) → Plane) {lo hi : ℝ} (hh : lo < hi) :
    ∃ t ∈ Ioo lo hi, ∀ z ∈ rootStopGeneration hp x.property hproper Q t,
      ∃ a b : Plane, a ≠ b ∧ medialContacts P z.val = {a,b} := by
  classical
  let bad := (Subtype.val : ↥(medialAxis P \ {x.val}) → Plane) ⁻¹'
    {z ∈ medialAxis P | ¬ ∃ a b : Plane, a ≠ b ∧ medialContacts P z = {a,b}}
  have hb : bad.Finite := (hp.finite_multiple_contact_centers hproper).preimage Subtype.val_injective.injOn
  let value (z : ↥(medialAxis P \ {x.val})) := rootFarArcSineMax hp x.property hproper
    (Complex.orthonormalBasisOneI.repr.symm (Q (medialBranchOf z))) z
  have hf := hb.image value
  obtain ⟨t,ht,ha⟩ := (Ioo_infinite hh).exists_notMem_finset hf.toFinset
  refine ⟨t,ht,?_⟩
  intro z hz
  by_contra hnot
  exact ha (hf.mem_toFinset.mpr ⟨z,⟨z.property.1,hnot⟩,hz.1⟩)

/-- All data refer to a single actual recursion, including the exact local
threshold and normalization, both contact endpoints, and the physical
normalized cut families. The root disk also has precisely two contacts. -/
structure RegularMedialStoppingTree {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) (lo hi α : ℝ) where
  root : medialAxis P
  root_pair : ∃ a b : Plane, a ≠ b ∧ medialContacts P root.val = {a,b}
  pole : (x : medialAxis P) → ↥(medialBranches P x.val) → Plane
  pole_spec : ∀ x B, IsBranchStopPole P x.val B.val (pole x B)
  threshold : medialAxis P → ℝ
  threshold_bounds : ∀ x, threshold x ∈ Ioo lo hi
  child : Plane → Set Plane
  child_spec : ∀ x : medialAxis P, (child x.val).Finite ∧
    (∀ c ∈ child x.val, OutwardMedialStep P root.val x.val c ∧ ContactChordStep P lo 96 x.val c ∧
      (∃ a b : Plane, a ≠ b ∧ medialContacts P c = {a,b}) ∧
      c ∈ Subtype.val '' rootStopGeneration hp x.property hproper (pole x) (threshold x)) ∧
    ∀ z : ↥(medialAxis P \ {x.val}), OutwardMedialStep P root.val x.val z.val →
      let q := Complex.orthonormalBasisOneI.repr.symm (pole x (medialBranchOf z))
      threshold x ≤ rootFarArcSineMax hp x.property hproper q z →
      ∃ c ∈ child x.val, MedialFirstHitPath hp x.property hproper q (threshold x) z.val c
  level_spec : ∀ n, (medialStopLevel child root.val n).Finite ∧ medialStopLevel child root.val n ⊆ medialAxis P ∧
    RootFacingMedialAntichain P root.val (medialStopLevel child root.val n)
  finite_above : ∀ d > 0, ((⋃ n, medialStopLevel child root.val n) ∩ {z | d ≤ clearance P z}).Finite
  cuts : ↥(medialAxis P \ {root.val}) → Set Curve
  cuts_spec : ∀ c, IsDirectedMedialStopFamily hp c.property.1
    ⟨root.property,fun he => c.property.2 he.symm⟩ hproper α (cuts c)
  antichain_disjoint : ∀ S : Set ↥(medialAxis P \ {root.val}),
    RootFacingMedialAntichain P root.val (Subtype.val '' S) →
    (⋃ c ∈ S, cuts c).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η))
  locally_finite : LocallyFinite (fun γ : ↥(⋃ c ∈ activeStopCenters P child root.val, cuts c) =>
    (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val)

theorem JordanPolygon.exists_regular_stopping_tree {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {lo hi α : ℝ} (hlo : 0 < lo) (hh : lo < hi)
    (hα : 0 < α) (hαπ : α < Real.pi/2) : Nonempty (RegularMedialStoppingTree hp hproper lo hi α) := by
  classical
  obtain ⟨r,hr,hrpair⟩ := hp.exists_two_contact_root hproper
  choose t ht hregular using fun (x : medialAxis P) Q => exists_regular_level hp x hproper Q hh
  obtain ⟨Q,child,hQ,hchild,hlevel⟩ := hp.exists_outward_stop_recursion_with hr hproper t
    (fun x q => hlo.trans (ht x q).1)
  have hs (x : medialAxis P) (c : Plane) (hc : c ∈ child x.val) := (hchild x).2.2.1 c hc
  have hchord (x : medialAxis P) (c : Plane) (hc : c ∈ child x.val) : ContactChordStep P lo 96 x.val c := by
    obtain ⟨a,ha,b,hb,hab,h⟩ := (hs x c hc).2.1
    exact ⟨a,ha,b,hb,hab,(mul_le_mul_of_nonneg_right (ht x (Q x)).1.le dist_nonneg).trans h⟩
  have hprev n y (hy : y ∈ medialStopLevel child r (n+1)) : ∃ c ∈ medialStopLevel child r n,
      c ≠ y ∧ y ∉ connectedComponentIn (medialAxis P \ {c}) r ∧ ContactChordStep P lo 96 c y := by
    obtain ⟨c,hc,hcy⟩ := mem_iUnion₂.mp hy
    let x : medialAxis P := ⟨c,(hlevel n).2.1 hc⟩
    have hout := (hs x y hcy).1
    exact ⟨c,hc,Ne.symm hout.1.2,hout.2,hchord x y hcy⟩
  obtain ⟨cuts,hcuts,hanti⟩ := hp.exists_common_directed_cut_choice hr hproper hα hαπ
  have haxis n := (hlevel n).2.1
  have hlev n := (hlevel n).2.2
  have hloc := hp.locallyFinite_recursive_level_centers hproper hr _ haxis hlev hlo hprev
  refine ⟨⟨⟨r,hr⟩,hrpair,Q,hQ,fun x => t x (Q x),fun x => ht x (Q x),child,?_,hlevel,
    fun _ hd => hp.finite_level_centers_above_clearance hr _ haxis hlev hlo hprev hd,
    cuts,hcuts,hanti,locallyFinite_activeStopCuts hp hproper hr child cuts hcuts hloc⟩⟩
  intro x
  refine ⟨(hchild x).1,?_,(hchild x).2.2.2⟩
  intro c hc
  obtain ⟨hout,_,hgen⟩ := hs x c hc
  obtain ⟨z,hz,he⟩ := hgen
  exact ⟨hout,hchord x c hc,he ▸ hregular x (Q x) z hz,⟨z,hz,he⟩⟩


/-- A two-contact center has only one bounded gap in any permitted pole
coordinate, hence the directed family contains precisely one real crosscut. -/
theorem IsDirectedMedialStopFamily.unique_of_two_contacts {P : Set Plane} {hp : JordanPolygon P}
    {x r a b : Plane} {hx : x ∈ medialAxis P} {hr : r ∈ medialAxis P \ {x}}
    {hproper : P ≠ univ} {α : ℝ} {F : Set Curve}
    (h : IsDirectedMedialStopFamily hp hx hr hproper α F) (hpair : medialContacts P x = {a,b}) :
    ∃! γ : Curve, γ ∈ F := by
  obtain ⟨hbase,q,_,f,rfl,_⟩ := h
  obtain ⟨γ,hγ⟩ := hbase.2.1
  refine ⟨γ,hγ,?_⟩
  rintro η ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := hγ
  apply Eq.trans _ hj
  apply congrArg f
  apply Subtype.ext
  have gapEq (p : boundedContactGaps (diskPoleCoordinate x q '' medialContacts P x)) :
      p.val = (min (diskPoleCoordinate x q a) (diskPoleCoordinate x q b),
        max (diskPoleCoordinate x q a) (diskPoleCoordinate x q b)) := by
    obtain ⟨hp₁,hp₂,hlt,_⟩ := p.property
    simp only [hpair,image_insert_eq,image_singleton,mem_insert_iff,mem_singleton_iff] at hp₁ hp₂
    rcases hp₁ with h₁|h₁ <;> rcases hp₂ with h₂|h₂ <;> rw [h₁,h₂] at hlt
    · exact (lt_irrefl _ hlt).elim
    · exact Prod.ext (h₁.trans (min_eq_left hlt.le).symm) (h₂.trans (max_eq_right hlt.le).symm)
    · exact Prod.ext (h₁.trans (min_eq_right hlt.le).symm) (h₂.trans (max_eq_left hlt.le).symm)
    · exact (lt_irrefl _ hlt).elim
  exact (gapEq i).trans (gapEq j).symm

/-- Every positive-depth center contributes exactly one normalized crosscut. -/
theorem RegularMedialStoppingTree.unique_cut_at_active {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    {c : ↥(medialAxis P \ {T.root.val})} (hc : c ∈ activeStopCenters P T.child T.root.val) :
    ∃! γ : Curve, γ ∈ T.cuts c := by
  obtain ⟨n,hn⟩ := hc
  obtain ⟨p,hp₀,hchild⟩ := mem_iUnion₂.mp hn
  obtain ⟨a,b,_,he⟩ := ((T.child_spec ⟨p,(T.level_spec n).2.1 hp₀⟩).2.1 c.val hchild).2.2.1
  exact (T.cuts_spec c).unique_of_two_contacts he


end
end Mo510489
