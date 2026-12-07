import Mo510489.BishopRootedWalkStop
import Mo510489.BishopCoherentStops

/-! # Selecting a generation of stops on the branches of a medial root -/

namespace Mo510489

open Set Metric Filter SimpleGraph
open scoped Topology NNReal
open OMA.S_mo_510489 (Plane Curve)

noncomputable section

/-- The outgoing components at an arbitrary medial center. -/
def medialBranches (P : Set Plane) (x : Plane) : Set (Set Plane) :=
  range (fun z : ↥(medialAxis P \ {x}) => connectedComponentIn (medialAxis P \ {x}) z.val)

/-- After inserting the root as a graph vertex, the punctured axis has only
finitely many components. Each open edge lies entirely in one component. -/
theorem JordanPolygon.finite_medialBranches {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) : (medialBranches P x).Finite := by
  classical
  obtain ⟨E,_,hm,hsel,_,_⟩ := hp.exists_medialAxis_tree_with_quadratic {x}
  have hV := hsel x (by simp) hx
  let A := medialAxis P \ {x}
  let m (j : E.Edge) := E.curve j ((E.left j + E.right j)/2)
  have hmid (j : E.Edge) : m j ∈ E.openArc j := mem_image_of_mem _
    ⟨by linarith [E.left_lt_right j],by linarith [E.left_lt_right j]⟩
  have harc (j : E.Edge) : E.openArc j ⊆ A := by
    intro z hz
    refine ⟨hm.symm ▸ Or.inr (mem_iUnion.mpr ⟨j,hz⟩),?_⟩
    intro he
    exact disjoint_left.mp (E.interior_disjoint_vertices j) hz (show z ∈ E.vertices from he ▸ hV)
  let hv (v : E.Vertex) := connectedComponentIn A v.val
  let he (j : E.Edge) := connectedComponentIn A (m j)
  have := E.finite_edge
  apply ((finite_range hv).union (finite_range he)).subset
  rintro _ ⟨z,rfl⟩
  have hzm := (congrArg (fun S : Set Plane => z.val ∈ S) hm).mp z.property.1
  rcases hzm with hz | hz
  · exact Or.inl ⟨⟨z.val,hz.1⟩,rfl⟩
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact Or.inr ⟨j,connectedComponentIn_eq ((isPreconnected_Ioo.image _ (E.continuous_curve j).continuousOn)
      |>.subset_connectedComponentIn (hmid j) (harc j) hj)⟩

/-- A simple medial path to an endpoint meets a specified stopping center
while the angular value remains below threshold on its strict prefix. -/
def MedialFirstHitPath {P : Set Plane} (hp : JordanPolygon P) {x : Plane}
    (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (q : ℂ) (κ : ℝ) (z c : Plane) : Prop :=
  ∃ (n : ℕ) (g : Curve) (t : ℝ), 0 < n ∧ t ∈ Ioc 0 (n:ℝ) ∧
    g 0 = x ∧ g n = z ∧ g t = c ∧ ContinuousOn g (Icc 0 (n:ℝ)) ∧
    MapsTo g (Icc 0 (n:ℝ)) (medialAxis P) ∧ InjOn g (Icc 0 (n:ℝ)) ∧
    ∀ s ∈ Ico 0 t, parametrizedRootFarArcSineMax hp hx hproper q g s < κ

/-- A pole on the root circle within the polygon which stays outside the
closed support disks of every center in the specified branch. -/
def IsBranchStopPole (P : Set Plane) (x : Plane) (B : Set Plane) (q : Plane) : Prop :=
  q ∈ sphere x (clearance P x) ∩ P ∧
    ∀ z : ↥(medialAxis P \ {x}), z.val ∈ B → q ∉ closedBall z.val (clearance P z.val)

/-- One normalization for the entire branch. A path to every superlevel
point actually meets an intrinsic first center, starting at the root. -/
theorem JordanPolygon.exists_centers_hitting_branch_superlevels {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) {B : Set Plane}
    (hB : B ∈ medialBranches P x) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ a ∈ medialContacts P x, ∃ b ∈ medialContacts P x, a ≠ b ∧
      ∃ q, IsBranchStopPole P x B q ∧
        (∀ z : ↥(medialAxis P \ {x}), z.val ∈ B →
          rootFarArcSineMax hp hx hproper (e q) z * dist a b ≤ 96 * dist x z.val) ∧
        ∀ κ > 0, ∀ z : ↥(medialAxis P \ {x}), z.val ∈ B →
          κ ≤ rootFarArcSineMax hp hx hproper (e q) z →
          ∃ c : ↥(medialAxis P \ {x}), c.val ∈ B ∧
            c ∈ medialFirstAngleCenters hp hx hproper (e q) κ x ∧
            MedialFirstHitPath hp hx hproper (e q) κ z.val c.val := by
  intro e
  obtain ⟨y,hy⟩ := hB
  change connectedComponentIn (medialAxis P \ {x}) y.val = B at hy
  obtain ⟨a,ha,b,hb,hab,q,hq,hbound,H⟩ := hp.exists_rooted_first_stop_rule hx hproper y
  refine ⟨a,ha,b,hb,hab,q,⟨hq,fun z hz => (hbound z (hy.symm ▸ hz)).1⟩,fun z hz => (hbound z (hy.symm ▸ hz)).2,?_⟩
  intro κ hκ z hz hhigh
  obtain ⟨n,hn,g,K,h₀,hN,hm,hK,hi,hpieces⟩ :=
    hp.exists_simple_quadratic_medial_path hx z.property.1 (Ne.symm z.property.2)
  let M := parametrizedRootFarArcSineMax hp hx hproper (e q) g
  have hh : g n ∈ connectedComponentIn (medialAxis P \ {x}) y.val := by rw [hN,hy]; exact hz
  have H' := H n g K hn h₀ hh hm hK hi hpieces κ (Real.pi/4) hκ (by positivity) (by linarith [Real.pi_pos])
  have hN' : κ ≤ M n := by simpa [M,parametrizedRootFarArcSineMax,hN,z.property] using hhigh
  rcases H' with hlow | ⟨t,ht,he,hbefore,_,w,hw,_⟩
  · exact False.elim ((hlow n ⟨by positivity,le_rfl⟩).not_ge hN')
  have hwM : g t ∈ medialAxis P \ {x} := hw ▸ w.property
  have htI : Icc 0 t ⊆ Icc 0 (n:ℝ) := Icc_subset_Icc le_rfl ht.2
  have hmem := mem_medialFirstAngleCenters_on_rooted_path hp hx hproper (e q) κ ht.1.le
    (hK.continuousOn.mono htI) h₀ (hm.mono_left htI) hwM he hbefore
  have hBsub {r : ℝ} (hr : r ∈ Icc t (n:ℝ)) : g r ∈ medialAxis P \ {x} := by
    have hr' : r ∈ Icc 0 (n:ℝ) := ⟨ht.1.le.trans hr.1,hr.2⟩
    exact ⟨hm hr',fun hh => (ht.1.trans_le hr.1).ne' (hi hr' ⟨le_rfl,by positivity⟩ (hh.trans h₀.symm))⟩
  have hBend : g n ∈ B := hN ▸ hz
  have hwB : g t ∈ B := by
    rw [show B = connectedComponentIn (medialAxis P \ {x}) (g n) from hy.symm.trans (connectedComponentIn_eq (hy.symm ▸ hBend))]
    apply (isPreconnected_Icc.image g (hK.continuousOn.mono (Icc_subset_Icc ht.1.le le_rfl)))
      |>.subset_connectedComponentIn (mem_image_of_mem _ (show (n:ℝ) ∈ Icc t (n:ℝ) from ⟨ht.2,le_rfl⟩))
        (fun _ ⟨u,hu,heq⟩ => heq ▸ hBsub hu) (mem_image_of_mem _ ⟨le_rfl,ht.2⟩)
  exact ⟨⟨g t,hwM⟩,hwB,hmem,n,g,t,hn,ht,h₀,hN,rfl,hK.continuousOn,hm,hi,hbefore⟩

end
end Mo510489
