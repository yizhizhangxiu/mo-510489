import Mo510489.BishopContactStopDistance
import Mo510489.BishopStopCuts

/-! # One normalization for every first stop on an outgoing medial branch -/

namespace Mo510489

open Set Metric Filter
open scoped Topology NNReal
open OMA.S_mo_510489 (Plane)

noncomputable section

/-- The pole and the two root contacts are chosen once for the outgoing
branch. A traversal starting sufficiently near the root and ending above
threshold then produces actual cuts at the first hit. Its Euclidean distance
from the root is measured against the chord of these same two contacts. -/
theorem JordanPolygon.exists_first_stop_rule_on_branch {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (y : ↥(medialAxis P \ {x})) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let B := connectedComponentIn (medialAxis P \ {x}) y.val
    ∃ a ∈ medialContacts P x, ∃ b ∈ medialContacts P x, a ≠ b ∧
      ∃ q ∈ sphere x (clearance P x) ∩ P,
      (∀ z : ↥(medialAxis P \ {x}), z.val ∈ B →
        q ∉ closedBall z.val (clearance P z.val) ∧
        rootFarArcSineMax hp hx hproper (e q) z * dist a b ≤ 96 * dist x z.val) ∧
      ∀ (T : Set ↥(medialAxis P \ {x})) (p : ℝ → T) (v : ℕ → ℝ) (n : ℕ),
        (∀ z : T, z.val.val ∈ B) → Monotone v →
        ∀ K : ℝ≥0, LipschitzOnWith K p (Icc (v 0) (v n)) →
        (∀ i < n, ∃ f : ℝ → Plane, HasQuadraticParam f ∧ Function.Injective f ∧
          Continuous f ∧ (∀ t ∈ Icc (v i) (v (i+1)), (p t).val.val = f t) ∧
          ∀ t ∈ Ioc (v i) (v (i+1)), ∀ᶠ s in 𝓝[Ioo (v i) t] t,
            (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) x) →
        ∀ κ α : ℝ, 0 < α → α < Real.pi / 2 →
        let M u := rootFarArcSineMax hp hx hproper (e q) (p u).val
        96 * dist x (p (v 0)).val.val < κ * dist a b → κ ≤ M (v n) →
        ∃ t ∈ Ioc (v 0) (v n), M t = κ ∧ (∀ s ∈ Ico (v 0) t, M s < κ) ∧
          IsGreatest (M '' Icc (v 0) t) κ ∧ κ * dist a b ≤ 96 * dist x (p t).val.val ∧
          (κ - M (v 0)) * rootFarArcScale hp hx hproper q (p (v 0)).val ≤
            128 * (3 + 2 * Real.pi) * K * (t-v 0) ∧
          HasNonrootStopCuts hp (p t).val.property.1
            (show x ∈ medialAxis P \ {(p t).val.val} from ⟨hx,Ne.symm (p t).val.property.2⟩) hproper α := by
  intro e B
  obtain ⟨m,_,δ,_,_,⟨a,ha,hea⟩,⟨b,hb,heb⟩,hne,q,hq,_,_,_,hbound⟩ :=
    hp.exists_branch_pole_with_contact_chord_bound hx hproper y
  have hab : a ≠ b := fun h => hne (hea.symm.trans ((congrArg e h).trans heb))
  have hdist := e.isometry.dist_eq a b
  rw [hea,heb] at hdist
  rw [hdist] at hbound
  refine ⟨a,ha,b,hb,hab,q,hq,hbound,?_⟩
  intro T p v n hB hv K hK hpieces κ α hα hαπ M hsmall hlarge
  have hqne : q ≠ x := dist_pos.mp ((clearance_pos hp.1 hproper hx.1).trans_eq (mem_sphere.mp hq.1).symm)
  have hsafe (z : T) : q ∉ rootMedialFarArc hp hx hproper z.val :=
    fun h => (hbound z.val (hB z)).1 (sphere_subset_closedBall h.1)
  have hstart : M (v 0) < κ := lt_of_mul_lt_mul_right
    (((hbound _ (hB (p (v 0)))).2).trans_lt hsmall) dist_nonneg
  obtain ⟨t,ht,he,hbefore,hm,hcost,hcut⟩ := first_angle_crossing_with_stopCuts
    hp hx hproper T p v n hv hK hpieces q hqne hsafe hα hαπ hstart hlarge
  exact ⟨t,ht,he,hbefore,hm,he ▸ (hbound _ (hB (p t))).2,hcost,hcut⟩

end

end Mo510489
