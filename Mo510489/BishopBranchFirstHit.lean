import Mo510489.BishopBranchStopRule

/-! # First stopping anywhere along an outgoing branch traversal -/

namespace Mo510489

open Set Metric Filter
open scoped Topology NNReal
open OMA.S_mo_510489 (Plane)

noncomputable section

/-- Keep the original pieces up to the first breakpoint at or beyond the requested
endpoint. Only the final retained piece may be shortened. -/
theorem exists_oriented_quadratic_prefix {P : Set Plane} {x : Plane}
    {T : Set ↥(medialAxis P \ {x})} (p : ℝ → T) (v : ℕ → ℝ) (n : ℕ) (hv : Monotone v)
    (hpieces : ∀ i < n, ∃ f : ℝ → Plane, HasQuadraticParam f ∧ Function.Injective f ∧
      Continuous f ∧ (∀ t ∈ Icc (v i) (v (i+1)), (p t).val.val = f t) ∧
      ∀ t ∈ Ioc (v i) (v (i+1)), ∀ᶠ s in 𝓝[Ioo (v i) t] t,
        (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) x)
    {u : ℝ} (hu : u ∈ Icc (v 0) (v n)) :
    ∃ k ≤ n, ∃ w : ℕ → ℝ, Monotone w ∧ w 0 = v 0 ∧ w k = u ∧
      ∀ i < k, ∃ f : ℝ → Plane, HasQuadraticParam f ∧ Function.Injective f ∧
        Continuous f ∧ (∀ t ∈ Icc (w i) (w (i+1)), (p t).val.val = f t) ∧
        ∀ t ∈ Ioc (w i) (w (i+1)), ∀ᶠ s in 𝓝[Ioo (w i) t] t,
          (p s).val.val ∈ connectedComponentIn (medialAxis P \ {(p t).val.val}) x := by
  classical
  have hcross : ∃ k, u ≤ v k := ⟨n, hu.2⟩
  let k := Nat.find hcross
  let w i := min (v i) u
  have hk : k ≤ n := Nat.find_min' hcross hu.2
  refine ⟨k, hk, w, fun i j hij => min_le_min_right u (hv hij), min_eq_left hu.1,
    min_eq_right (Nat.find_spec hcross), ?_⟩
  intro i hi
  have hleft : w i = v i := min_eq_left (le_of_not_ge (Nat.find_min hcross hi))
  obtain ⟨f, hf, hinj, hc, he, hd⟩ := hpieces i (hi.trans_le hk)
  refine ⟨f, hf, hinj, hc, ?_, ?_⟩
  · intro t ht
    exact he t ⟨hleft ▸ ht.1, ht.2.trans (min_le_left _ _)⟩
  · intro t ht
    rw [hleft] at ht ⊢
    exact hd t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩

/-- One pole works for every traversal in the branch. The second alternative also
detects a first crossing when the angle has fallen again at the final endpoint. -/
theorem JordanPolygon.exists_first_hit_or_below_on_branch {P : Set Plane} (hp : JordanPolygon P)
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
        96 * dist x (p (v 0)).val.val < κ * dist a b →
          (∀ s ∈ Icc (v 0) (v n), M s < κ) ∨
          ∃ t ∈ Ioc (v 0) (v n), M t = κ ∧ (∀ s ∈ Ico (v 0) t, M s < κ) ∧
            (∀ s ∈ Icc (v 0) (v n), κ ≤ M s → t ≤ s) ∧
            IsGreatest (M '' Icc (v 0) t) κ ∧ κ * dist a b ≤ 96 * dist x (p t).val.val ∧
            (κ - M (v 0)) * rootFarArcScale hp hx hproper q (p (v 0)).val ≤
              128 * (3 + 2 * Real.pi) * K * (t-v 0) ∧
            HasNonrootStopCuts hp (p t).val.property.1
              (show x ∈ medialAxis P \ {(p t).val.val} from ⟨hx,Ne.symm (p t).val.property.2⟩) hproper α := by
  classical
  intro e B
  obtain ⟨a, ha, b, hb, hab, q, hq, hbound, hstop⟩ := hp.exists_first_stop_rule_on_branch hx hproper y
  refine ⟨a, ha, b, hb, hab, q, hq, hbound, ?_⟩
  intro T p v n hB hv K hK hpieces κ α hα hαπ M hsmall
  by_cases h : ∀ s ∈ Icc (v 0) (v n), M s < κ
  · exact Or.inl h
  push Not at h
  obtain ⟨u, hu, hlarge⟩ := h
  obtain ⟨k, _, w, hw, hw₀, hwk, hprefix⟩ := exists_oriented_quadratic_prefix p v n hv hpieces hu
  have hK' : LipschitzOnWith K p (Icc (w 0) (w k)) := by
    rw [hw₀, hwk]
    exact hK.mono (Icc_subset_Icc_right hu.2)
  have hh := hstop T p w k hB hw K hK' hprefix κ α hα hαπ
  dsimp only at hh
  rw [hw₀, hwk] at hh
  obtain ⟨t, ht, he, hbefore, hmax, hdist, hcost, hcut⟩ := hh hsmall hlarge
  refine Or.inr ⟨t, ⟨ht.1, ht.2.trans hu.2⟩, he, hbefore, ?_, hmax, hdist, hcost, hcut⟩
  intro s hs hsκ
  exact le_of_not_gt fun hst => (hbefore s ⟨hs.1, hst⟩).not_ge hsκ

end

end Mo510489
