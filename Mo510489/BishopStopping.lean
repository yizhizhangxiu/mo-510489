import Mo510489.BishopMobius

/-! # First angle threshold on a continuous arc -/

namespace Mo510489

open Set

/-- A continuous angle that starts below the threshold and reaches it has
a first hitting time. At that time the angle and its running maximum both
equal the threshold. -/
theorem exists_first_angle_threshold {g : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (ha : g a < ε) (hb : ε ≤ g b) :
    ∃ t ∈ Ioc a b, g t = ε ∧ (∀ s ∈ Ico a t, g s < ε) ∧
      IsGreatest (g '' Icc a t) ε := by
  let F := Icc a b ∩ g ⁻¹' ({ε} : Set ℝ)
  have hF : IsCompact F := isCompact_Icc.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hab hg ⟨ha.le, hb⟩
  obtain ⟨t, ht, hmin⟩ := hF.exists_isMinOn ⟨s, hs, he⟩ continuous_id.continuousOn
  have ht' : g t = ε := ht.2
  have hat : a < t := lt_of_le_of_ne ht.1.1 (fun he' => ha.ne (he'.symm ▸ ht'))
  have hbefore (s : ℝ) (hs' : s ∈ Ico a t) : g s < ε := by
    by_contra! h
    obtain ⟨w, hw, hwε⟩ := intermediate_value_Icc hs'.1
      (hg.mono (Icc_subset_Icc le_rfl (hs'.2.le.trans ht.1.2))) ⟨ha.le, h⟩
    have hFw : w ∈ F := ⟨⟨hw.1, (hw.2.trans hs'.2.le).trans ht.1.2⟩, hwε⟩
    exact (hw.2.trans_lt hs'.2).not_ge (hmin hFw)
  refine ⟨t, ⟨hat, ht.1.2⟩, ht', hbefore, ⟨⟨t, ⟨hat.le, le_rfl⟩, ht'⟩, ?_⟩⟩
  rintro _ ⟨s, hs', rfl⟩
  rcases lt_or_eq_of_le hs'.2 with h | rfl
  · exact (hbefore s ⟨hs'.1, h⟩).le
  · exact ht'.le

/-- With a fixed normalization, Bishop's angle threshold can be reached
on any subarc carrying continuous points and nonzero tangents off the pole. -/
theorem exists_first_bishopTangentSine_threshold {x q : ℂ} (hq : q ≠ x)
    {z v : ℝ → ℂ} {a b κ : ℝ} (hab : a ≤ b)
    (hz : ContinuousOn z (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hne : ∀ s ∈ Icc a b, z s ≠ q ∧ v s ≠ 0)
    (ha : bishopTangentSine x q (z a) (v a) < κ) (hb : κ ≤ bishopTangentSine x q (z b) (v b)) :
    ∃ t ∈ Ioc a b, bishopTangentSine x q (z t) (v t) = κ ∧
      (∀ s ∈ Ico a t, bishopTangentSine x q (z s) (v s) < κ) ∧
      IsGreatest ((fun s => bishopTangentSine x q (z s) (v s)) '' Icc a t) κ := by
  have hdata : ContinuousOn (fun s => (x, q, z s, v s)) (Icc a b) :=
    continuousOn_const.prodMk (continuousOn_const.prodMk (hz.prodMk hv))
  have hc := continuousOn_bishopTangentSine.comp hdata (fun s hs => ⟨hq, hne s hs⟩)
  exact exists_first_angle_threshold hab hc ha hb

end Mo510489
