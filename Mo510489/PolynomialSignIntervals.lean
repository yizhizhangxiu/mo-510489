import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Algebra.Polynomial

/-!
# Finite sign intervals on a polynomial parameter

A finite family of real polynomial tests is constant in sign between
the roots of its nonzero members. Each cell is an open convex interval
specified by the roots lying to its left.
-/

namespace Mo510489

open Set Polynomial

noncomputable section

/-- The finite set of roots of the nonzero test polynomials. -/
def polynomialCuts (tests : Finset (Polynomial ℝ)) : Finset ℝ := by
  classical
  exact tests.biUnion fun p => p.roots.toFinset

/-- An open interval specified by the roots lying strictly to its left. -/
def signInterval (cuts left : Finset ℝ) : Set ℝ := by
  classical
  exact ⋂ r : cuts, if r.val ∈ left then Ioi r.val else Iio r.val

theorem isOpen_signInterval (cuts left : Finset ℝ) : IsOpen (signInterval cuts left) := by
  classical
  unfold signInterval
  exact isOpen_iInter_of_finite (fun r => by split_ifs <;> first | exact isOpen_Ioi | exact isOpen_Iio)

theorem convex_signInterval (cuts left : Finset ℝ) : Convex ℝ (signInterval cuts left) := by
  classical
  unfold signInterval
  exact convex_iInter (fun r => by split_ifs <;> first | exact convex_Ioi _ | exact convex_Iio _)

theorem notMem_cuts_of_mem_signInterval {cuts left : Finset ℝ} {t : ℝ}
    (ht : t ∈ signInterval cuts left) : t ∉ cuts := by
  classical
  intro hmem
  have h := mem_iInter.mp ht ⟨t, hmem⟩
  change t ∈ (if t ∈ left then Ioi t else Iio t) at h
  split_ifs at h <;> exact (lt_irrefl t) h

theorem exists_signInterval_of_notMem_cuts {cuts : Finset ℝ} {t : ℝ} (ht : t ∉ cuts) :
    ∃ left ∈ cuts.powerset, t ∈ signInterval cuts left := by
  classical
  let left := cuts.filter (fun r => r < t)
  refine ⟨left, Finset.mem_powerset.mpr (Finset.filter_subset _ _), mem_iInter.mpr ?_⟩
  intro r
  by_cases hr : r.val < t
  · rw [if_pos (Finset.mem_filter.mpr ⟨r.property, hr⟩)]
    exact hr
  · have hn : r.val ∉ left := fun h => hr (Finset.mem_filter.mp h).2
    rw [if_neg hn]
    exact lt_of_le_of_ne (le_of_not_gt hr) (fun h => ht (h.symm ▸ r.property))

theorem polynomial_sign_eq_on_interval_of_subset {tests : Finset (Polynomial ℝ)} {cuts left : Finset ℝ}
    (hcuts : polynomialCuts tests ⊆ cuts)
    {p : Polynomial ℝ} (hp : p ∈ tests) {s t : ℝ}
    (hs : s ∈ signInterval cuts left) (ht : t ∈ signInterval cuts left) :
    (p.eval s = 0 ↔ p.eval t = 0) ∧ (p.eval s ≤ 0 ↔ p.eval t ≤ 0) := by
  classical
  by_cases hzero : p = 0
  · simp [hzero]
  let I := signInterval cuts left
  have hnonzero (z : ℝ) (hz : z ∈ I) : p.eval z ≠ 0 := by
    intro h
    apply notMem_cuts_of_mem_signInterval hz
    apply hcuts
    apply Finset.mem_biUnion.mpr
    exact ⟨p, hp, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hzero).mpr h)⟩
  have sign_le (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hle : p.eval a ≤ 0) : p.eval b ≤ 0 := by
    by_contra! hpos
    have hI : IsPreconnected I := (convex_signInterval _ _).isPreconnected
    obtain ⟨z, hz, hval⟩ := hI.intermediate_value ha hb p.continuousOn ⟨hle, hpos.le⟩
    exact hnonzero z hz hval
  exact ⟨iff_of_false (hnonzero s hs) (hnonzero t ht), ⟨sign_le s t hs ht, sign_le t s ht hs⟩⟩

theorem polynomial_sign_eq_on_interval {tests : Finset (Polynomial ℝ)} {left : Finset ℝ}
    {p : Polynomial ℝ} (hp : p ∈ tests) {s t : ℝ}
    (hs : s ∈ signInterval (polynomialCuts tests) left)
    (ht : t ∈ signInterval (polynomialCuts tests) left) :
    (p.eval s = 0 ↔ p.eval t = 0) ∧ (p.eval s ≤ 0 ↔ p.eval t ≤ 0) :=
  polynomial_sign_eq_on_interval_of_subset (fun _ h => h) hp hs ht

theorem disjoint_signInterval {cuts a b : Finset ℝ} (ha : a ⊆ cuts) (hb : b ⊆ cuts)
    (hne : a ≠ b) : Disjoint (signInterval cuts a) (signInterval cuts b) := by
  classical
  apply Set.disjoint_left.mpr
  intro t ht ht'
  apply hne
  ext r
  have side {left : Finset ℝ} (h : t ∈ signInterval cuts left) (hr : r ∈ cuts) :
      r ∈ left ↔ r < t := by
    have hh := mem_iInter.mp h ⟨r, hr⟩
    change t ∈ (if r ∈ left then Ioi r else Iio r) at hh
    by_cases hrl : r ∈ left
    · rw [if_pos hrl] at hh
      exact ⟨fun _ => hh, fun _ => hrl⟩
    · rw [if_neg hrl] at hh
      exact iff_of_false hrl (not_lt_of_gt hh)
  by_cases hr : r ∈ cuts
  · exact (side ht hr).trans (side ht' hr).symm
  · exact iff_of_false (fun h => hr (ha h)) (fun h => hr (hb h))

/-- A nonempty bounded cell is an open interval with both endpoints
among the cut parameters. -/
theorem exists_Ioo_eq_signInterval {cuts left : Finset ℝ} (hleft : left ⊆ cuts)
    (hne : (signInterval cuts left).Nonempty) (hb : Bornology.IsBounded (signInterval cuts left)) :
    ∃ a ∈ cuts, ∃ b ∈ cuts, a < b ∧ signInterval cuts left = Ioo a b := by
  classical
  obtain ⟨x, hx⟩ := hne
  have hl : left.Nonempty := by
    by_contra h
    obtain ⟨L, hL⟩ := hb.bddBelow
    let y := min x (L - 1)
    have hy : y ∈ signInterval cuts left := by
      apply mem_iInter.mpr
      intro r
      have hr : r.val ∉ left := fun hm => h ⟨r.val, hm⟩
      have hxr := mem_iInter.mp hx r
      rw [if_neg hr] at hxr ⊢
      change x < r.val at hxr
      exact (min_le_left _ _).trans_lt hxr
    have := hL hy
    have h' : y ≤ L - 1 := min_le_right _ _
    linarith
  have hr : (cuts \ left).Nonempty := by
    by_contra h
    obtain ⟨R, hR⟩ := hb.bddAbove
    let y := max x (R + 1)
    have hy : y ∈ signInterval cuts left := by
      apply mem_iInter.mpr
      intro r
      have hr' : r.val ∈ left := by
        by_contra hm
        exact h ⟨r.val, Finset.mem_sdiff.mpr ⟨r.property, hm⟩⟩
      have hxr := mem_iInter.mp hx r
      rw [if_pos hr'] at hxr ⊢
      change r.val < x at hxr
      exact hxr.trans_le (le_max_left _ _)
    have := hR hy
    have h' : R + 1 ≤ y := le_max_right _ _
    linarith
  let a := left.max' hl
  let b := (cuts \ left).min' hr
  have ha' : a ∈ left := left.max'_mem hl
  have hb' : b ∈ cuts \ left := (cuts \ left).min'_mem hr
  have ha := hleft ha'
  have hbcut := (Finset.mem_sdiff.mp hb').1
  have heq : signInterval cuts left = Ioo a b := by
    ext t
    constructor
    · intro ht
      have hta := mem_iInter.mp ht ⟨a, ha⟩
      have htb := mem_iInter.mp ht ⟨b, hbcut⟩
      change t ∈ (if a ∈ left then Ioi a else Iio a) at hta
      change t ∈ (if b ∈ left then Ioi b else Iio b) at htb
      rw [if_pos ha'] at hta
      rw [if_neg (Finset.mem_sdiff.mp hb').2] at htb
      exact ⟨hta, htb⟩
    · intro ht
      apply mem_iInter.mpr
      intro r
      by_cases h : r.val ∈ left
      · rw [if_pos h]
        exact (left.le_max' _ h).trans_lt ht.1
      · rw [if_neg h]
        exact ht.2.trans_le ((cuts \ left).min'_le _ (Finset.mem_sdiff.mpr ⟨r.property, h⟩))
  have hx' : x ∈ Ioo a b := heq ▸ hx
  exact ⟨a, ha, b, hbcut, hx'.1.trans hx'.2, heq⟩
/-- A set whose membership is constant on each sign interval consists of
some of those open intervals and a finite set of cut points. -/
theorem exists_signInterval_partition {S : Set ℝ} (cuts : Finset ℝ)
    (hconst : ∀ left ∈ cuts.powerset, ∀ s ∈ signInterval cuts left,
      ∀ t ∈ signInterval cuts left, s ∈ S ↔ t ∈ S) :
    ∃ points : Finset ℝ, ∃ cells : Finset (Finset ℝ), points ⊆ cuts ∧ cells ⊆ cuts.powerset ∧
      S = (points : Set ℝ) ∪ ⋃ left ∈ cells, signInterval cuts left := by
  classical
  let points := cuts.filter (fun t => t ∈ S)
  let cells := cuts.powerset.filter (fun left => (signInterval cuts left ∩ S).Nonempty)
  refine ⟨points, cells, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_⟩
  ext t
  constructor
  · intro ht
    by_cases h : t ∈ cuts
    · exact Or.inl (Finset.mem_filter.mpr ⟨h, ht⟩)
    · obtain ⟨left, hleft, hcell⟩ := exists_signInterval_of_notMem_cuts h
      exact Or.inr (mem_iUnion.mpr ⟨left, mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨hleft, t, hcell, ht⟩, hcell⟩⟩)
  · rintro (h | h)
    · exact (Finset.mem_filter.mp h).2
    · obtain ⟨left, hleft⟩ := mem_iUnion.mp h
      obtain ⟨hcell, ht⟩ := mem_iUnion.mp hleft
      obtain ⟨hc, s, hs, hsS⟩ := Finset.mem_filter.mp hcell
      exact (hconst left hc s hs t ht).mp hsS

end

end Mo510489
