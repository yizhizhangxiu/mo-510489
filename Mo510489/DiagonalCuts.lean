import Mo510489.LimitFamilies

/-!
# Diagonal extraction of cut lists

Single-level extraction is the compactness input. A diagonal subsequence keeps
every resulting list and does not require consistent numbering across levels.
-/

namespace Mo510489

open Set Filter Metric
open scoped Topology
open OMA.S_mo_510489

/-- Eventual enumeration of the cuts meeting one compact level, with valid
uniform limits for every enumerated curve. -/
structure ConvergentCutLevel (U K : Set Plane) (C : ℕ → Set Curve) where
  count : ℕ
  approx : Fin count → ℕ → Curve
  limit : Fin count → Curve
  valid : ∀ i, IsCrosscut U (limit i)
  convergence : ∀ i, TendstoUniformlyOn (approx i) (limit i) atTop interval
  members : ∀ᶠ n in atTop, ∀ i, approx i n ∈ C n
  complete : ∀ᶠ n in atTop, cutsMeeting K (C n) ⊆ range (fun i => approx i n)

private theorem extract_finite_cut_sequences {U : Set Plane} {m : ℕ}
    (F : Fin m → ℕ → Curve)
    (extract : ∀ (i : Fin m) (ns : ℕ → ℕ), StrictMono ns →
      ∃ (sub : ℕ → ℕ) (γ : Curve), StrictMono sub ∧ IsCrosscut U γ ∧
        TendstoUniformlyOn (F i ∘ ns ∘ sub) γ atTop interval) :
    ∃ (d : ℕ → ℕ) (Γ : Fin m → Curve), StrictMono d ∧
      ∀ i, IsCrosscut U (Γ i) ∧ TendstoUniformlyOn (F i ∘ d) (Γ i) atTop interval := by
  induction m with
  | zero => exact ⟨id, Fin.elim0, strictMono_id, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨ns, Γ, hns, hΓ⟩ := ih (fun i => F i.succ) (fun i => extract i.succ)
    obtain ⟨sub, γ, hsub, hγ, hlim⟩ := extract 0 ns hns
    refine ⟨ns ∘ sub, Fin.cases γ Γ, hns.comp hsub, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨hγ, hlim⟩
    · exact ⟨(hΓ j).1, cut_uniform_after_tendsto (hΓ j).2 hsub.tendsto_atTop⟩

/-- Local capacity and compactness of individual cuts suffice to extract one
finite list. First make its cardinality constant, then extract each entry. -/
theorem exists_convergentCutLevel_of_singleCut_compactness {U K : Set Plane}
    {C : ℕ → Set Curve}
    (hcount : ∃ N : ℕ, ∀ᶠ n in atTop, (cutsMeeting K (C n)).Finite ∧
      Nat.card (cutsMeeting K (C n)) ≤ N)
    (single : ∀ (ns : ℕ → ℕ), StrictMono ns → ∀ f : ℕ → Curve,
      (∀ n, f n ∈ cutsMeeting K (C (ns n))) →
      ∃ (sub : ℕ → ℕ) (γ : Curve), StrictMono sub ∧ IsCrosscut U γ ∧
        TendstoUniformlyOn (f ∘ sub) γ atTop interval)
    (ns : ℕ → ℕ) (hns : StrictMono ns) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ Nonempty (ConvergentCutLevel U K (C ∘ ns ∘ sub)) := by
  classical
  obtain ⟨N, hN⟩ := hcount
  have he : ∀ᶠ n in atTop, ∃ k : Fin (N + 1),
      (cutsMeeting K (C (ns n))).Finite ∧ Nat.card (cutsMeeting K (C (ns n))) = k.val :=
    (hns.tendsto_atTop.eventually hN).mono (fun _ ⟨hfin, hcard⟩ =>
      ⟨⟨_, Nat.lt_succ_of_le hcard⟩, hfin, rfl⟩)
  obtain ⟨k, hk⟩ := frequently_exists.mp he.frequently
  obtain ⟨fix, hfix, hfixed⟩ := extraction_of_frequently_atTop hk
  let hit (n : ℕ) := cutsMeeting K (C (ns (fix n)))
  let enumerate (n : ℕ) : Fin k.val ≃ hit n := by
    letI : Finite (hit n) := (hfixed n).1
    letI : Fintype (hit n) := Fintype.ofFinite _
    exact (Fintype.equivFinOfCardEq
      (by rw [← Nat.card_eq_fintype_card]; exact (hfixed n).2)).symm
  let F (i : Fin k.val) (n : ℕ) : Curve := (enumerate n i).val
  have hsingle (i : Fin k.val) (ss : ℕ → ℕ) (hss : StrictMono ss) :
      ∃ (sub : ℕ → ℕ) (γ : Curve), StrictMono sub ∧ IsCrosscut U γ ∧
        TendstoUniformlyOn (F i ∘ ss ∘ sub) γ atTop interval :=
    single (ns ∘ fix ∘ ss) (hns.comp (hfix.comp hss)) (F i ∘ ss)
      (fun n => (enumerate (ss n) i).property)
  obtain ⟨d, Γ, hd, hΓ⟩ := extract_finite_cut_sequences F hsingle
  refine ⟨fix ∘ d, hfix.comp hd, ⟨{
    count := k.val
    approx := fun i n => F i (d n)
    limit := Γ
    valid := fun i => (hΓ i).1
    convergence := fun i => (hΓ i).2
    members := Eventually.of_forall (fun n i => (enumerate (d n) i).property.1)
    complete := Eventually.of_forall (fun n γ hγ => ?_) }⟩⟩
  obtain ⟨i, hi⟩ := (enumerate (d n)).surjective ⟨γ, hγ⟩
  exact ⟨i, congrArg Subtype.val hi⟩

/-- Starting from any subsequence, if each individual level admits a further
subsequence with convergent lists, all levels can be handled simultaneously. -/
theorem exists_convergentCutLists_of_level_extraction {U : Set Plane}
    {C : ℕ → Set Curve} (K : ℕ → Set Plane) (hK : ∀ z ∈ U, ∃ j, K j ∈ 𝓝 z)
    (extract : ∀ (j : ℕ) (ns : ℕ → ℕ), StrictMono ns →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        Nonempty (ConvergentCutLevel U (K j) (C ∘ ns ∘ sub))) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ Nonempty (ConvergentCutLists U (C ∘ d)) := by
  classical
  choose sub hsub data using extract
  let Seq := {ns : ℕ → ℕ // StrictMono ns}
  let row : ℕ → Seq := Nat.rec ⟨id, strictMono_id⟩
    (fun j a => ⟨a.val ∘ sub j a.val a.property, a.property.comp (hsub j a.val a.property)⟩)
  let next (j : ℕ) := sub j (row j).val (row j).property
  have next_mono (j : ℕ) : StrictMono (next j) := hsub j (row j).val (row j).property
  have row_step (j n : ℕ) : (row (j + 1)).val n = (row j).val (next j n) := rfl
  let d (n : ℕ) := (row (n + 1)).val n
  have hd : StrictMono d := strictMono_nat_of_lt_succ fun n => by
    change (row (n + 1)).val n < (row (n + 1 + 1)).val (n + 1)
    rw [row_step]
    exact (row (n + 1)).property ((Nat.lt_succ_self n).trans_le ((next_mono (n + 1)).id_le (n + 1)))
  have factor {i j : ℕ} (hij : i ≤ j) (n : ℕ) :
      ∃ m, n ≤ m ∧ (row j).val n = (row i).val m := by
    induction hij generalizing n with
    | refl => exact ⟨n, le_rfl, rfl⟩
    | @step j hij ih =>
      obtain ⟨m, hm, he⟩ := ih (next j n)
      exact ⟨m, ((next_mono j).id_le n).trans hm, (row_step j n).trans he⟩
  let back (j n : ℕ) : ℕ := if h : j ≤ n then
    Classical.choose (factor (Nat.succ_le_succ h) n) else 0
  have back_spec (j n : ℕ) (h : j ≤ n) :
      n ≤ back j n ∧ d n = (row (j + 1)).val (back j n) := by
    dsimp only [back]
    rw [dif_pos h]
    exact Classical.choose_spec (factor (Nat.succ_le_succ h) n)
  have back_tendsto (j : ℕ) : Tendsto (back j) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop j, eventually_ge_atTop b] with n hj hb
    exact hb.trans (back_spec j n hj).1
  let level (j : ℕ) : ConvergentCutLevel U (K j) (C ∘ (row (j + 1)).val) :=
    (data j (row j).val (row j).property).some
  refine ⟨d, hd, ⟨{
    region := K
    neighborhood := hK
    count := fun j => (level j).count
    approx := fun j i n => (level j).approx i (back j n)
    limit := fun j => (level j).limit
    valid := fun j => (level j).valid
    convergence := fun j i => Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      (back_tendsto j).eventually
        (Metric.tendstoUniformlyOn_iff.mp ((level j).convergence i) ε hε)
    members := ?_
    complete := ?_ }⟩⟩
  · intro j
    filter_upwards [eventually_ge_atTop j, (back_tendsto j).eventually (level j).members]
      with n hj hm
    intro i
    change (level j).approx i (back j n) ∈ C (d n)
    rw [(back_spec j n hj).2]
    exact hm i
  · intro j
    filter_upwards [eventually_ge_atTop j, (back_tendsto j).eventually (level j).complete]
      with n hj hc
    change cutsMeeting (K j) (C (d n)) ⊆ range (fun i => (level j).approx i (back j n))
    rw [(back_spec j n hj).2]
    exact hc

/-- Local compactness of the parametrized cuts at each level of an exhaustion. -/
def SingleCutCompactness (U : Set Plane) (P : ℕ → Set Plane) (C : ℕ → Set Curve) : Prop :=
  ∀ (j : ℕ) (ns : ℕ → ℕ), StrictMono ns → ∀ f : ℕ → Curve,
    (∀ n, f n ∈ cutsMeeting (closure (P j)) (C (ns n))) →
    ∃ (sub : ℕ → ℕ) (γ : Curve), StrictMono sub ∧ IsCrosscut U γ ∧
      TendstoUniformlyOn (f ∘ sub) γ atTop interval

/-- Given a nested open exhaustion, uniform quantitative cut estimates and
geometric compactness of individual cuts suffice for the entire limit proof. -/
theorem decomposes_of_singleCut_compactness {U : Set Plane} {P : ℕ → Set Plane}
    {C : ℕ → Set Curve} {A : NNReal} {b : ℝ}
    (hA : 0 < A) (hb : 0 < b) (hU : IsOpen U) (hP : ∀ n, IsOpen (P n))
    (hcompact : ∀ n, IsCompact (closure (P n)))
    (hnested : ∀ n, closure (P n) ⊆ P (n + 1)) (hUnion : (⋃ n, P n) = U)
    (hsep : ∀ n, CutSeparation (P n) (C n) b)
    (hpath : ∀ n x y, (∃ γ : Curve, IsPath (remainder (P n) (C n)) x y γ) →
      UniformPath (remainder (P n) (C n)) A x y)
    (single : SingleCutCompactness U P C) :
    Decomposes U (A : ℝ) := by
  have hmono : Monotone P := monotone_nat_of_le_succ fun n => subset_closure.trans (hnested n)
  have hsub (n : ℕ) : P n ⊆ U := hUnion ▸ subset_iUnion P n
  have hcover : U ⊆ ⋃ n, P n := hUnion.ge
  have hn (z : Plane) (hz : z ∈ U) : ∃ j, closure (P j) ∈ 𝓝 z := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hz)
    exact ⟨j, mem_of_superset ((hP j).mem_nhds hj) subset_closure⟩
  have hextract (j : ℕ) := exists_convergentCutLevel_of_singleCut_compactness
    (eventually_finite_cutsMeeting hb hU (hcompact j) ((hnested j).trans (hsub (j + 1)))
      hP hmono hcover hsep) (single j)
  obtain ⟨d, hd, ⟨L⟩⟩ := exists_convergentCutLists_of_level_extraction
    (fun j => closure (P j)) hn hextract
  have hdcover : U ⊆ ⋃ n, P (d n) := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hz)
    exact mem_iUnion.mpr ⟨j, hmono (hd.id_le j) hj⟩
  exact L.decomposes hb hA hU (fun n => hP (d n)) (hmono.comp hd.monotone)
    hdcover (fun n => hsub (d n)) (fun n => hsep (d n)) (fun n => hpath (d n))

/-- The remaining geometric inputs imply the exact registered proposition. -/
theorem crosscutDecomposition_of_polygon_inputs
    (enclosure : ∀ U : Set Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U →
      ComplementMeetsOpenHalfPlanes U → JordanEnclosure U)
    (bishop : BishopPolygonInput)
    (arcCompactness : ∀ (U : Set Plane) (P : ℕ → Set Plane) (C : ℕ → Set Curve)
      (M κ : ℝ), IsOpen U → ComplementMeetsOpenHalfPlanes U → 0 < M → 0 < κ →
      (∀ n, IsOpen (P n) ∧ IsCompact (closure (P n))) →
      (∀ n, closure (P n) ⊆ P (n + 1)) → (⋃ n, P n) = U →
      (∀ n, ∀ γ ∈ C n, IsCrosscut (P n) γ ∧ BishopSupportedCut (P n) γ M κ) →
      SingleCutCompactness U P C) :
    CrosscutDecomposition := by
  obtain ⟨A, b, M, κ, hA, hb, hM, hκ, finiteBishop⟩ := bishop
  apply crosscutDecomposition_of_halfPlane_restriction (A : ℝ) (by exact_mod_cast hA)
  intro U hU hs hhalf
  obtain ⟨P, hP, hnext, hUnion⟩ :=
    exists_nested_jordan_polygons_of_enclosure hU hs (enclosure U hU hs hhalf)
  choose C hcut hsep hpath using fun n => finiteBishop (P n) (hP n).1
  have hpoc (n : ℕ) := (hP n).2
  exact decomposes_of_singleCut_compactness (zero_lt_one.trans_le hA) hb hU
    (fun n => (hpoc n).1) (fun n => (hpoc n).2) hnext hUnion hsep hpath
    (arcCompactness U P C M κ hU hhalf hM hκ hpoc hnext hUnion hcut)

end Mo510489
