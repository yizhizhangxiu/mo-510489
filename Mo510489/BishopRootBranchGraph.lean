import Mo510489.BishopRootBranchBoundary
import Mo510489.BishopCapGraphAssembly

/-! Root branch graph assembly. Candidate, not kernel checked here. -/
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

theorem RegularMedialStoppingTree.rootBranch_frontier_incident₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {z₀ : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z₀.property α σ) {w : Plane}
    (hw : w ∈ frontier (T.rootBranchShell₁₀ hα hαπ L)) :
    w ∈ frontier P ∨ w ∈ cutInterior σ ∨ ∃ y : T.RootBranchChild₁₀ z₀, w ∈ cutUnion (T.cuts y.val) := by
  let U := L.toOpenCutSide hα hαπ
  let B (y : T.RootBranchChild₁₀ z₀) := T.rootBranchChildNode₁₀ hα hαπ y
  let V (y : T.RootBranchChild₁₀ z₀) := (B y).chart.toOpenCutSide hα hαπ
  have hcl : w ∈ closure (U.shell₅ V) := frontier_subset_closure hw
  have hsub : U.shell₅ V ⊆ P := fun v hv => (show v ∈ P \ cutInterior σ from U.partition ▸ Or.inl hv.1).1
  have hwclP := closure_mono hsub hcl
  by_cases hP : w ∈ frontier P
  · exact Or.inl hP
  have hwP : w ∈ P := by
    by_contra hn
    exact hP (by rw [frontier,hp.1.interior_eq]; exact ⟨hwclP,hn⟩)
  by_cases hA : w ∈ cutInterior σ
  · exact Or.inr (Or.inl hA)
  by_cases hB : ∃ y : T.RootBranchChild₁₀ z₀, w ∈ cutInterior (B y).σ
  · obtain ⟨y,hy⟩ := hB
    exact Or.inr (Or.inr ⟨y,mem_iUnion₂.mpr ⟨(B y).σ,(B y).σmem,hy⟩⟩)
  have hmem := U.closure_shell_mem₇ V hcl hwP hA (fun i h => hB ⟨i,h⟩)
  have hno : w ∉ T.rootBranchShell₁₀ hα hαπ L := by
    rw [frontier,(T.rootBranch_shell_regular₁₀ hα hαπ L).1.interior_eq] at hw
    exact hw.2
  exact (hno hmem).elim

/-- Physical closure points lift from the chart, and every ordinary lower
boundary point admits the actual forward cone. -/
theorem RegularMedialStoppingTree.rootBranch_chart_forward₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {z₀ : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z₀.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z₀))
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ)) :
    let J := signedSupportChart T.root.val L.pole
    let Q := J '' T.rootBranchShell₁₀ hα hαπ L
    ∃ E : Set ℂ, E.Finite ∧ ForwardInterior₈ K Q (J '' cutInterior σ)ᶜ E := by
  intro J Q
  obtain ⟨hQ,hcl,_,_⟩ := T.rootBranch_chart_regular_bounded₁₀ hα hαπ L
  obtain ⟨E,hE,hfor⟩ := T.rootBranch_polygon_forward₁₀ hlo hhi hα hαπ L hL
  refine ⟨J '' E,hE.image J,?_⟩
  intro v hv hvtop hvE d hd
  have hvcl : v ∈ J '' closure (T.rootBranchShell₁₀ hα hαπ L) := hcl ▸ frontier_subset_closure hv
  obtain ⟨w,hw,he⟩ := hvcl
  have hwQ : w ∉ T.rootBranchShell₁₀ hα hαπ L := by
    intro h
    have hmem : v ∈ Q := ⟨w,h,he⟩
    exact (fun hq => hv.2 (hQ.interior_eq ▸ hq)) hmem
  have hwF : w ∈ frontier (T.rootBranchShell₁₀ hα hαπ L) := by
    rw [frontier,(T.rootBranch_shell_regular₁₀ hα hαπ L).1.interior_eq]; exact ⟨hw,hwQ⟩
  rcases T.rootBranch_frontier_incident₁₀ hα hαπ L hwF with h|h|⟨y,hy⟩
  · have hwE : w ∉ E := fun h => hvE ⟨w,h,he⟩
    have hd' : |d.re| < d.im := by
      have hk : (1:ℝ) ≤ K := by exact_mod_cast hK₁
      exact (show |d.re| ≤ (K:ℝ)*|d.re| by simpa using mul_le_mul_of_nonneg_right hk (abs_nonneg d.re)).trans_lt hd
    obtain ⟨δ,hδ,hmem⟩ := hfor w hw h hwE d hd'
    exact ⟨δ,hδ,fun t ht => he ▸ hmem t ht⟩
  · exact (hvtop ⟨w,h,he⟩).elim
  · obtain ⟨δ,hδ,hstep⟩ := T.rootBranch_shell_child_forward₁₀ hlo hhi hα hαπ hgap hsmall L hL y K hK₂ hw hy d hd
    exact ⟨δ,hδ,fun t ht => he ▸ hstep t ht⟩

theorem RegularMedialStoppingTree.rootBranch_chart_range₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {z₀ : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z₀.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z₀))
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ)) :
    let J := signedSupportChart T.root.val L.pole
    J '' T.rootBranchShell₁₀ hα hαπ L ⊆ {z : ℂ | z.re ∈ Ioo L.a L.b ∧
      z.im < actualCapHeight₉ L.a L.b α z.re} := by
  intro J
  obtain ⟨hQ,_,_,hb⟩ := T.rootBranch_chart_regular_bounded₁₀ hα hαπ L
  obtain ⟨E,hE,hlocal⟩ := T.rootBranch_chart_forward₁₀ hlo hhi hα hαπ hgap hsmall L hL K hK₁ hK₂
  have hG : ∀ z ∈ J '' cutInterior σ, z.re ∈ Ioo L.a L.b ∧
      z.im = actualCapHeight₉ L.a L.b α z.re := by
    exact L.cut_on_cap_graph₉ hα hαπ
  exact forward_ceiling_range₉ hQ hb hE (continuous_actualCapHeight₉ L.a L.b α) hG hlocal


theorem RegularMedialStoppingTree.rootBranch_graph_open₁₀
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {z₀ : ↥(medialAxis P \ {T.root.val})} {σ : Curve}
    (L : SignedGapChart₂ hp hproper T.root.property z₀.property α σ)
    (hL : L.pole = T.pole T.root (medialBranchOf z₀))
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ)) :
    let J := signedSupportChart T.root.val L.pole
    let Q := J '' T.rootBranchShell₁₀ hα hαπ L
    let a := L.a
    let b := L.b
    ∃ f : ℝ → ℝ, LipschitzOnWith K f (Ioo a b) ∧
      Q = {z : ℂ | z.re ∈ Ioo a b ∧ f z.re < z.im ∧ z.im < actualCapHeight₉ a b α z.re} ∧
      (∀ z ∈ Q, -(K:ℝ)*(z.re-a) ≤ z.im ∧ -(K:ℝ)*(b-z.re) ≤ z.im) := by
  intro J Q a b
  let H := actualCapHeight₉ a b α
  let C := {z : ℂ | z.re ∈ Ioo a b ∧ z.im < H z.re}
  obtain ⟨hQ,_,hreg,hbd⟩ := T.rootBranch_chart_regular_bounded₁₀ hα hαπ L
  obtain ⟨E,hE,hlocal⟩ := T.rootBranch_chart_forward₁₀ hlo hhi hα hαπ hgap hsmall L hL K hK₁ hK₂
  have hsub : Q ⊆ C := T.rootBranch_chart_range₁₀ hlo hhi hα hαπ hgap hsmall L hL K hK₁ hK₂
  have hH := continuous_actualCapHeight₉ a b α
  have hC : IsOpen C := (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im (hH.comp Complex.continuous_re))
  have hconv : Convex ℝ C := actualCap_hypograph_convex₉ L.ab hα hαπ
  have hG : ∀ z ∈ J '' cutInterior σ, z.re ∈ Ioo a b ∧ z.im = H z.re := by
    exact L.cut_on_cap_graph₉ hα hαπ
  have hnonneg : ∀ z ∈ J '' cutInterior σ, 0 ≤ z.im := by
    rintro z ⟨w,hw,rfl⟩
    exact (chart_ball_im₂ L.pole_mem.1 ((L.cut_zero hα hαπ).1 hw)).le
  have hlocC : ForwardInterior₈ K Q C E := by
    intro w hw hwC hwE d hd
    apply hlocal w hw _ hwE d hd
    intro h
    have hv : w.im < H w.re := hwC.2
    rw [← (hG w h).2] at hv
    exact lt_irrefl _ hv
  have hab : a < b := L.ab
  let D := b-a
  have hD : 0 < D := sub_pos.mpr hab
  have hne : ∀ u ∈ Ioo a b, ∃ v : ℝ, (⟨u,v⟩:ℂ) ∈ Q := by
    intro u hu
    let s := (u-a)/D
    have hs : s ∈ Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr hu.1) hD,
      (div_lt_iff₀ hD).mpr (by dsimp [D]; linarith [hu.2])⟩
    let l := circularCapHeight (capAngleParameter₅ (α-η)) s
    let h := circularCapHeight (capAngleParameter₅ α) s
    obtain ⟨hq,hwidth⟩ := fixed_cap_width₅ hη hηα hαπ
    have hlt : l < h := by
      have hh := hwidth s ⟨hs.1.le,hs.2.le⟩
      have ht : 0 < tentWidth s := lt_min hs.1 (sub_pos.mpr hs.2)
      exact sub_pos.mp ((mul_pos hq ht).trans_le hh)
    let v := (l+h)/2
    obtain ⟨w,hw,he⟩ := T.rootBranch_two_cap_band₁₀ hlo hhi hα hαπ hgap hη hηlo hηα L hL s hs v
      (by dsimp [v]; linarith) (by dsimp [v]; linarith)
    have hre : a+D*s=u := by dsimp [s]; field_simp [hD.ne'] <;> ring
    refine ⟨D*v,w,hw,?_⟩
    change J w = ⟨u,D*v⟩
    change J w = ⟨a+D*s,D*v⟩ at he
    rwa [hre] at he
  obtain ⟨M,hM⟩ := hbd.exists_norm_le
  have hbounded : ∀ u ∈ Ioo a b, BddBelow {v : ℝ | (⟨u,v⟩:ℂ) ∈ Q} := by
    intro u hu
    refine ⟨-M,fun v hv => ?_⟩
    have hh : |v| ≤ M := (Complex.abs_im_le_norm (⟨u,v⟩:ℂ)).trans (hM _ hv)
    exact (abs_le.mp hh).1
  obtain ⟨f,hf,he⟩ := graph_of_steep_cones_interval₉ K H hQ (fun _ hz => hsub hz) hne hbounded
    (fun z hz w hw hwH hd => steep_cone_subset_forward₈ hQ hreg hC hconv hsub hE hlocC hz ⟨hw,hwH⟩ hd)
  exact ⟨f,hf,he,forward_tip_lower_bounds₉ hQ hreg (fun _ hz => (hsub hz).1) hnonneg hE hlocal⟩

end
end Mo510489
