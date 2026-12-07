import Mo510489.BishopCapGraphAssembly

/-! Normalize the actual open graph, prove closed-tip Lipschitz control,
then prepare the existing circular crescent chart interface.
R9 repair candidate; the revised proof still needs local compilation. -/
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000
private noncomputable abbrev e₉ := Complex.orthonormalBasisOneI.repr

variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}

/-- Actual positive-shell graph in normalized coordinates, including
both tips and the fixed comparison cap. No extra boundary hypotheses. -/
theorem RegularMedialStoppingTree.actual_shell_normalized_graph₉
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val)
    (K : ℝ≥0) (hK₁ : 1 ≤ K) (hK₂ : 1/Real.cos (2*α) ≤ (K:ℝ))
    (hK₃ : (2*capAngleParameter₅ α)⁻¹ ≤ (K:ℝ)) :
    let A := T.activeSignedNode₃ hα hαπ hx
    let J := signedSupportChart x.val A.chart.pole
    let Q := J '' T.shell₅ hα hαπ hx
    let a := A.chart.a
    let b := A.chart.b
    let c := capAngleParameter₅ α
    let d := capAngleParameter₅ (α-η)
    ∃ f : ℝ → ℝ, LipschitzOnWith K f interval ∧ f 0=0 ∧ f 1=0 ∧
      (∀ u ∈ interval, f u ≤ circularCapHeight d u) ∧
      ∀ u v : ℝ, (⟨a+(b-a)*u,(b-a)*v⟩:ℂ) ∈ Q ↔
        u ∈ Ioo (0:ℝ) 1 ∧ f u < v ∧ v < circularCapHeight c u := by
  classical
  intro A J Q a b c d
  obtain ⟨g,hg,hgraph,hbounds⟩ := T.actual_shell_graph_open₉ hlo hhi hα hαπ hgap hsmall hη hηlo hηα hx K hK₁ hK₂
  let D := b-a
  have hD : 0 < D := sub_pos.mpr A.chart.ab
  let f (u : ℝ) := if u ∈ Ioo (0:ℝ) 1 then g (a+D*u)/D else 0
  have hf0 : f 0=0 := by simp [f]
  have hf1 : f 1=0 := by simp [f]
  have f_eq (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : f u = g (a+D*u)/D := by
    dsimp only [f]
    rw [if_pos hu]
  have hc : 0 < c := capAngleParameter_pos₅ hα hαπ
  have hd : 0 < d := capAngleParameter_pos₅ (by linarith) (by linarith)
  have hbase (u : ℝ) : a+D*u ∈ Ioo a b ↔ u ∈ Ioo (0:ℝ) 1 := by
    constructor
    · intro hu
      have h₁ : D*0 < D*u := by linarith [hu.1]
      have h₂ : D*u < D*1 := by dsimp [D] at *; linarith [hu.2]
      exact ⟨(mul_lt_mul_iff_of_pos_left hD).mp h₁,(mul_lt_mul_iff_of_pos_left hD).mp h₂⟩
    · intro hu
      have h₁ := mul_lt_mul_of_pos_left hu.1 hD
      have h₂ := mul_lt_mul_of_pos_left hu.2 hD
      exact ⟨by linarith,by dsimp [D] at *; linarith⟩
  have hH (u : ℝ) : actualCapHeight₉ a b α (a+D*u) = D*circularCapHeight c u := by
    change D*circularCapHeight c ((a+D*u-a)/D) = _
    have hh : (a+D*u-a)/D = u := by field_simp [hD.ne'] <;> ring
    rw [hh]
  have heq (u v : ℝ) : (⟨a+D*u,D*v⟩:ℂ) ∈ Q ↔
      u ∈ Ioo (0:ℝ) 1 ∧ f u < v ∧ v < circularCapHeight c u := by
    change Q = {z : ℂ | z.re ∈ Ioo a b ∧ g z.re < z.im ∧ z.im < actualCapHeight₉ a b α z.re} at hgraph
    rw [hgraph]
    change (a+D*u ∈ Ioo a b ∧ g (a+D*u) < D*v ∧ D*v < actualCapHeight₉ a b α (a+D*u)) ↔ _
    rw [hbase,hH]
    constructor
    · rintro ⟨hu,hlo',hhi'⟩
      refine ⟨hu,?_,(mul_lt_mul_iff_of_pos_left hD).mp hhi'⟩
      have hfu := f_eq u hu
      rw [hfu]
      exact (div_lt_iff₀ hD).mpr (by simpa only [mul_comm v D] using hlo')
    · rintro ⟨hu,hlo',hhi'⟩
      have hh := f_eq u hu
      rw [hh] at hlo'
      exact ⟨hu,by simpa [mul_comm] using (div_lt_iff₀ hD).mp hlo',mul_lt_mul_of_pos_left hhi' hD⟩
  have hwidth (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : circularCapHeight d u < circularCapHeight c u := by
    obtain ⟨hq,hq'⟩ := fixed_cap_width₅ hη hηα hαπ
    have h := hq' u ⟨hu.1.le,hu.2.le⟩
    exact sub_pos.mp ((mul_pos hq (lt_min hu.1 (sub_pos.mpr hu.2))).trans_le h)
  have hupper (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : f u ≤ circularCapHeight d u := by
    by_contra! hn
    let v := (circularCapHeight d u+min (f u) (circularCapHeight c u))/2
    have hm : circularCapHeight d u < min (f u) (circularCapHeight c u) := lt_min hn (hwidth u hu)
    have hv₁ : circularCapHeight d u < v := by dsimp [v]; linarith
    have hv₂ : v < min (f u) (circularCapHeight c u) := by dsimp [v]; linarith
    obtain ⟨w,hw,he⟩ := T.two_cap_band_in_shell₅ hlo hhi hα hαπ hgap hη hηlo hηα hx u hu v hv₁ (hv₂.trans_le (min_le_right ..))
    have hmem : (⟨a+D*u,D*v⟩:ℂ) ∈ Q := ⟨w,hw,he⟩
    exact (hv₂.trans_le (min_le_left ..)).not_gt ((heq u v).mp hmem).2.1
  have hnon (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : 0 ≤ circularCapHeight c u := capHeight_nonneg₅ hc ⟨hu.1.le,hu.2.le⟩
  have hlow (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : -(K:ℝ)*u ≤ f u ∧ -(K:ℝ)*(1-u) ≤ f u := by
    have htest (l : ℝ) (hl : l=u ∨ l=1-u) (hlpos : 0 < l) : -(K:ℝ)*l ≤ f u := by
      by_contra! hn
      let v := (f u-(K:ℝ)*l)/2
      have hv₁ : f u < v := by dsimp [v]; linarith
      have hv₂ : v < -(K:ℝ)*l := by dsimp [v]; linarith
      have hvH : v < circularCapHeight c u := by
        have h1 := (neg_nonpos.mpr (mul_nonneg K.coe_nonneg hlpos.le)).trans (hnon u hu)
        nlinarith [hv₂, h1]
      have hh := hbounds (⟨a+D*u,D*v⟩:ℂ) ((heq u v).mpr ⟨hu,hv₁,hvH⟩)
      -- Scale the strict inequality BEFORE substituting the endpoint length.
      -- The two sides now contain precisely the same real monomial.
      have hvD : D*v < -(K:ℝ)*(D*l) := calc
        D*v < D*(-(K:ℝ)*l) := mul_lt_mul_of_pos_left hv₂ hD
        _ = -(K:ℝ)*(D*l) := by ring
      rcases hl with hlu|hlu
      · have hh₁ : -(K:ℝ)*(a+D*u-a) ≤ D*v := hh.1
        have hs : a+D*u-a = D*u := by ring
        rw [hs] at hh₁
        rw [hlu] at hvD
        exact (not_lt_of_ge hh₁) hvD
      · have hh₂ : -(K:ℝ)*(b-(a+D*u)) ≤ D*v := hh.2
        have hiden : b-(a+D*u)=D*(1-u) := by dsimp [D]; ring
        rw [hiden] at hh₂
        rw [hlu] at hvD
        exact (not_lt_of_ge hh₂) hvD
    exact ⟨htest u (Or.inl rfl) hu.1,htest (1-u) (Or.inr rfl) (sub_pos.mpr hu.2)⟩
  have hfopen : LipschitzOnWith K f (Ioo (0:ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have hh := hg.dist_le_mul (a+D*u) ((hbase u).mpr hu) (a+D*v) ((hbase v).mpr hv)
    simp only [Real.dist_eq] at hh ⊢
    change |g (a+D*u)-g (a+D*v)| ≤ (K:ℝ)*|(a+D*u)-(a+D*v)| at hh
    change |f u-f v| ≤ (K:ℝ)*|u-v|
    rw [f_eq u hu,f_eq v hv,← sub_div,abs_div,abs_of_pos hD]
    apply (div_le_iff₀ hD).mpr
    have harg : a+D*u-(a+D*v)=D*(u-v) := by ring
    rw [harg,abs_mul,abs_of_pos hD] at hh
    calc
      |g (a+D*u)-g (a+D*v)| ≤ (K:ℝ)*(D*|u-v|) := hh
      _ = ((K:ℝ)*|u-v|)*D := by ring
  have hH0 : circularCapHeight c 0=0 := by simp [circularCapHeight,Real.sqrt_sq hc.le]
  have hH1 : circularCapHeight c 1=0 := by simp [circularCapHeight,Real.sqrt_sq hc.le]
  have endpoint {u : ℝ} (hu : u ∈ interval) (hn : u ∉ Ioo (0:ℝ) 1) : u=0 ∨ u=1 := by
    rcases eq_or_lt_of_le hu.1 with h|h
    · exact Or.inl h.symm
    · rcases eq_or_lt_of_le hu.2 with h'|h'
      · exact Or.inr h'
      · exact (hn ⟨h,h'⟩).elim
  have habs (u : ℝ) (hu : u ∈ interval) : |f u| ≤ (K:ℝ)*u ∧ |f u| ≤ (K:ℝ)*(1-u) := by
    by_cases hu' : u ∈ Ioo (0:ℝ) 1
    · have hle := (hupper u hu').trans (hwidth u hu').le
      have hcap := circularCapHeight_lipschitz hc
      -- Compute the two real distances in separate, nondependent equalities.
      have hd0 : dist u (0:ℝ) = u := by
        rw [Real.dist_eq,sub_zero,abs_of_nonneg hu.1]
      have hd1 : dist u (1:ℝ) = 1-u := by
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.2)] <;> ring
      have h₀ : circularCapHeight c u ≤ (2*c)⁻¹*u := by
        have hh := hcap.dist_le_mul u hu 0 (show (0:ℝ) ∈ interval from ⟨le_rfl,zero_le_one⟩)
        change dist (circularCapHeight c u) (circularCapHeight c 0) ≤ (2*c)⁻¹*dist u 0 at hh
        rw [hd0,Real.dist_eq,hH0,sub_zero,abs_of_nonneg (hnon u hu')] at hh
        exact hh
      have h₁ : circularCapHeight c u ≤ (2*c)⁻¹*(1-u) := by
        have hh := hcap.dist_le_mul u hu 1 (show (1:ℝ) ∈ interval from ⟨zero_le_one,le_rfl⟩)
        change dist (circularCapHeight c u) (circularCapHeight c 1) ≤ (2*c)⁻¹*dist u 1 at hh
        rw [hd1,Real.dist_eq,hH1,sub_zero,abs_of_nonneg (hnon u hu')] at hh
        exact hh
      have hKc : (2*c)⁻¹ ≤ (K:ℝ) := hK₃
      have hK0 : (2*c)⁻¹*u ≤ (K:ℝ)*u := mul_le_mul_of_nonneg_right hKc hu.1
      have hK1 : (2*c)⁻¹*(1-u) ≤ (K:ℝ)*(1-u) := mul_le_mul_of_nonneg_right hKc (sub_nonneg.mpr hu.2)
      have hlow0 : -((K:ℝ)*u) ≤ f u := by
        simpa only [neg_mul] using (hlow u hu').1
      have hlow1 : -((K:ℝ)*(1-u)) ≤ f u := by
        simpa only [neg_mul] using (hlow u hu').2
      exact ⟨abs_le.mpr ⟨hlow0,hle.trans (h₀.trans hK0)⟩,
        abs_le.mpr ⟨hlow1,hle.trans (h₁.trans hK1)⟩⟩
    · rcases endpoint hu hu' with rfl|rfl
      · simp [hf0]
      · simp [hf1]
  refine ⟨f,?_,hf0,hf1,?_,heq⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    by_cases hu' : u ∈ Ioo (0:ℝ) 1
    · by_cases hv' : v ∈ Ioo (0:ℝ) 1
      · exact hfopen.dist_le_mul u hu' v hv'
      · rcases endpoint hv hv' with rfl|rfl
        · simp only [Real.dist_eq,hf0,sub_zero,abs_of_nonneg hu.1]
          exact (habs u hu).1
        · have hdist : dist u (1:ℝ) = 1-u := by
            rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.2)] <;> ring
          rw [hdist,Real.dist_eq,hf1,sub_zero]
          exact (habs u hu).2
    · rcases endpoint hu hu' with rfl|rfl
      · rw [dist_comm (f 0),dist_comm (0:ℝ)]
        simp only [Real.dist_eq,hf0,sub_zero,abs_of_nonneg hv.1]
        exact (habs v hv).1
      · rw [dist_comm (f 1),dist_comm (1:ℝ)]
        have hdist : dist v (1:ℝ) = 1-v := by
          rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hv.2)] <;> ring
        rw [hdist,Real.dist_eq,hf1,sub_zero]
        exact (habs v hv).2
  · intro u hu
    by_cases hu' : u ∈ Ioo (0:ℝ) 1
    · exact hupper u hu'
    · rcases endpoint hu hu' with rfl|rfl
      · simp [hf0,circularCapHeight,Real.sqrt_sq hd.le]
      · simp [hf1,circularCapHeight,Real.sqrt_sq hd.le]

end
end Mo510489
