import Mo510489.BishopWalkParameter
import Mo510489.BishopBranchFirstHit

/-! # First stops on parametrized tree paths starting at the normalization root -/

namespace Mo510489

open Set Metric Filter SimpleGraph
open scoped NNReal Topology
open OMA.S_mo_510489 (Plane Curve)

noncomputable section

/-- The initial portion of a simple path connects previous centers to the
root after deleting its current point. -/
private theorem earlier_in_root_component {A : Set Plane} {g : Curve} {N : ℝ}
    (hc : ContinuousOn g (Icc 0 N)) (hi : InjOn g (Icc 0 N)) (hm : MapsTo g (Icc 0 N) A)
    {t s : ℝ} (ht : t ∈ Ioc 0 N) (hs : s ∈ Ico 0 t) :
    g s ∈ connectedComponentIn (A \ {g t}) (g 0) := by
  have hsub : Ico 0 t ⊆ Icc 0 N := fun z hz => ⟨hz.1,hz.2.le.trans ht.2⟩
  apply (isPreconnected_Ico.image g (hc.mono hsub)).subset_connectedComponentIn
    (mem_image_of_mem g (show (0:ℝ) ∈ Ico 0 t from ⟨le_rfl,ht.1⟩)) _ (mem_image_of_mem g hs)
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨hm (hsub hz),fun he => hz.2.ne (hi (hsub hz) ⟨ht.1.le,ht.2⟩ he)⟩

/-- One pole on a branch handles all rooted simple quadratic paths ending in
that branch, including the initial root where the far arc is undefined.
The actual contact-chord bound handles this initial interval. -/
theorem JordanPolygon.exists_rooted_first_stop_rule {P : Set Plane} (hp : JordanPolygon P)
    {x : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ) (y : ↥(medialAxis P \ {x})) :
    let B := connectedComponentIn (medialAxis P \ {x}) y.val
    let e := Complex.orthonormalBasisOneI.repr.symm
    ∃ a ∈ medialContacts P x, ∃ b ∈ medialContacts P x, a ≠ b ∧
      ∃ q ∈ sphere x (clearance P x) ∩ P,
      (∀ z : ↥(medialAxis P \ {x}), z.val ∈ B → q ∉ closedBall z.val (clearance P z.val) ∧
        rootFarArcSineMax hp hx hproper (e q) z * dist a b ≤ 96 * dist x z.val) ∧
      ∀ (n : ℕ) (g : Curve) (K : ℝ≥0), 0 < n → g 0 = x → g n ∈ B →
        MapsTo g (Icc 0 (n:ℝ)) (medialAxis P) → LipschitzOnWith K g (Icc 0 (n:ℝ)) →
        InjOn g (Icc 0 (n:ℝ)) →
        (∀ i < n, ∃ f : Curve, HasQuadraticParam f ∧ Function.Injective f ∧ Continuous f ∧
          EqOn g f (Icc (i:ℝ) ((i:ℝ)+1))) →
        ∀ κ α : ℝ, 0 < κ → 0 < α → α < Real.pi / 2 →
        let M := parametrizedRootFarArcSineMax hp hx hproper (e q) g
        (∀ s ∈ Icc 0 (n:ℝ), M s < κ) ∨
          ∃ t ∈ Ioc 0 (n:ℝ), M t = κ ∧ (∀ s ∈ Ico 0 t, M s < κ) ∧
            κ * dist a b ≤ 96 * dist x (g t) ∧
            ∃ z : ↥(medialAxis P \ {x}), z.val = g t ∧
              HasNonrootStopCuts hp z.property.1
                (show x ∈ medialAxis P \ {z.val} from ⟨hx,Ne.symm z.property.2⟩) hproper α := by
  intro B e
  obtain ⟨a,ha,b,hb,hab,q,hq,hbound,H⟩ := hp.exists_first_hit_or_below_on_branch hx hproper y
  refine ⟨a,ha,b,hb,hab,q,hq,hbound,?_⟩
  intro n g K hn hg₀ hgN hm hK hi hpieces κ α hκ hα hαπ M
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) ∈ Icc 0 (n:ℝ) := ⟨le_rfl,by positivity⟩
  have hsub : Ioc 0 (n:ℝ) ⊆ Icc 0 n := Ioc_subset_Icc_self
  have hpun {s : ℝ} (hs : s ∈ Ioc 0 (n:ℝ)) : g s ∈ medialAxis P \ {x} := by
    refine ⟨hm (hsub hs),fun he => hs.1.ne' (hi (hsub hs) h0 (he.trans hg₀.symm))⟩
  have hBN {s : ℝ} (hs : s ∈ Ioc 0 (n:ℝ)) : g s ∈ B := by
    rw [show B = connectedComponentIn (medialAxis P \ {x}) (g n) from connectedComponentIn_eq hgN]
    apply (isPreconnected_Ioc.image g (hK.continuousOn.mono hsub)).subset_connectedComponentIn
      (mem_image_of_mem g (show (n:ℝ) ∈ Ioc 0 (n:ℝ) from ⟨by positivity,le_rfl⟩)) _ (mem_image_of_mem g hs)
    exact fun _ ⟨u,hu,he⟩ => he ▸ hpun hu
  let T : Set ↥(medialAxis P \ {x}) := {z | z.val ∈ B}
  let p (s : ℝ) : T := if h : s ∈ Ioc 0 (n:ℝ) then ⟨⟨g s,hpun h⟩,hBN h⟩
    else ⟨y,mem_connectedComponentIn y.property⟩
  have hval {s : ℝ} (hs : s ∈ Ioc 0 (n:ℝ)) : (p s).val.val = g s := by simp only [p,dif_pos hs]
  have hMs {s : ℝ} (hs : s ∈ Ioc 0 (n:ℝ)) : M s = rootFarArcSineMax hp hx hproper (e q) (p s).val := by
    simp only [M,parametrizedRootFarArcSineMax,p,dif_pos hs,dif_pos (hpun hs)]
  have hd := dist_pos.mpr hab
  obtain ⟨ε,hε,hclose⟩ := Metric.continuousWithinAt_iff.mp (hK.continuousOn 0 h0)
    (κ * dist a b / 96) (by positivity)
  let d := min 1 (ε/2)
  have hd₀ : 0 < d := lt_min zero_lt_one (half_pos hε)
  have hd₁ : d ≤ 1 := min_le_left .. 
  have hdN := hd₁.trans hN
  have hshort {u : ℝ} (hu : u ∈ Icc 0 d) : 96 * dist x (g u) < κ * dist a b := by
    have hdist := hclose (show u ∈ Icc 0 (n:ℝ) from ⟨hu.1,hu.2.trans hdN⟩)
      (show dist u 0 < ε by rw [Real.dist_eq,sub_zero,abs_of_nonneg hu.1]; linarith [hu.2,min_le_right (1:ℝ) (ε/2)])
    rw [hg₀,dist_comm (g u)] at hdist
    linarith
  have hlow {s : ℝ} (hs : s ∈ Icc 0 d) : M s < κ := by
    rcases eq_or_lt_of_le hs.1 with rfl | hs'
    · simpa [M,parametrizedRootFarArcSineMax,hg₀] using hκ
    have hsN : s ∈ Ioc 0 (n:ℝ) := ⟨hs',hs.2.trans hdN⟩
    rw [hMs hsN]
    have h := (hbound (p s).val (p s).property).2
    rw [hval hsN] at h
    exact lt_of_mul_lt_mul_right (h.trans_lt (hshort hs)) dist_nonneg
  let v (i : ℕ) : ℝ := max d (i:ℝ)
  have hv : Monotone v := fun i j hij => max_le_max_left d (by exact_mod_cast hij)
  have hv₀ : v 0 = d := by simp [v,hd₀.le]
  have hvN : v n = n := max_eq_right hdN
  have hwithin {s : ℝ} (hs : s ∈ Icc (v 0) (v n)) : s ∈ Ioc 0 (n:ℝ) := by
    rw [hv₀,hvN] at hs
    exact ⟨hd₀.trans_le hs.1,hs.2⟩
  have hKp : LipschitzOnWith K p (Icc (v 0) (v n)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    change dist (p s).val.val (p t).val.val ≤ _
    rw [hval (hwithin hs),hval (hwithin ht)]
    exact hK.dist_le_mul _ (hsub (hwithin hs)) _ (hsub (hwithin ht))
  have hvnext (i : ℕ) : v (i+1) = (i:ℝ)+1 := by
    dsimp [v]; rw [Nat.cast_add,Nat.cast_one,max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) i])]
  have hdir (i : ℕ) (hi' : i < n) (t : ℝ) (ht : t ∈ Ioc (v i) (v (i+1))) :
      ∀ᶠ s in 𝓝[Ioo (v i) t] t, (p s).val.val ∈ connectedComponentIn
        (medialAxis P \ {(p t).val.val}) x := by
    have htN : t ∈ Ioc 0 (n:ℝ) :=
      ⟨(hd₀.trans_le (le_max_left _ _)).trans ht.1,ht.2.trans ((hv (Nat.succ_le_of_lt hi')).trans hvN.le)⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos := (hd₀.trans_le (le_max_left d (i:ℝ))).trans hs.1
    rw [hval htN,hval ⟨hspos,hs.2.le.trans htN.2⟩,← hg₀]
    exact earlier_in_root_component hK.continuousOn hi hm htN ⟨hspos.le,hs.2⟩
  have H' := H T p v n (fun z => z.property) hv K hKp (fun i hi' => by
    obtain ⟨f,hf,hinj,hc,he⟩ := hpieces i hi'
    refine ⟨f,hf,hinj,hc,?_,hdir i hi'⟩
    intro s hs
    rw [hval (hwithin ⟨(hv (Nat.zero_le _)).trans hs.1,hs.2.trans (hv (Nat.succ_le_of_lt hi'))⟩)]
    exact he ⟨(le_max_right _ _).trans hs.1,hs.2.trans (hvnext i).le⟩) κ α hα hαπ
  have hds : d ∈ Ioc 0 (n:ℝ) := ⟨hd₀,hdN⟩
  rw [hv₀,hvN,hval hds] at H'
  rcases H' (hshort (show d ∈ Icc 0 d from ⟨hd₀.le,le_rfl⟩)) with hnone | ⟨t,ht,he,hbefore,_,_,hcost,_,hcut⟩
  · refine Or.inl (fun s hs => ?_)
    by_cases hsd : s ≤ d
    · exact hlow ⟨hs.1,hsd⟩
    · rw [hMs ⟨by linarith,hs.2⟩]
      exact hnone s ⟨le_of_not_ge hsd,hs.2⟩
  · have htN : t ∈ Ioc 0 (n:ℝ) := ⟨hd₀.trans ht.1,ht.2⟩
    refine Or.inr ⟨t,htN,(hMs htN).trans he,?_,hval htN ▸ hcost,(p t).val,hval htN,hcut⟩
    intro s hs
    by_cases hsd : s ≤ d
    · exact hlow ⟨hs.1,hsd⟩
    · rw [hMs ⟨by linarith,hs.2.le.trans ht.2⟩]
      exact hbefore s ⟨le_of_not_ge hsd,hs.2⟩

/-- Two distinct medial centers are joined by a simple quadratic walk with a
single Lipschitz bound. The graph is refined to contain both endpoints. -/
theorem JordanPolygon.exists_simple_quadratic_medial_path {P : Set Plane} (hp : JordanPolygon P)
    {x z : Plane} (hx : x ∈ medialAxis P) (hz : z ∈ medialAxis P) (hne : x ≠ z) :
    ∃ n : ℕ, 0 < n ∧ ∃ (g : Curve) (K : ℝ≥0), g 0 = x ∧ g n = z ∧
      MapsTo g (Icc 0 (n:ℝ)) (medialAxis P) ∧ LipschitzOnWith K g (Icc 0 (n:ℝ)) ∧
      InjOn g (Icc 0 (n:ℝ)) ∧ ∀ i < n, ∃ f : Curve, HasQuadraticParam f ∧
        Function.Injective f ∧ Continuous f ∧ EqOn g f (Icc (i:ℝ) ((i:ℝ)+1)) := by
  classical
  obtain ⟨E,hE,hm,hsel,hleaf,hQ⟩ := hp.exists_medialAxis_tree_with_quadratic {x,z}
  let r : E.Vertex := ⟨x,hsel x (by simp) hx⟩
  let v : E.Vertex := ⟨z,hsel z (by simp) hz⟩
  obtain ⟨w,hw⟩ := hE.connected.exists_isPath r v
  have hn : 0 < w.length := Nat.pos_of_ne_zero fun h => hne (congrArg Subtype.val (Walk.eq_of_length_eq_zero h))
  let H {u v' : E.Vertex} (h : E.graph.Adj u v') := E.quadraticStepOfAdj hQ h
  obtain ⟨K,hK⟩ := EmbeddedArcGraph.walkParameter_lipschitz H w
  have haxis := medialAxisTree_path_image_subset hm hleaf (u := r) (v := v) hx.1 hz.1 hw
  exact ⟨w.length,hn,EmbeddedArcGraph.walkParameter H w,K,EmbeddedArcGraph.walkParameter_zero H w,EmbeddedArcGraph.walkParameter_end H w,
    fun t ht => haxis (EmbeddedArcGraph.walkParameter_mem_walkImage H w ht),hK,EmbeddedArcGraph.walkParameter_injective H hw,
    EmbeddedArcGraph.walkParameter_piece H w⟩

end
end Mo510489
