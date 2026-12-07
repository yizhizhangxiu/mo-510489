import Mo510489.BishopTreeArrival

/-! # Piecewise quadratic parametrizations of the actual rooted medial walks -/

namespace Mo510489

open Set Metric SimpleGraph Filter
open scoped Topology NNReal
open OMA.S_mo_510489 (Plane Curve interval)

noncomputable section

theorem HasQuadraticParam.comp_affine {f : ℝ → Plane} (h : HasQuadraticParam f) (s k : ℝ) :
    HasQuadraticParam (fun t => f (s + k*t)) := by
  obtain ⟨c,u,v,h⟩ := h
  refine ⟨c + s • u + s^2 • v,k • u + (2*s*k) • v,k^2 • v,fun t => ?_⟩
  change f (s+k*t) = _
  rw [h]
  simp only [smul_add,smul_smul,add_smul]
  rw [show (s+k*t)^2 = s^2 + t*(2*s*k) + t^2*k^2 by ring,add_smul,add_smul,
    mul_comm k t]
  abel

namespace EmbeddedArcGraph

variable {S : Set Plane} (E : EmbeddedArcGraph S)

/-- Use the same oriented edge on every walk containing the ordered vertex pair. -/
structure QuadraticStep (u v : E.Vertex) where
  edge : E.Edge
  endpoints : s(E.source edge,E.target edge) = s(u,v)
  curve : Curve
  quadratic : HasQuadraticParam curve
  continuous : Continuous curve
  injective : Function.Injective curve
  first : curve 0 = u.val
  last : curve 1 = v.val
  open_image : curve '' Ioo 0 1 = E.openArc edge
  closed_image : curve '' interval = E.closedArc edge

def quadraticStepOfAdj (hQ : ∀ j, HasQuadraticParam (E.curve j)) {u v : E.Vertex}
    (h : E.graph.Adj u v) : E.QuadraticStep u v := Classical.choice (by
  obtain ⟨j,hj⟩ := h
  obtain ⟨f,hc,hi,h₀,h₁,ho,hcl,s,k,he⟩ := E.exists_affinely_oriented_curve j hj
  exact ⟨⟨j,Sym2.eq_iff.mpr hj,f,(funext he).symm ▸ (hQ j).comp_affine s k,hc,hi,h₀,h₁,ho,hcl⟩⟩)

variable {E}
variable (H : ∀ {u v : E.Vertex}, E.graph.Adj u v → E.QuadraticStep u v)

/-- Parametrize each successive edge on a unit time interval. -/
def walkParameter : {u v : E.Vertex} → E.graph.Walk u v → Curve
  | u, _, .nil => fun _ => u.val
  | _, _, .cons h p => fun t => if t ≤ 1 then (H h).curve t else walkParameter p (t-1)

@[simp] theorem walkParameter_zero {u v : E.Vertex} (w : E.graph.Walk u v) :
    walkParameter H w 0 = u.val := by
  cases w with
  | nil => rfl
  | cons h p => simp [walkParameter,(H h).first]

private theorem walkParameter_cons_left {u v z : E.Vertex} (h : E.graph.Adj u v)
    (p : E.graph.Walk v z) {t : ℝ} (ht : t ≤ 1) :
    walkParameter H (p.cons h) t = (H h).curve t := if_pos ht

private theorem walkParameter_cons_right {u v z : E.Vertex} (h : E.graph.Adj u v)
    (p : E.graph.Walk v z) {t : ℝ} (ht : 1 ≤ t) :
    walkParameter H (p.cons h) t = walkParameter H p (t-1) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [walkParameter,(H h).last]
  · exact if_neg hlt.not_ge

@[simp] theorem walkParameter_end {u v : E.Vertex} (w : E.graph.Walk u v) :
    walkParameter H w w.length = v.val := by
  induction w with
  | nil => rfl
  | cons h p ih =>
    rw [Walk.length_cons,Nat.cast_add,Nat.cast_one,walkParameter_cons_right H h p (t := (p.length:ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) p.length]),
      add_sub_cancel_right,ih]

/-- Extending a walk preserves the entire parametrized prefix including its endpoint. -/
theorem walkParameter_append {u v z : E.Vertex} (p : E.graph.Walk u v) (w : E.graph.Walk v z)
    {t : ℝ} (ht : t ∈ Icc 0 (p.length : ℝ)) :
    walkParameter H (p.append w) t = walkParameter H p t := by
  induction p generalizing t with
  | nil =>
    have he : t = 0 := le_antisymm (by simpa using ht.2) ht.1
    subst t
    simp
  | cons h p ih =>
    rw [Walk.cons_append]
    by_cases h₁ : t ≤ 1
    · rw [walkParameter_cons_left H h _ h₁,walkParameter_cons_left H h _ h₁]
    · rw [walkParameter_cons_right H h _ (le_of_not_ge h₁),walkParameter_cons_right H h _ (le_of_not_ge h₁)]
      apply ih
      simp only [Walk.length_cons,Nat.cast_add,Nat.cast_one] at ht
      exact ⟨by linarith,by linarith [ht.2]⟩

theorem walkParameter_mem_walkImage {u v : E.Vertex} (p : E.graph.Walk u v) {t : ℝ}
    (ht : t ∈ Icc 0 (p.length : ℝ)) : walkParameter H p t ∈ E.walkImage p := by
  induction p generalizing t with
  | nil => exact E.vertex_mem_walkImage (by simp)
  | @cons u v z h p ih =>
    by_cases h₁ : t ≤ 1
    · rw [walkParameter_cons_left H h p h₁]
      have hj : s(E.source (H h).edge,E.target (H h).edge) ∈ (p.cons h).edges := by
        simp [(H h).endpoints]
      exact Or.inr (mem_iUnion.mpr ⟨⟨_,hj⟩,(H h).closed_image ▸
        (show (H h).curve t ∈ (H h).curve '' interval from mem_image_of_mem _ ⟨ht.1,h₁⟩)⟩)
    · rw [walkParameter_cons_right H h p (le_of_not_ge h₁)]
      simp only [Walk.length_cons,Nat.cast_add,Nat.cast_one] at ht
      rcases ih (show t-1 ∈ Icc 0 (p.length : ℝ) from ⟨by linarith,by linarith [ht.2]⟩) with
        ⟨w,hw,he⟩ | hs
      · exact he ▸ E.vertex_mem_walkImage (p := p.cons h) (List.mem_cons_of_mem _ hw)
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hs
        exact Or.inr (mem_iUnion.mpr ⟨⟨j.val,List.mem_cons_of_mem _ j.property⟩,hj⟩)

theorem walkParameter_lipschitz {u v : E.Vertex} (p : E.graph.Walk u v) :
    ∃ K : ℝ≥0, LipschitzOnWith K (walkParameter H p) (Icc 0 (p.length : ℝ)) := by
  induction p with
  | nil => exact ⟨0,(LipschitzWith.const _).lipschitzOnWith⟩
  | @cons u v z h p ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨J,hJ⟩ := (H h).quadratic.exists_lipschitzOnWith_Icc 0 1
    let L := max J K
    have hleft := hJ.weaken (show J ≤ L from le_max_left _ _)
    have hright := hK.weaken (show K ≤ L from le_max_right _ _)
    let W := walkParameter H (p.cons h)
    have before {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
        dist (W s) (W t) ≤ L * dist s t := by
      dsimp only [W]
      rw [walkParameter_cons_left H h p hs.2,walkParameter_cons_left H h p ht.2]
      exact hleft.dist_le_mul _ hs _ ht
    have after {s t : ℝ} (hs : s ∈ Icc 1 ((p.length:ℝ)+1)) (ht : t ∈ Icc 1 ((p.length:ℝ)+1)) :
        dist (W s) (W t) ≤ L * dist s t := by
      dsimp only [W]
      rw [walkParameter_cons_right H h p hs.1,walkParameter_cons_right H h p ht.1]
      have H' := hright.dist_le_mul (s-1) ⟨by linarith [hs.1],by linarith [hs.2]⟩
        (t-1) ⟨by linarith [ht.1],by linarith [ht.2]⟩
      simpa only [dist_sub_right] using H'
    have ordered {s t : ℝ} (hs : s ∈ Icc 0 ((p.length:ℝ)+1)) (ht : t ∈ Icc 0 ((p.length:ℝ)+1))
        (hst : s ≤ t) : dist (W s) (W t) ≤ L * dist s t := by
      by_cases ht' : t ≤ 1
      · exact before ⟨hs.1,hst.trans ht'⟩ ⟨ht.1,ht'⟩
      by_cases hs' : 1 ≤ s
      · exact after ⟨hs',hs.2⟩ ⟨hs'.trans hst,ht.2⟩
      have hl := before (s := s) (t := 1) ⟨hs.1,le_of_not_ge hs'⟩ ⟨zero_le_one,le_rfl⟩
      have hr := after (s := 1) (t := t) ⟨le_rfl,by linarith [Nat.cast_nonneg (α := ℝ) p.length]⟩ ⟨le_of_not_ge ht',ht.2⟩
      calc
        _ ≤ dist (W s) (W 1) + dist (W 1) (W t) := dist_triangle .. 
        _ ≤ L * dist s 1 + L * dist 1 t := add_le_add hl hr
        _ = _ := by rw [← mul_add,Real.dist_eq,Real.dist_eq,Real.dist_eq,
                      abs_of_nonpos (by linarith : s-1 ≤ 0),abs_of_nonpos (by linarith : 1-t ≤ 0),
                      abs_of_nonpos (sub_nonpos.mpr hst)]; ring
    refine ⟨L,LipschitzOnWith.of_dist_le_mul (fun s hs t ht => ?_)⟩
    simp only [Walk.length_cons,Nat.cast_add,Nat.cast_one] at hs ht
    rcases le_total s t with hst | hts
    · exact ordered hs ht hst
    · change dist (W s) (W t) ≤ L * dist s t
      rw [dist_comm (W s),dist_comm s t]
      exact ordered ht hs hts

/-- An interval of this traversal has the polynomial of its graph edge, in
the global traversal time even if the native edge was traversed backwards. -/
theorem walkParameter_piece {u v : E.Vertex} (p : E.graph.Walk u v) (i : ℕ) (hi : i < p.length) :
    ∃ f : Curve, HasQuadraticParam f ∧ Function.Injective f ∧ Continuous f ∧
      EqOn (walkParameter H p) f (Icc (i:ℝ) ((i:ℝ)+1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons h p ih =>
    cases i with
    | zero =>
      exact ⟨(H h).curve,(H h).quadratic,(H h).injective,(H h).continuous,
        fun _ ht => walkParameter_cons_left H h p (by simpa using ht.2)⟩
    | succ i =>
      obtain ⟨f,hf,hinj,hc,he⟩ := ih i (by simpa using hi)
      let g (t : ℝ) := f (-1 + 1*t)
      refine ⟨g,hf.comp_affine (-1) 1,hinj.comp (fun _ _ he => by linarith),?_,?_⟩
      · exact hc.comp (show Continuous (fun t : ℝ => -1 + 1*t) by fun_prop)
      · intro t ht
        simp only [Nat.cast_succ] at ht
        rw [walkParameter_cons_right H h p (by linarith [ht.1])]
        have := he (show t-1 ∈ Icc (i:ℝ) ((i:ℝ)+1) from ⟨by linarith [ht.1],by linarith [ht.2]⟩)
        simpa [g,sub_eq_add_neg,add_comm] using this

theorem walkParameter_injective {u v : E.Vertex} {p : E.graph.Walk u v} (hp : p.IsPath) :
    InjOn (walkParameter H p) (Icc 0 (p.length : ℝ)) := by
  induction p with
  | nil =>
    intro s hs t ht _
    exact (le_antisymm (by simpa using hs.2) hs.1).trans (le_antisymm (by simpa using ht.2) ht.1).symm
  | @cons u v z h p ih =>
    obtain ⟨hp',hu⟩ := (Walk.cons_isPath_iff h p).mp hp
    have htail := ih hp'
    have avoid {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : (H h).curve s ∉ E.walkImage p := by
      rcases eq_or_lt_of_le hs.1 with rfl | hs₀
      · rw [(H h).first]
        exact vertex_notMem_walkImage_of_notMem_support hu
      have hopen := (H h).open_image ▸
        (show (H h).curve s ∈ (H h).curve '' Ioo 0 1 from mem_image_of_mem _ ⟨hs₀,hs.2⟩)
      rintro (⟨w,_,hw⟩ | ha)
      · exact disjoint_left.mp (E.interior_disjoint_vertices _) hopen (hw ▸ w.property)
      obtain ⟨j,hj⟩ := mem_iUnion.mp ha
      apply disjoint_left.mp (E.openArc_disjoint_closedArc (i := (H h).edge) (j := j.val) ?_) hopen hj
      intro he
      have hed := j.property
      rw [← he,(H h).endpoints] at hed
      exact hu (p.fst_mem_support_of_mem_edges hed)
    have ordered (s t : ℝ) (hs : s ∈ Icc 0 ((p.length:ℝ)+1)) (ht : t ∈ Icc 0 ((p.length:ℝ)+1))
        (hst : s ≤ t) (he : walkParameter H (p.cons h) s = walkParameter H (p.cons h) t) : s = t := by
      by_cases ht' : t ≤ 1
      · rw [walkParameter_cons_left H h p ht',walkParameter_cons_left H h p (hst.trans ht')] at he
        exact (H h).injective he
      have htt := le_of_not_ge ht'
      have htI : t-1 ∈ Icc 0 (p.length : ℝ) := ⟨by linarith,by linarith [ht.2]⟩
      rw [walkParameter_cons_right H h p htt] at he
      by_cases hs' : 1 ≤ s
      · rw [walkParameter_cons_right H h p hs'] at he
        have heq := htail (show s-1 ∈ Icc 0 (p.length:ℝ) from ⟨by linarith,by linarith [hs.2]⟩) htI he
        linarith
      · rw [walkParameter_cons_left H h p (le_of_not_ge hs')] at he
        exact False.elim (avoid ⟨hs.1,lt_of_not_ge hs'⟩ (he ▸ walkParameter_mem_walkImage H p htI))
    intro s hs t ht he
    simp only [Walk.length_cons,Nat.cast_add,Nat.cast_one] at hs ht
    rcases le_total s t with hst | hts
    · exact ordered s t hs ht hst he
    · exact (ordered t s ht hs hts he.symm).symm

end EmbeddedArcGraph
end
end Mo510489
