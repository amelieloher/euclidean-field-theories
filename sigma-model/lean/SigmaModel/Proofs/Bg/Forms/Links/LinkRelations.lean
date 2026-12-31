module

public import SigmaModel.Statements.Bg.Forms.Links
import SigmaModel.Proofs.Bg.Forms.Links.LinkFields
import SigmaModel.Proofs.Bg.Forms.Links.SmoothGraph
import SigmaModel.Proofs.Bg.Forms.Links.SmoothTests

/-!
# The closed exterior derivative and its adjoints

Proof of `Bg.LinkRelations` for the gradient at L213–L224 and the closed derivative
and adjoints at L228–L241, including the two-form adjoint used at L369–L379.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

open FormCalc FormLinks

namespace FormLinks

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)} [IsFiniteMeasure ν]

private theorem smoothOne_pair_class (a : SmoothForm ι n) :
    IsClass (smoothGraphPair ν (smoothOne a)).fst (fun q => oneArr fun x i => a.val q x i) ∧
      IsClass (smoothGraphPair ν (smoothOne a)).snd (fun q => twoArr (a.ext q)) := by
  simpa only [smoothOne_val, smoothOne_ext] using smoothGraphPair_class (ν := ν) (smoothOne a)

private theorem smoothZero_pair_class (g : SmoothFun ι n) :
    IsClass (smoothGraphPair ν (smoothZero g)).fst (fun q => funArr (g.toFun (ambient q))) ∧
      IsClass (smoothGraphPair ν (smoothZero g)).snd (fun q => oneArr fun x i => g.grad q x i) := by
  simpa only [smoothZero_val, smoothZero_ext] using smoothGraphPair_class (ν := ν) (smoothZero g)

private theorem codiff_test_iff
    {V : Config ι n → ι → ι → Fin n → Fin n → ℝ} {W : Config ι n → ι → Amb n}
    (hV : IsTwoForm ν V) (hW : IsOneForm ν W) (a : SmoothForm ι n) :
    (∫ q, ∑ x, ⟪a.val q x, W q x⟫_ℝ ∂ν) =
      (∫ q, (∑ x, ∑ y, ∑ i, ∑ j, a.ext q x y i j * V q x y i j) / 2 ∂ν) ↔
    ⟪oneCls ℝ ν W, (smoothGraphPair ν (smoothOne a)).fst⟫_ℝ =
      ⟪twoCls ν V, (smoothGraphPair ν (smoothOne a)).snd⟫_ℝ := by
  obtain ⟨hval, hext⟩ := smoothOne_pair_class (ν := ν) a
  rw [real_inner_comm (smoothGraphPair ν (smoothOne a)).fst,
    real_inner_comm (smoothGraphPair ν (smoothOne a)).snd,
    one_pairing hval (one_isClass hW), two_pairing hext (two_isClass hV)]

private theorem codiff_iff
    {V : Config ι n → ι → ι → Fin n → Fin n → ℝ} {W : Config ι n → ι → Amb n}
    (hV : IsTwoForm ν V) (hW : IsOneForm ν W) :
    IsCodiff ν V W ↔
      GraphAdjoint (extGraph ℝ ν (fun _ => 1) 1) (twoCls ν V) (oneCls ℝ ν W) := by
  rw [graphAdjoint_iff_smooth]
  constructor
  · intro h b
    obtain ⟨a, rfl⟩ := smoothOne_surjective b
    exact (codiff_test_iff hV hW a).1 (h.2.2 a)
  · exact fun h => ⟨hV, hW, fun a => (codiff_test_iff hV hW a).2 (h (smoothOne a))⟩

private theorem divergence_test_iff
    {α : Config ι n → ι → Amb n} {f : Config ι n → ℝ}
    (hα : IsOneForm ν α) (hf : MemLp f 2 ν) (g : SmoothFun ι n) :
    (∫ q, f q * g.toFun (ambient q) ∂ν) = (∫ q, ∑ x, ⟪α q x, g.grad q x⟫_ℝ ∂ν) ↔
    ⟪funCls ν f, (smoothGraphPair ν (smoothZero g)).fst⟫_ℝ =
      ⟪oneCls ℝ ν α, (smoothGraphPair ν (smoothZero g)).snd⟫_ℝ := by
  obtain ⟨hval, hext⟩ := smoothZero_pair_class (ν := ν) g
  rw [fun_pairing (fun_isClass hf) hval, one_pairing (one_isClass hα) hext]

private theorem divergence_iff
    {α : Config ι n → ι → Amb n} {f : Config ι n → ℝ}
    (hα : IsOneForm ν α) (hf : MemLp f 2 ν) :
    IsDivergence ν α f ↔
      GraphAdjoint (extGraph ℝ ν (fun _ => 1) 0) (oneCls ℝ ν α) (funCls ν f) := by
  rw [graphAdjoint_iff_smooth]
  constructor
  · intro h b
    obtain ⟨g, rfl⟩ := smoothZero_surjective b
    exact (divergence_test_iff hα hf g).1 (h.2.2 g)
  · exact fun h => ⟨hα, hf, fun g => (divergence_test_iff hα hf g).2 (h (smoothZero g))⟩

private theorem exterior_dist_sq
    {α : Config ι n → ι → Amb n} {b : Config ι n → ι → ι → Fin n → Fin n → ℝ}
    (hα : IsOneForm ν α) (hb : IsTwoForm ν b) (a : SmoothForm ι n) :
    oneFormSq ν (fun q x => α q x - a.val q x) +
      twoFormSq ν (fun q x y i j => b q x y i j - a.ext q x y i j) =
    dist (WithLp.toLp 2 (oneCls ℝ ν α, twoCls ν b)) (smoothGraphPair ν (smoothOne a)) ^ 2 := by
  obtain ⟨hval, hext⟩ := smoothOne_pair_class (ν := ν) a
  have hv : IsClass (oneCls ℝ ν α - (smoothGraphPair ν (smoothOne a)).fst)
      (fun q => oneArr fun x i => (α q x - a.val q x) i) :=
    class_sub (one_isClass hα) hval
  have he : IsClass (twoCls ν b - (smoothGraphPair ν (smoothOne a)).snd)
      (fun q => twoArr fun x y i j => b q x y i j - a.ext q x y i j) :=
    class_sub (two_isClass hb) hext
  have h₁ : oneFormSq ν (fun q x => α q x - a.val q x) =
      ‖oneCls ℝ ν α - (smoothGraphPair ν (smoothOne a)).fst‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, one_pairing hv hv]
    simp only [oneFormSq, real_inner_self_eq_norm_sq]
  have h₂ : twoFormSq ν (fun q x y i j => b q x y i j - a.ext q x y i j) =
      ‖twoCls ν b - (smoothGraphPair ν (smoothOne a)).snd‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, two_pairing he he]
    simp only [twoFormSq, pow_two]
  rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg₂ (· + ·) h₁ h₂

private theorem mem_graph_iff_approx
    (z : WithLp 2 (FormSp ℝ ν 1 × FormSp ℝ ν 2)) :
    z ∈ extGraph ℝ ν (fun _ => 1) 1 ↔
      ∀ δ > 0, ∃ a : SmoothForm ι n, dist z (smoothGraphPair ν (smoothOne a)) < δ := by
  change z ∈ (extGraph ℝ ν (fun _ => 1) 1 : Set _) ↔ _
  rw [extGraph_eq_closure, Metric.mem_closure_iff]
  constructor
  · intro h δ hδ
    obtain ⟨_, ⟨b, rfl⟩, hd⟩ := h δ hδ
    obtain ⟨a, rfl⟩ := smoothOne_surjective b
    exact ⟨a, hd⟩
  · intro h δ hδ
    obtain ⟨a, hd⟩ := h δ hδ
    exact ⟨_, Set.mem_range_self (smoothOne a), hd⟩

private theorem exterior_iff
    {α : Config ι n → ι → Amb n} {b : Config ι n → ι → ι → Fin n → Fin n → ℝ}
    (hα : IsOneForm ν α) (hb : IsTwoForm ν b) :
    IsExterior ν α b ↔ WithLp.toLp 2 (oneCls ℝ ν α, twoCls ν b) ∈
      extGraph ℝ ν (fun _ => 1) 1 := by
  rw [mem_graph_iff_approx]
  constructor
  · intro h δ hδ
    obtain ⟨a, ha⟩ := h.2.2 (δ ^ 2) (pow_pos hδ _)
    rw [exterior_dist_sq hα hb a] at ha
    exact ⟨a, (sq_lt_sq₀ dist_nonneg hδ.le).1 ha⟩
  · refine fun h => ⟨hα, hb, fun ε hε => ?_⟩
    obtain ⟨a, ha⟩ := h (Real.sqrt ε) (Real.sqrt_pos.2 hε)
    refine ⟨a, ?_⟩
    rw [exterior_dist_sq hα hb a, ← Real.sq_sqrt hε.le]
    exact (sq_lt_sq₀ dist_nonneg (Real.sqrt_nonneg _)).2 ha

end FormLinks

theorem LinkRelations.proof : LinkRelations.Stmt := by
  intro ι _ n ν _
  exact ⟨fun _ _ => codiff_iff, fun _ _ => exterior_iff, fun _ _ => divergence_iff⟩

end SigmaModel.Bg
