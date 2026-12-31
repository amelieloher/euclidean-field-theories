module

public import Phi44.Defs.P1b.Gradient
import Phi44.Proofs.P1.MobLim.Form
import Phi44.Proofs.P1.MobLim.Spin

/-!
# Gradient on the closed spin span

The constant-gradient graph extends from finite spin sums to the range of
the spin projection (Theorem E, paper line 5017). The completion argument
is adapted from Phi44/Proofs/P1/Grad/Projection.lean.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Phi44.Proofs.MobLim

variable {μ : Measure Field} [IsProbabilityMeasure μ]

private def constantGraph : Submodule ℝ (L2 μ × Ell2) :=
  (gradGraph μ).comap
    ((LinearMap.fst ℝ (L2 μ) Ell2).prod
      ((Lp.constₗ 2 μ ℝ).comp (LinearMap.snd ℝ (L2 μ) Ell2)))

private theorem constantGraph_closed : IsClosed (constantGraph (μ := μ) : Set (L2 μ × Ell2)) :=
  (Submodule.isClosed_topologicalClosure _).preimage
    (continuous_fst.prodMk ((Lp.constL 2 μ ℝ).continuous.comp continuous_snd))

private theorem span_le_constantGraph
    (hspin : ∀ F ∈ spinSet μ, ∃ w : Ell2, (F, Lp.const 2 μ w) ∈ gradGraph μ) :
    Submodule.span ℝ (spinSet μ) ≤ (constantGraph (μ := μ)).map (LinearMap.fst ℝ (L2 μ) Ell2) := by
  apply Submodule.span_le.mpr
  intro F hF
  obtain ⟨w, hw⟩ := hspin F hF
  exact ⟨(F, w), hw, rfl⟩

private theorem exists_constant_gradient (C : ℝ)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)
    (hspin : ∀ F ∈ spinSet μ, ∃ w : Ell2, (F, Lp.const 2 μ w) ∈ gradGraph μ) :
    ∀ F ∈ spinSpan μ, ∃ v : Ell2, (F, Lp.const 2 μ v) ∈ gradGraph μ := by
  intro F hF
  have hc : F ∈ closure (Submodule.span ℝ (spinSet μ) : Set (L2 μ)) := hF
  obtain ⟨f, hf, hfF⟩ := mem_closure_iff_seq_limit.mp hc
  have hfg (n : ℕ) : ∃ w : Ell2, (f n, w) ∈ constantGraph (μ := μ) := by
    obtain ⟨⟨G, w⟩, hw, he⟩ := span_le_constantGraph (μ := μ) hspin (hf n)
    change G = f n at he
    exact ⟨w, he ▸ hw⟩
  choose w hw using hfg
  have bound (m n : ℕ) : dist (w m) (w n) ≤ C * dist (f m) (f n) := by
    have hg : (f m - f n, Lp.const 2 μ (w m - w n)) ∈ gradGraph μ :=
      (constantGraph (μ := μ)).sub_mem (hw m) (hw n)
    simpa only [dist_eq_norm, meanGrad_const] using hC _ _ hg
  have hwC : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hfC := Metric.cauchySeq_iff.mp hfF.cauchySeq
    obtain ⟨N, hN⟩ := hfC (ε / (max C 0 + 1)) (div_pos hε (by positivity))
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd := hN m hm n hn
    have hpos : 0 < max C 0 + 1 := by positivity
    calc
      dist (w m) (w n) ≤ C * dist (f m) (f n) := bound m n
      _ ≤ (max C 0 + 1) * dist (f m) (f n) :=
        mul_le_mul_of_nonneg_right ((le_max_left C 0).trans (le_add_of_nonneg_right zero_le_one))
          dist_nonneg
      _ < ε := by
        rw [mul_comm]
        exact (lt_div_iff₀ hpos).mp hd
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hwC
  have hp : (F, v) ∈ constantGraph (μ := μ) :=
    (constantGraph_closed (μ := μ)).mem_of_tendsto (hfF.prodMk_nhds hv) (Eventually.of_forall hw)
  exact ⟨v, hp⟩

omit [IsProbabilityMeasure μ] in
private theorem grad_eq (hc : GradientClosable μ) {F : L2 μ} {V W : VecL2 μ}
    (hV : (F, V) ∈ gradGraph μ) (hW : (F, W) ∈ gradGraph μ) : V = W := by
  apply sub_eq_zero.mp
  apply hc
  have hh := (gradGraph μ).sub_mem hV hW
  change (F - F, V - W) ∈ gradGraph μ at hh
  rwa [sub_self] at hh

private theorem eq_of_const_grad (hc : GradientClosable μ) {F : L2 μ} {v w : Ell2}
    (hv : (F, Lp.const 2 μ v) ∈ gradGraph μ)
    (hw : (F, Lp.const 2 μ w) ∈ gradGraph μ) : v = w := by
  have he := congrArg (meanGrad μ) (grad_eq hc hv hw)
  simpa only [meanGrad_const] using he

variable {C : ℝ} (hc : GradientClosable μ)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)
    (hspin : ∀ x : Site, MemLp (fun ψ : Field => ψ x) 2 μ)

include hC hspin in
private theorem constant_gradient (F : spinSpan μ) :
    ∃ v : Ell2, ((F : L2 μ), Lp.const 2 μ v) ∈ gradGraph μ := by
  refine exists_constant_gradient C hC (fun U hU => ?_) F F.property
  obtain ⟨x, hx⟩ := hU
  have he : U = (hspin x).toLp _ := Lp.ext (hx.trans (hspin x).coeFn_toLp.symm)
  exact ⟨lp.single 2 x 1, he.symm ▸ spin_mem_gradGraph x (hspin x)⟩

/-- The bounded map assigning the deterministic gradient to a linear spin observable. -/
public def spinGradient : spinSpan μ →L[ℝ] Ell2 :=
  LinearMap.mkContinuous
    {toFun := fun F => (constant_gradient hC hspin F).choose
     map_add' := fun F G =>
       eq_of_const_grad hc (constant_gradient hC hspin (F + G)).choose_spec (by
         change (_ , (Lp.constₗ 2 μ ℝ)
           ((constant_gradient hC hspin F).choose + (constant_gradient hC hspin G).choose)) ∈ gradGraph μ
         rw [map_add]
         exact (gradGraph μ).add_mem (constant_gradient hC hspin F).choose_spec
           (constant_gradient hC hspin G).choose_spec)
     map_smul' := fun c F =>
       eq_of_const_grad hc (constant_gradient hC hspin (c • F)).choose_spec (by
         change (_ , (Lp.constₗ 2 μ ℝ) (c • (constant_gradient hC hspin F).choose)) ∈ gradGraph μ
         rw [map_smul]
         exact (gradGraph μ).smul_mem c (constant_gradient hC hspin F).choose_spec)}
    C fun F => by
      change ‖(constant_gradient hC hspin F).choose‖ ≤ C * ‖(F : L2 μ)‖
      simpa only [meanGrad_const] using hC _ _ (constant_gradient hC hspin F).choose_spec

/-- The gradient of an element of the closed spin span is constant. -/
public theorem spinGradient_graph (F : spinSpan μ) :
    ((F : L2 μ), Lp.const 2 μ (spinGradient hc hC hspin F)) ∈ gradGraph μ :=
  (constant_gradient hC hspin F).choose_spec

/-- Projection separates the gradient graph into the spin part and the slow part. -/
public theorem gradient_split {F : L2 μ} {V : VecL2 μ} (h : (F, V) ∈ gradGraph μ) :
    let U := (spinSpan μ).toSubmodule.orthogonalProjectionOnto F
    let u := spinGradient hc hC hspin U
    (F - linearPart μ F, V - Lp.const 2 μ u) ∈ gradGraph μ ∧
      F - linearPart μ F ∈ (spinSpan μ).toSubmoduleᗮ := by
  intro U u
  exact ⟨(gradGraph μ).sub_mem h (spinGradient_graph hc hC hspin U),
    (spinSpan μ).toSubmodule.sub_starProjection_mem_orthogonal F⟩

include hc hC hspin in
/-- The deterministic gradients of linear observables contain all finitely
supported vectors and hence form a dense subspace of counting ℓ². -/
public theorem spinGradient_dense : DenseRange (spinGradient hc hC hspin) := by
  let J := spinGradient hc hC hspin
  have hsingle (x : Site) : lp.single 2 x (1 : ℝ) ∈ LinearMap.range J.toLinearMap := by
    let F := (hspin x).toLp _
    have hF : F ∈ spinSet μ := ⟨x, (hspin x).coeFn_toLp⟩
    let U : spinSpan μ := ⟨F, (Submodule.le_topologicalClosure _)
      (Submodule.subset_span hF)⟩
    exact ⟨U, eq_of_const_grad hc (spinGradient_graph hc hC hspin U) (spin_mem_gradGraph x (hspin x))⟩
  intro f
  apply (Submodule.isClosed_topologicalClosure (LinearMap.range J.toLinearMap)).mem_of_tendsto
    (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) f)
  refine Eventually.of_forall fun s => (Submodule.le_topologicalClosure _) (Submodule.sum_mem _ ?_)
  intro x _
  have hx := (LinearMap.range J.toLinearMap).smul_mem (f x) (hsingle x)
  simpa only [← lp.single_smul, smul_eq_mul, mul_one] using hx

end Phi44.Proofs.MobLim
