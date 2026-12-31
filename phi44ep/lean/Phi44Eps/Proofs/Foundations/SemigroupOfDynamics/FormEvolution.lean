module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
public import Phi44Eps.Proofs.Foundations.Semigroup.Resolvent
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# A weak evolution in the form domain, seen through the resolvent

Let `(u(t), V(t))` be a curve in the closed graph of `κ^{-1/2} B ∂`, with `V` bounded on bounded intervals, and let `d/dt ⟨F, u(t)⟩ = -κ ⟨κ^{-1/2} B ∂F, V(t)⟩` for every test function `F`. The equation extends to
the closed graph, since the derivatives converge uniformly for bounded times. For the pair of `R h`, `R = κ(κ - 𝓛)⁻¹`, the equation of the resolvent turns the right side into `-κ ⟨h - R h, u(t)⟩`.

Background for paper `paper/phi44eps.tex`, lines 5673, 5831, 8106.
-/

public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Matrix

namespace Phi44Eps.Proofs.SemigroupOfDynamics

variable {X : Type*} [Fintype X] [DecidableEq X] {B : Matrix X X ℝ} {μ : Measure (X → ℝ)} {κ : ℝ}

/-! ### The equation of the resolvent -/

/-- The second component of the pair of `R h` in the closed graph. -/
private noncomputable def resolventGrad (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) (κ : ℝ) (h : Lp ℝ 2 μ) : Lp (EuclideanSpace ℝ X) 2 μ :=
  ((formGraph B μ κ).starProjection (WithLp.toLp 2 (h, 0))).snd

private theorem resolvent_mem (h : Lp ℝ 2 μ) : WithLp.toLp 2 (Semigroup.resolventCLM B μ κ h, resolventGrad B μ κ h) ∈ formGraph B μ κ :=
  Submodule.starProjection_apply_mem (formGraph B μ κ) (WithLp.toLp 2 (h, 0))

private theorem resolvent_orthogonal (h : Lp ℝ 2 μ) {p : GraphSpace μ} (hp : p ∈ formGraph B μ κ) :
    ⟪h - Semigroup.resolventCLM B μ κ h, p.fst⟫_ℝ = ⟪resolventGrad B μ κ h, p.snd⟫_ℝ := by
  have e := Submodule.starProjection_inner_eq_zero (K := formGraph B μ κ) (WithLp.toLp 2 (h, 0)) p hp
  rw [WithLp.prod_inner_apply] at e
  change ⟪h - Semigroup.resolventCLM B μ κ h, p.fst⟫_ℝ + ⟪0 - resolventGrad B μ κ h, p.snd⟫_ℝ = 0 at e
  rw [zero_sub, inner_neg_left] at e
  exact add_neg_eq_zero.1 e

/-- `⟨R h, h - R h⟩ ≥ 0`. -/
theorem inner_resolvent_nonneg (h : Lp ℝ 2 μ) : 0 ≤ ⟪Semigroup.resolventCLM B μ κ h, h - Semigroup.resolventCLM B μ κ h⟫_ℝ := by
  rw [real_inner_comm]
  exact (resolvent_orthogonal h (resolvent_mem h)).symm ▸ real_inner_self_nonneg

/-! ### The closed graph for a general mobility -/

private noncomputable def mobilityMap (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) (c : ℝ) : GraphSpace μ →L[ℝ] GraphSpace μ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ X) 2 μ)).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ X) 2 μ)).prod
      ((c • (Matrix.toEuclideanCLM (n := X) (𝕜 := ℝ) B).compLpL 2 μ).comp (WithLp.sndL 2 ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ X) 2 μ))))

/-- The class of `c B V`. -/
noncomputable def mobility (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) (c : ℝ) : Lp (EuclideanSpace ℝ X) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ X) 2 μ :=
  c • (Matrix.toEuclideanCLM (n := X) (𝕜 := ℝ) B).compLpL 2 μ

theorem coeFn_mobility (c : ℝ) (V : Lp (EuclideanSpace ℝ X) 2 μ) : mobility B μ c V =ᵐ[μ] fun φ => WithLp.toLp 2 (c • (B *ᵥ (V φ).ofLp)) := by
  have h1 : mobility B μ c V = c • (Matrix.toEuclideanCLM (n := X) (𝕜 := ℝ) B).compLpL 2 μ V := rfl
  rw [h1]
  filter_upwards [Lp.coeFn_smul c ((Matrix.toEuclideanCLM (n := X) (𝕜 := ℝ) B).compLpL 2 μ V), (Matrix.toEuclideanCLM (n := X) (𝕜 := ℝ) B).coeFn_compLpL V] with φ h2 h3
  rw [h2, Pi.smul_apply, h3]
  rfl

/-- A pair in the form domain gives a pair in the closed graph of `κ^{-1/2} B ∂`. -/
theorem mem_formGraph_of_inFormDomain {f : Lp ℝ 2 μ} {V : Lp (EuclideanSpace ℝ X) 2 μ} (h : InFormDomain μ f V) : WithLp.toLp 2 (f, mobility B μ (√κ)⁻¹ V) ∈ formGraph B μ κ := by
  have hle : formGraph (1 : Matrix X X ℝ) μ 1 ≤ (formGraph B μ κ).comap (mobilityMap B μ (√κ)⁻¹).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) ((Submodule.isClosed_topologicalClosure _).preimage (mobilityMap B μ (√κ)⁻¹).continuous)
    rintro q ⟨F, h₁, h₂⟩
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨F, h₁, ?_⟩)
    change (mobility B μ (√κ)⁻¹ q.snd : (X → ℝ) → EuclideanSpace ℝ X) =ᵐ[μ] _
    filter_upwards [coeFn_mobility (B := B) (√κ)⁻¹ q.snd, h₂] with φ h₃ h₄
    rw [h₃, h₄]
    simp
  exact hle h

/-! ### The evolution -/

/-- The equation for the test functions extends to the closed graph. -/
private theorem hasDerivAt_of_mem_formGraph {u : ℝ → Lp ℝ 2 μ} {V : ℝ → Lp (EuclideanSpace ℝ X) 2 μ} (hV : ∀ T : ℝ, ∃ C : ℝ, ∀ t, 0 < t → t < T → ‖V t‖ ≤ C)
    (hd : ∀ q ∈ testGraph B μ κ, ∀ t : ℝ, 0 < t → HasDerivAt (fun s => ⟪q.fst, u s⟫_ℝ) (-κ * ⟪q.snd, V t⟫_ℝ) t) {q : GraphSpace μ} (hq : q ∈ formGraph B μ κ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ⟪q.fst, u s⟫_ℝ) (-κ * ⟪q.snd, V t⟫_ℝ) t := by
  have hspan : ∀ q ∈ Submodule.span ℝ (testGraph B μ κ), ∀ t : ℝ, 0 < t → HasDerivAt (fun s => ⟪q.fst, u s⟫_ℝ) (-κ * ⟪q.snd, V t⟫_ℝ) t := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hq => exact hd q hq
    | zero =>
      intro t _
      simpa using hasDerivAt_const t (0 : ℝ)
    | add a b _ _ ha hb =>
      intro t ht
      have h := (ha t ht).add (hb t ht)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      · rw [WithLp.add_snd, inner_add_left]
        ring
      · simp only [WithLp.add_fst, inner_add_left, Pi.add_apply]
    | smul c a _ ha =>
      intro t ht
      have h := (ha t ht).const_mul c
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      · rw [WithLp.smul_snd, real_inner_smul_left]
        ring
      · simp only [WithLp.smul_fst, real_inner_smul_left]
  rw [formGraph, ← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at hq
  obtain ⟨a, ha, hlim⟩ := hq
  obtain ⟨C, hC⟩ := hV (t + 1)
  have h1 : Tendsto (fun n => (a n).fst) atTop (𝓝 q.fst) := ((WithLp.fstL 2 ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ X) 2 μ)).continuous.tendsto q).comp hlim
  have h2 : Tendsto (fun n => (a n).snd) atTop (𝓝 q.snd) := ((WithLp.sndL 2 ℝ (Lp ℝ 2 μ) (Lp (EuclideanSpace ℝ X) 2 μ)).continuous.tendsto q).comp hlim
  refine hasDerivAt_of_tendstoUniformlyOn (l := atTop) (s := Ioo 0 (t + 1)) isOpen_Ioo (f := fun n s => ⟪(a n).fst, u s⟫_ℝ) (f' := fun n s => -κ * ⟪(a n).snd, V s⟫_ℝ)
    (g' := fun s => -κ * ⟪q.snd, V s⟫_ℝ) ?_ (Eventually.of_forall fun n s hs => hspan _ (ha n) s hs.1) (fun s _ => h1.inner tendsto_const_nhds) ⟨ht, lt_add_one t⟩
  refine Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_
  have h3 : Tendsto (fun n => |κ| * (‖q.snd - (a n).snd‖ * C)) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := q.snd)).sub h2).norm.mul_const C).const_mul |κ|
    simpa using h
  filter_upwards [h3.eventually_lt_const hδ] with n hn s hs
  refine lt_of_le_of_lt ?_ hn
  rw [Real.dist_eq, ← mul_sub, ← inner_sub_left, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC s hs.1 hs.2) (norm_nonneg _))) (abs_nonneg _)

/-- A weak evolution in the closed graph satisfies `d/dt ⟨R h, u(t)⟩ = -κ ⟨h - R h, u(t)⟩`. -/
theorem hasDerivAt_inner_resolvent {u : ℝ → Lp ℝ 2 μ} {V : ℝ → Lp (EuclideanSpace ℝ X) 2 μ} (hV : ∀ T : ℝ, ∃ C : ℝ, ∀ t, 0 < t → t < T → ‖V t‖ ≤ C)
    (hmem : ∀ t, WithLp.toLp 2 (u t, V t) ∈ formGraph B μ κ)
    (hd : ∀ q ∈ testGraph B μ κ, ∀ t : ℝ, 0 < t → HasDerivAt (fun s => ⟪q.fst, u s⟫_ℝ) (-κ * ⟪q.snd, V t⟫_ℝ) t) (h : Lp ℝ 2 μ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ⟪Semigroup.resolventCLM B μ κ h, u s⟫_ℝ) (-κ * ⟪h - Semigroup.resolventCLM B μ κ h, u t⟫_ℝ) t := by
  have e := resolvent_orthogonal h (hmem t)
  change ⟪h - Semigroup.resolventCLM B μ κ h, u t⟫_ℝ = ⟪resolventGrad B μ κ h, V t⟫_ℝ at e
  rw [e]
  exact hasDerivAt_of_mem_formGraph hV hd (resolvent_mem h) ht

end Phi44Eps.Proofs.SemigroupOfDynamics
