module

public import Phi44.Defs.P1b.Gradient
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Slow response to a deterministic vector field

The response solving the shifted centred-gradient form equation with mean-gradient
forcing, as in Step 1 of Theorem E (paper lines 5027–5031).
The coercivity proof is adapted from Phi44/Proofs/P1/Grad/Resolvent.lean.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Phi44.Proofs.MobLim

variable (μ : Measure Field) [IsProbabilityMeasure μ]

private def toL1 : VecL2 μ →L[ℝ] (Field →₁[μ] Ell2) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨v.val, Lp.antitone (by norm_num : (1 : ENNReal) ≤ 2) v.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun v => by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v)
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ENNReal) ≤ 2))

private def mean : VecL2 μ →L[ℝ] Ell2 :=
  (L1.integralCLM (α := Field) (E := Ell2) (μ := μ)).comp (toL1 μ)

private theorem mean_apply (v : VecL2 μ) : mean μ v = meanGrad μ v := by
  change L1.integralCLM (toL1 μ v) = _
  rw [← L1.integral_eq, L1.integral_eq_integral]
  rfl

private def centred : VecL2 μ →L[ℝ] VecL2 μ :=
  ContinuousLinearMap.id ℝ _ - (Lp.constL 2 μ ℝ).comp (mean μ)

private theorem centred_apply (v : VecL2 μ) : centred μ v = centredField μ v := by
  change v - Lp.const 2 μ (mean μ v) = _
  rw [mean_apply]
  rfl

private abbrev Product := WithLp 2 (L2 μ × VecL2 μ)

private def formGraph : Submodule ℝ (Product μ) :=
  (gradGraph μ).comap (WithLp.prodContinuousLinearEquiv 2 ℝ (L2 μ) (VecL2 μ)).toLinearEquiv.toLinearMap ⊓
    (spinSpan μ).toSubmoduleᗮ.comap (WithLp.fstL 2 ℝ (L2 μ) (VecL2 μ)).toLinearMap

omit [IsProbabilityMeasure μ] in
private theorem formGraph_closed : IsClosed (formGraph μ : Set (Product μ)) :=
  ((Submodule.isClosed_topologicalClosure _).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2 μ) (VecL2 μ)).continuous).inter
    ((Submodule.isClosed_orthogonal _).preimage (WithLp.fstL 2 ℝ (L2 μ) (VecL2 μ)).continuous)

private def first : formGraph μ →L[ℝ] L2 μ :=
  (WithLp.fstL 2 ℝ (L2 μ) (VecL2 μ)).comp (formGraph μ).subtypeL

private def second : formGraph μ →L[ℝ] VecL2 μ :=
  (WithLp.sndL 2 ℝ (L2 μ) (VecL2 μ)).comp (formGraph μ).subtypeL

private def pullInner {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (A : E →L[ℝ] H) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.precompR E ((innerSL ℝ).comp A)).flip A

private def form (s : ℝ) : formGraph μ →L[ℝ] formGraph μ →L[ℝ] ℝ :=
  pullInner ((centred μ).comp (second μ)) + s • pullInner (first μ)

private theorem form_apply (s : ℝ) (v w : formGraph μ) :
    form μ s v w = ⟪centredField μ (second μ v), centredField μ (second μ w)⟫_ℝ +
      s * ⟪first μ v, first μ w⟫_ℝ := by
  change ⟪centred μ (second μ v), centred μ (second μ w)⟫_ℝ +
    s * ⟪first μ v, first μ w⟫_ℝ = _
  rw [centred_apply, centred_apply]

private theorem gradient_norm_le (C : ℝ)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)
    (v : formGraph μ) :
    ‖second μ v‖ ≤ ‖centredField μ (second μ v)‖ + C * ‖first μ v‖ := by
  let V := second μ v
  have he : V = centredField μ V + Lp.const 2 μ (meanGrad μ V) :=
    (sub_add_cancel V _).symm
  have hc : ‖Lp.const 2 μ (meanGrad μ V)‖ ≤ ‖meanGrad μ V‖ := by
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one] using
      Lp.norm_const_le (p := 2) (μ := μ) (meanGrad μ V)
  change ‖V‖ ≤ ‖centredField μ V‖ + C * ‖first μ v‖
  calc
    ‖V‖ = ‖centredField μ V + Lp.const 2 μ (meanGrad μ V)‖ := congrArg norm he
    _ ≤ ‖centredField μ V‖ + ‖Lp.const 2 μ (meanGrad μ V)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_right (hc.trans (hC _ _ v.property.1)) _

private theorem form_coercive (C s : ℝ) (hs : 0 < s)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖) :
    IsCoercive (form μ s) := by
  let K := max (1 + 2 * C ^ 2) 2
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let a := min s 1
  have ha : 0 < a := lt_min hs zero_lt_one
  refine ⟨a / K, div_pos ha hK, fun v => ?_⟩
  let f := ‖first μ v‖
  let z := ‖centredField μ (second μ v)‖
  have hv := gradient_norm_le μ C hC v
  have hh : ‖second μ v‖ ^ 2 ≤ (z + C * f) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hn : ‖v‖ ^ 2 = f ^ 2 + ‖second μ v‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 v.val
  have hk : ‖v‖ ^ 2 ≤ K * (f ^ 2 + z ^ 2) := calc
    ‖v‖ ^ 2 ≤ (1 + 2 * C ^ 2) * f ^ 2 + 2 * z ^ 2 := by
      rw [hn]
      nlinarith only [hh, sq_nonneg (z - C * f)]
    _ ≤ K * (f ^ 2 + z ^ 2) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  rw [form_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  change a / K * ‖v‖ * ‖v‖ ≤ z ^ 2 + s * f ^ 2
  calc
    a / K * ‖v‖ * ‖v‖ = (a / K) * ‖v‖ ^ 2 := by ring
    _ ≤ (a / K) * (K * (f ^ 2 + z ^ 2)) := mul_le_mul_of_nonneg_left hk (div_pos ha hK).le
    _ = a * (f ^ 2 + z ^ 2) := by field_simp
    _ ≤ _ := by
      rw [mul_add, add_comm]
      exact add_le_add (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (min_le_right s 1) (sq_nonneg z))
        (mul_le_mul_of_nonneg_right (min_le_left s 1) (sq_nonneg f))

variable {μ}

private def formSolution {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hc : IsCoercive B) (A : E →L[ℝ] H) : H →L[ℝ] E :=
  hc.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp A.adjoint

private theorem formSolution_apply {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hc : IsCoercive B) (A : E →L[ℝ] H) (f : H) (w : E) :
    B (formSolution hc A f) w = ⟪f, A w⟫_ℝ := by
  let e := hc.continuousLinearEquivOfBilin
  change B (e.symm (A.adjoint f)) w = _
  calc
    _ = ⟪e (e.symm (A.adjoint f)), w⟫_ℝ := (hc.continuousLinearEquivOfBilin_apply _ _).symm
    _ = ⟪A.adjoint f, w⟫_ℝ := congrArg (fun u => ⟪u, w⟫_ℝ) (e.apply_symm_apply _)
    _ = _ := A.adjoint_inner_left w f

private def responseInGraph {C s : ℝ} (hs : 0 < s)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖) :
    Ell2 →L[ℝ] formGraph μ := by
  let : CompleteSpace (formGraph μ) := (formGraph_closed μ).completeSpace_coe
  exact formSolution (form_coercive μ C s hs hC) ((mean μ).comp (second μ))

private theorem responseInGraph_apply {C s : ℝ} (hs : 0 < s)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)
    (f : Ell2) (w : formGraph μ) :
    form μ s (responseInGraph hs hC f) w = ⟪f, meanGrad μ (second μ w)⟫_ℝ := by
  let : CompleteSpace (formGraph μ) := (formGraph_closed μ).completeSpace_coe
  rw [← mean_apply]
  exact formSolution_apply (form_coercive μ C s hs hC) ((mean μ).comp (second μ)) f w

/-- The slow response (B + s)⁻¹ E* applied to a deterministic vector, as an
observable paired with its gradient. -/
public def slowResponseGraph {C s : ℝ} (hs : 0 < s)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖) :
    Ell2 →L[ℝ] (L2 μ × VecL2 μ) :=
  ((first μ).prod (second μ)).comp (responseInGraph hs hC)

/-- Form equation and domain membership for the response. -/
public theorem slowResponseGraph_spec {C s : ℝ} (hs : 0 < s)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)
    (f : Ell2) :
    let r := slowResponseGraph hs hC f
    r ∈ gradGraph μ ∧ r.1 ∈ (spinSpan μ).toSubmoduleᗮ ∧
      ∀ G W, (G, W) ∈ gradGraph μ → G ∈ (spinSpan μ).toSubmoduleᗮ →
        ⟪centredField μ r.2, centredField μ W⟫_ℝ + s * ⟪r.1, G⟫_ℝ = ⟪f, meanGrad μ W⟫_ℝ := by
  intro r
  let v := responseInGraph hs hC f
  refine ⟨v.property.1, v.property.2, fun G W hG hperp => ?_⟩
  let w : formGraph μ := ⟨WithLp.toLp 2 (G, W), hG, hperp⟩
  have he := responseInGraph_apply hs hC f w
  rw [form_apply] at he
  exact he

/-- The mean-gradient compression N_s = E (B + s)⁻¹ E*. -/
public def slowCompression {C s : ℝ} (hs : 0 < s)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖) :
    Ell2 →L[ℝ] Ell2 :=
  ((mean μ).comp (second μ)).comp (responseInGraph hs hC)

/-- The compression takes the mean of the gradient of the slow response. -/
public theorem slowCompression_apply {C s : ℝ} (hs : 0 < s)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖) (f : Ell2) :
    slowCompression hs hC f = meanGrad μ (slowResponseGraph hs hC f).2 :=
  mean_apply μ _

/-- Positivity of the compression. -/
public theorem slowCompression_nonneg {C s : ℝ} (hs : 0 < s)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖) (f : Ell2) :
    0 ≤ ⟪f, slowCompression hs hC f⟫_ℝ := by
  let r := slowResponseGraph hs hC f
  obtain ⟨hgrad, hperp, h⟩ := slowResponseGraph_spec hs hC f
  rw [slowCompression_apply, ← h r.1 r.2 hgrad hperp, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hs.le (sq_nonneg _))

/-- The compression is symmetric by symmetry of the shifted form. -/
public theorem slowCompression_symmetric {C s : ℝ} (hs : 0 < s)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖) (f g : Ell2) :
    ⟪f, slowCompression hs hC g⟫_ℝ = ⟪slowCompression hs hC f, g⟫_ℝ := by
  let r := slowResponseGraph hs hC f
  let t := slowResponseGraph hs hC g
  obtain ⟨hr, hrperp, h⟩ := slowResponseGraph_spec hs hC f
  obtain ⟨ht, htperp, h'⟩ := slowResponseGraph_spec hs hC g
  rw [real_inner_comm g, slowCompression_apply, slowCompression_apply,
    ← h t.1 t.2 ht htperp, ← h' r.1 r.2 hr hrperp, real_inner_comm (centredField μ r.2),
    real_inner_comm r.1]

/-- Identity plus the mean-gradient compression, with its unit coercivity. -/
public def spinEnergyResponse {C s : ℝ} (hs : 0 < s)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖) : Ell2 →L[ℝ] Ell2 :=
  ContinuousLinearMap.id ℝ Ell2 + slowCompression hs hC

/-- The shifted response is the sum of the identity and the slow compression. -/
public theorem spinEnergyResponse_apply {C s : ℝ} (hs : 0 < s)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖) (f : Ell2) :
    spinEnergyResponse hs hC f = f + slowCompression hs hC f := by
  unfold spinEnergyResponse
  rfl

private def spinEnergyBilin (A : Ell2 →L[ℝ] Ell2) : Ell2 →L[ℝ] Ell2 →L[ℝ] ℝ :=
  (innerSL ℝ).comp A

private theorem spinEnergyBilin_coercive {C s : ℝ} (hs : 0 < s)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖) :
    IsCoercive (spinEnergyBilin (spinEnergyResponse hs hC)) := by
  refine ⟨1, zero_lt_one, fun v => ?_⟩
  change 1 * ‖v‖ * ‖v‖ ≤ ⟪v + slowCompression hs hC v, v⟫_ℝ
  rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm v (slowCompression hs hC v), one_mul, ← sq]
  exact le_add_of_nonneg_right (slowCompression_nonneg hs hC v)

/-- Inverse of identity plus the mean-gradient compression. -/
public def spinEnergyInv {C s : ℝ} (hs : 0 < s)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖) : Ell2 →L[ℝ] Ell2 :=
  formSolution (spinEnergyBilin_coercive hs hC) (ContinuousLinearMap.id ℝ Ell2)

/-- The inverse gives the unique vector solving the shifted spin-energy equation. -/
public theorem spinEnergyResponse_inv {C s : ℝ} (hs : 0 < s)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖) (f : Ell2) :
    spinEnergyResponse hs hC (spinEnergyInv hs hC f) = f := by
  apply ext_inner_right ℝ
  intro w
  exact formSolution_apply (spinEnergyBilin_coercive hs hC) (ContinuousLinearMap.id ℝ Ell2) f w

/-- The inverse also undoes the shifted spin-energy response on its range. -/
public theorem spinEnergyInv_response {C s : ℝ} (hs : 0 < s)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖) (f : Ell2) :
    spinEnergyInv hs hC (spinEnergyResponse hs hC f) = f := by
  have hh (u : Ell2) : ‖u‖ ^ 2 ≤ ⟪spinEnergyResponse hs hC u, u⟫_ℝ := by
    change ‖u‖ ^ 2 ≤ ⟪u + slowCompression hs hC u, u⟫_ℝ
    rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm u (slowCompression hs hC u)]
    exact le_add_of_nonneg_right (slowCompression_nonneg hs hC u)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have he := hh (spinEnergyInv hs hC (spinEnergyResponse hs hC f) - f)
  rw [map_sub, spinEnergyResponse_inv, sub_self, inner_zero_left] at he
  have hn := norm_nonneg (spinEnergyInv hs hC (spinEnergyResponse hs hC f) - f)
  nlinarith only [he, hn]

end Phi44.Proofs.MobLim
