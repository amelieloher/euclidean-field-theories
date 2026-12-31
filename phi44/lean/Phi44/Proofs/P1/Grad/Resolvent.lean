module

public import Phi44.Defs.P1b.Gradient
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The coercive variational problem for the slow form (paper, lines 247–251). -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Phi44.Proofs.Grad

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

private theorem solve_coercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : E →L[ℝ] H) {B : E →L[ℝ] E →L[ℝ] ℝ} (hc : IsCoercive B) (u : H) :
    ∃! v : E, ∀ w : E, B v w = ⟪u, A w⟫_ℝ := by
  let e := hc.continuousLinearEquivOfBilin
  let u' := A.adjoint u
  let v := e.symm u'
  have he (w : E) : B v w = ⟪u, A w⟫_ℝ := by
    calc
      B v w = ⟪e v, w⟫_ℝ := (hc.continuousLinearEquivOfBilin_apply v w).symm
      _ = ⟪u', w⟫_ℝ := congrArg (fun x => ⟪x, w⟫_ℝ) (e.apply_symm_apply u')
      _ = ⟪u, A w⟫_ℝ := A.adjoint_inner_left w u
  refine ⟨v, he, fun p hp => e.injective (ext_inner_right ℝ fun w => ?_)⟩
  exact (hc.continuousLinearEquivOfBilin_apply p w).trans
    ((hp w).trans ((he w).symm.trans (hc.continuousLinearEquivOfBilin_apply v w).symm))

private theorem variational_solution (C : ℝ)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)
    (s : ℝ) (hs : 0 < s) (U : L2 μ) :
    ∃! v : formGraph μ, ∀ w : formGraph μ, form μ s v w = ⟪U, first μ w⟫_ℝ := by
  let : CompleteSpace (formGraph μ) := (formGraph_closed μ).completeSpace_coe
  have hc : IsCoercive (form μ s) := form_coercive μ C s hs hC
  exact solve_coercive (E := formGraph μ) (H := L2 μ) (B := form μ s) (first μ) hc U

private theorem operator_equation (s : ℝ) (U : L2 μ) (p : formGraph μ)
    (hp : ∀ w : formGraph μ, form μ s p w = ⟪U, first μ w⟫_ℝ)
    (hd : (slowFormDomain μ).topologicalClosure = (spinSpan μ).toSubmoduleᗮ)
    (hU : U ∈ (spinSpan μ).toSubmoduleᗮ) :
    SlowOperatorApply μ (first μ p) (U - s • first μ p) := by
  refine ⟨p.property.2, ?_, second μ p, p.property.1, ?_⟩
  · rw [hd]
    exact Submodule.sub_mem _ hU (Submodule.smul_mem _ _ p.property.2)
  · intro G W hGW hG
    let w : formGraph μ := ⟨WithLp.toLp 2 (G, W), hGW, hG⟩
    have h := hp w
    rw [form_apply] at h
    change ⟪centredField μ (second μ p), centredField μ W⟫_ℝ + s * ⟪first μ p, G⟫_ℝ =
      ⟪U, G⟫_ℝ at h
    rw [inner_sub_left, real_inner_smul_left]
    linarith only [h]

private theorem variational_of_operator (s : ℝ) (U F H : L2 μ)
    (hH : SlowOperatorApply μ F H) (heq : H + s • F = U) :
    ∃ p : formGraph μ, first μ p = F ∧
      ∀ w : formGraph μ, form μ s p w = ⟪U, first μ w⟫_ℝ := by
  obtain ⟨hF, _, V, hV, ha⟩ := hH
  let p : formGraph μ := ⟨WithLp.toLp 2 (F, V), hV, hF⟩
  refine ⟨p, rfl, fun w => ?_⟩
  rw [form_apply]
  change ⟪centredField μ V, centredField μ (second μ w)⟫_ℝ +
    s * ⟪F, first μ w⟫_ℝ = _
  have hw := ha (first μ w) (second μ w) w.property.1 w.property.2
  rw [hw, ← heq, inner_add_left, real_inner_smul_left]

/-- The variational equation on the closed gradient graph gives the slow resolvent. -/
public theorem slow_resolvent (C : ℝ)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)
    (hd : (slowFormDomain μ).topologicalClosure = (spinSpan μ).toSubmoduleᗮ)
    (s : ℝ) (hs : 0 < s) (U : L2 μ) (hU : U ∈ (spinSpan μ).toSubmoduleᗮ) :
    ∃! F : L2 μ, ∃ H : L2 μ, SlowOperatorApply μ F H ∧ H + s • F = U := by
  obtain ⟨v, hv, huniq⟩ := variational_solution μ C hC s hs U
  refine ⟨first μ v, ⟨U - s • first μ v, operator_equation μ s U v hv hd hU,
    sub_add_cancel _ _⟩, ?_⟩
  rintro F ⟨H, hH, heq⟩
  obtain ⟨p, rfl, hp⟩ := variational_of_operator μ s U F H hH heq
  exact congrArg (first μ) (huniq p hp)

end Phi44.Proofs.Grad
