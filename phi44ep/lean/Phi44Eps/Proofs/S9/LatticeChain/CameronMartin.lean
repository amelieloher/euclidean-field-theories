module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# The shift of a centred Gaussian process by an element of its span (Cameron and Martin)

Let `g` be a centred Gaussian process and `X` an element of the linear span of its values in `L²(P)`. Under the density `exp (X - E[X²]/2)` every finite family `(g t)_{t ∈ J}` has the
law of the family `(g t + E[g t X])_{t ∈ J}` under `P` (`map_restrict_add_covariance`). This is used for the noise of the observations in place of the density of `h_r` given the field
(paper `paper/phi44eps.tex`, line 2984), because on `ℤ³` that density does not exist. Ported from the formalization of the KPZ papers, `KPZ/Proofs/Foundations/Maps/CameronMartinFinite.lean`.
-/

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal RealInnerProductSpace

namespace Phi44Eps.Proofs.LatticeChain

variable {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : T → Ω → ℝ} {X : Ω → ℝ}

/-- The linear span in `L²(P)` of the values of the process `g`. -/
public def valueSpan (g : T → Ω → ℝ) (P : Measure Ω) : Submodule ℝ (Lp ℝ 2 P) :=
  Submodule.span ℝ {Z : Lp ℝ 2 P | ∃ t, (Z : Ω → ℝ) =ᵐ[P] g t}

/-- The values of the process lie in its span. -/
public theorem toLp_mem_valueSpan {t : T} (ht : MemLp (g t) 2 P) :
    ht.toLp (g t) ∈ valueSpan g P :=
  Submodule.subset_span ⟨t, ht.coeFn_toLp⟩

private theorem norm_toLp_sq (hX : MemLp X 2 P) :
    ‖hX.toLp X‖ ^ 2 = ∫ ω, X ω ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hX.coeFn_toLp] with ω hω
  simp [hω, pow_two]

private theorem charFun_of_mem_span (hg : IsGaussianProcess g P)
    (hg0 : ∀ t, ∫ ω, g t ω ∂P = 0) {Z : Lp ℝ 2 P} (hZ : Z ∈ valueSpan g P) (u : ℝ) :
    ∫ ω, cexp ((u * Z ω : ℝ) * I) ∂P = cexp (-(u ^ 2 * ‖Z‖ ^ 2 / 2 : ℝ)) := by
  have := hg.isProbabilityMeasure
  have hrep : ∃ c : T →₀ ℝ, (Z : Ω → ℝ) =ᵐ[P] fun ω ↦ ∑ t ∈ c.support, c t * g t ω := by
    suffices ∃ c : T →₀ ℝ, (Z : Ω → ℝ) =ᵐ[P] fun ω ↦ c.sum fun t a ↦ a * g t ω from this
    induction hZ using Submodule.span_induction with
    | mem Y hY =>
        obtain ⟨t, ht⟩ := hY
        exact ⟨Finsupp.single t 1, ht.trans (.of_forall fun ω ↦ by simp)⟩
    | zero => exact ⟨0, (Lp.coeFn_zero ℝ 2 P).trans (.of_forall fun ω ↦ by simp)⟩
    | add Y₁ Y₂ _ _ h₁ h₂ =>
        classical
        obtain ⟨c₁, h₁⟩ := h₁
        obtain ⟨c₂, h₂⟩ := h₂
        refine ⟨c₁ + c₂, (Lp.coeFn_add Y₁ Y₂).trans ?_⟩
        filter_upwards [h₁, h₂] with ω e₁ e₂
        rw [Pi.add_apply, e₁, e₂, Finsupp.sum_add_index' (by simp) (by intros; ring)]
    | smul a Y _ h =>
        obtain ⟨c, h⟩ := h
        refine ⟨a • c, (Lp.coeFn_smul a Y).trans ?_⟩
        filter_upwards [h] with ω e
        rw [Pi.smul_apply, e, Finsupp.sum_smul_index (by simp), smul_eq_mul, Finsupp.mul_sum]
        simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := hrep
  let L : (c.support → ℝ) →L[ℝ] ℝ := ∑ t : c.support, c t • ContinuousLinearMap.proj t
  have hL : (fun ω ↦ L (c.support.restrict (g · ω))) =
      fun ω ↦ ∑ t ∈ c.support, c t * g t ω := by
    funext ω
    simp only [L, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, Finset.restrict_def, smul_eq_mul]
    exact Finset.sum_coe_sort c.support fun t ↦ c t * g t ω
  have hG : HasGaussianLaw (Z : Ω → ℝ) P :=
    (((hg.hasGaussianLaw c.support).map L).congr (Y := (Z : Ω → ℝ))
      (by rw [Function.comp_def, hL]; exact hc.symm))
  have h0 : ∫ ω, Z ω ∂P = 0 := by
    rw [integral_congr_ae hc, integral_finsetSum]
    · exact Finset.sum_eq_zero fun t _ ↦ by rw [integral_const_mul, hg0, mul_zero]
    · exact fun t _ ↦ ((hg.hasGaussianLaw_eval t).integrable).const_mul _
  have hvar : Var[(Z : Ω → ℝ); P] = ‖Z‖ ^ 2 := by
    rw [variance_of_integral_eq_zero (Lp.aestronglyMeasurable Z).aemeasurable h0,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (.of_forall fun ω ↦ by simp [pow_two])
  have h1 : ∫ ω, cexp ((u * Z ω : ℝ) * I) ∂P = charFun (P.map Z) u := by
    rw [charFun_apply_real, integral_map (Lp.aestronglyMeasurable Z).aemeasurable (by fun_prop)]
    simp
  rw [h1, hG.map_eq_gaussianReal, h0, hvar, charFun_gaussianReal,
    Real.coe_toNNReal _ (sq_nonneg _)]
  congr 1
  push_cast
  ring

private theorem hasLaw_of_mem_span (hg : IsGaussianProcess g P)
    (hg0 : ∀ t, ∫ ω, g t ω ∂P = 0) {Z : Lp ℝ 2 P} (hZ : Z ∈ valueSpan g P) :
    HasLaw (Z : Ω → ℝ) (gaussianReal 0 (‖Z‖₊ ^ 2)) P := by
  have := hg.isProbabilityMeasure
  have hm : AEMeasurable (Z : Ω → ℝ) P := (Lp.aestronglyMeasurable Z).aemeasurable
  refine ⟨hm, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  have h1 : charFun (P.map Z) u = ∫ ω, cexp ((u * Z ω : ℝ) * I) ∂P := by
    rw [charFun_apply_real, integral_map hm (by fun_prop)]
    simp
  rw [h1, charFun_of_mem_span hg hg0 hZ u, charFun_gaussianReal]
  congr 1
  simp only [NNReal.coe_pow, coe_nnnorm]
  push_cast
  ring

private theorem hasGaussianLaw_prod (hg : IsGaussianProcess g P) (hg0 : ∀ t, ∫ ω, g t ω ∂P = 0)
    {Z W : Lp ℝ 2 P} (hZ : Z ∈ valueSpan g P) (hW : W ∈ valueSpan g P) :
    HasGaussianLaw (fun ω ↦ (Z ω, W ω)) P := by
  have hm : AEMeasurable (fun ω ↦ (Z ω, W ω)) P :=
    (Lp.aestronglyMeasurable Z).aemeasurable.prodMk (Lp.aestronglyMeasurable W).aemeasurable
  refine { aemeasurable := hm, isGaussian_map := isGaussian_of_map_eq_gaussianReal fun L ↦ ?_ }
  set Y : Lp ℝ 2 P := L (1, 0) • Z + L (0, 1) • W with hY
  have hYm : Y ∈ valueSpan g P :=
    add_mem (Submodule.smul_mem _ _ hZ) (Submodule.smul_mem _ _ hW)
  refine ⟨0, ‖Y‖₊ ^ 2, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable hm,
    ← (hasLaw_of_mem_span hg hg0 hYm).map_eq]
  refine Measure.map_congr ?_
  filter_upwards [Lp.coeFn_add (L (1, 0) • Z) (L (0, 1) • W), Lp.coeFn_smul (L (1, 0)) Z,
    Lp.coeFn_smul (L (0, 1)) W] with ω h1 h2 h3
  have hsplit : (Z ω, W ω) = Z ω • ((1, 0) : ℝ × ℝ) + W ω • ((0, 1) : ℝ × ℝ) := by
    simp
  rw [Function.comp_apply, hsplit, map_add, map_smul, map_smul, hY, h1, Pi.add_apply, h2, h3]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem integral_cexp (hg : IsGaussianProcess g P)
    (hg0 : ∀ t, ∫ ω, g t ω ∂P = 0) {Z Y : Lp ℝ 2 P} (hZ : Z ∈ valueSpan g P)
    (hY : Y ∈ valueSpan g P) :
    ∫ ω, cexp (Z ω * I + Y ω) ∂P
      = cexp (-(‖Z‖ ^ 2 : ℝ) / 2 + (⟪Z, Y⟫ : ℝ) * I + (‖Y‖ ^ 2 : ℝ) / 2) := by
  have := hg.isProbabilityMeasure
  set k : ℝ := ⟪Z, Y⟫ / ‖Y‖ ^ 2 with hk
  set W : Lp ℝ 2 P := Z - k • Y with hW
  have hWm : W ∈ valueSpan g P := sub_mem hZ (Submodule.smul_mem _ _ hY)
  have hkY : k * ‖Y‖ ^ 2 = ⟪Z, Y⟫ := by
    rcases eq_or_ne Y 0 with h | h
    · simp [h]
    · exact div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.2 h))
  have horth : ⟪W, Y⟫ = 0 := by
    rw [hW, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hkY, sub_self]
  have hnorm : ‖Z‖ ^ 2 = ‖W‖ ^ 2 + k ^ 2 * ‖Y‖ ^ 2 := by
    have : Z = W + k • Y := by rw [hW, sub_add_cancel]
    rw [this, norm_add_sq_real, real_inner_smul_right, horth, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  have hWl := hasLaw_of_mem_span hg hg0 hWm
  have hYl := hasLaw_of_mem_span hg hg0 hY
  have h0 : ∀ V : Lp ℝ 2 P, V ∈ valueSpan g P → ∫ ω, V ω ∂P = 0 := fun V hV ↦ by
    rw [(hasLaw_of_mem_span hg hg0 hV).integral_eq, integral_id_gaussianReal]
  have hcov : cov[(W : Ω → ℝ), (Y : Ω → ℝ); P] = 0 := by
    rw [covariance_eq_sub (Lp.memLp W) (Lp.memLp Y), h0 W hWm, zero_mul, sub_zero, ← horth,
      L2.inner_def]
    exact integral_congr_ae (.of_forall fun ω ↦ by simp [mul_comm])
  have hind : IndepFun (W : Ω → ℝ) (Y : Ω → ℝ) P :=
    (hasGaussianLaw_prod hg hg0 hWm hY).indepFun_of_covariance_eq_zero hcov
  have hsplit : ∫ ω, cexp (Z ω * I + Y ω) ∂P
      = (∫ ω, cexp (W ω * I) ∂P) * ∫ ω, cexp ((1 + k * I) * Y ω) ∂P := by
    have hae : (fun ω ↦ cexp (Z ω * I + Y ω)) =ᵐ[P]
        fun ω ↦ cexp (W ω * I) * cexp ((1 + k * I) * Y ω) := by
      filter_upwards [Lp.coeFn_sub Z (k • Y), Lp.coeFn_smul k Y] with ω h1 h2
      rw [← Complex.exp_add, hW, h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]
      congr 1
      push_cast
      ring
    rw [integral_congr_ae hae]
    refine IndepFun.integral_fun_mul_eq_mul_integral
      (hind.comp (φ := fun a : ℝ ↦ cexp (a * I)) (ψ := fun a : ℝ ↦ cexp ((1 + k * I) * a))
        (by fun_prop) (by fun_prop)) ?_ ?_
    · exact (by fun_prop : Continuous fun a : ℝ ↦ cexp (a * I)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable W)
    · exact (by fun_prop : Continuous fun a : ℝ ↦ cexp ((1 + k * I) * a)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable Y)
  have h1 : ∫ ω, cexp (W ω * I) ∂P = cexp (-(‖W‖ ^ 2 : ℝ) / 2) := by
    have := complexMGF_gaussianReal hWl I
    simp only [complexMGF] at this
    simp_rw [mul_comm ((W _ : ℝ) : ℂ) I]
    rw [this]
    congr 1
    simp only [NNReal.coe_pow, coe_nnnorm, ofReal_zero, mul_zero, zero_add, I_sq]
    ring
  have h2 : ∫ ω, cexp ((1 + k * I) * Y ω) ∂P
      = cexp ((‖Y‖ ^ 2 : ℝ) * (1 + k * I) ^ 2 / 2) := by
    have := complexMGF_gaussianReal hYl (1 + k * I)
    simp only [complexMGF] at this
    rw [this]
    congr 1
    simp only [NNReal.coe_pow, coe_nnnorm, ofReal_zero, mul_zero, zero_add]
  rw [hsplit, h1, h2, ← Complex.exp_add, hnorm, ← hkY]
  congr 1
  push_cast
  linear_combination ((‖Y‖ : ℂ) ^ 2 * (k : ℂ) ^ 2 / 2) * I_sq

/-- **Cameron–Martin, finite families.** For a centred Gaussian process `g` with measurable
variables and `X` in the span of its values, the finite family `(g t + E[g t X])_{t ∈ J}` under
`P` has the law of `(g t)_{t ∈ J}` under the density `exp (X - E[X²]/2)`. -/
public theorem map_restrict_add_covariance (hg : IsGaussianProcess g P)
    (hg0 : ∀ t, ∫ ω, g t ω ∂P = 0) (hgm : ∀ t, Measurable (g t)) (hX : MemLp X 2 P)
    (hXg : hX.toLp X ∈ valueSpan g P) (J : Finset T) :
    P.map (fun ω ↦ J.restrict fun t ↦ g t ω + ∫ ω', g t ω' * X ω' ∂P)
      = (P.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (X ω - (∫ ω', X ω' ^ 2 ∂P) / 2))).map
          (fun ω ↦ J.restrict fun t ↦ g t ω) := by
  have := hg.isProbabilityMeasure
  set c : T → ℝ := fun t ↦ ∫ ω, g t ω * X ω ∂P with hc
  set v : ℝ := ∫ ω, X ω ^ 2 ∂P with hv
  have hXl : HasLaw X (gaussianReal 0 (‖hX.toLp X‖₊ ^ 2)) P :=
    (hasLaw_of_mem_span hg hg0 hXg).congr hX.coeFn_toLp.symm
  have hdm : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp (X ω - v / 2))) P :=
    (Real.measurable_exp.comp_aemeasurable (hX.aemeasurable.sub_const _)).ennreal_ofReal
  have hfin : IsFiniteMeasure
      (P.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (X ω - v / 2))) := by
    refine isFiniteMeasure_withDensity_ofReal ?_
    have : Integrable (fun ω ↦ Real.exp (1 * X ω)) P := by
      have h := integrable_exp_mul_gaussianReal (μ := 0) (v := ‖hX.toLp X‖₊ ^ 2) 1
      rw [← hXl.map_eq] at h
      exact (integrable_map_measure h.aestronglyMeasurable hXl.aemeasurable).1 h
    refine ((this.mul_const (Real.exp (-v / 2))).congr (.of_forall fun ω ↦ ?_)).hasFiniteIntegral
    simp only [one_mul, ← Real.exp_add]
    ring_nf
  have hm1 : Measurable fun ω ↦ J.restrict fun t ↦ g t ω + c t :=
    (Finset.measurable_restrict J).comp (Measurable.of_eval fun t ↦ (hgm t).add_const _)
  have hm2 : Measurable fun ω ↦ J.restrict fun t ↦ g t ω :=
    (Finset.measurable_restrict J).comp (Measurable.of_eval hgm)
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  classical
  have hmem : ∀ t, MemLp (g t) 2 P := fun t ↦ (hg.hasGaussianLaw_eval t).memLp_two
  set e : J → ℝ := fun i ↦ L (Pi.single i 1) with he
  have hL : ∀ x : J → ℝ, L x = ∑ i, x i * e i := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, smul_eq_mul, he]
  set Z : Lp ℝ 2 P := ∑ i : J, e i • (hmem i).toLp (g i) with hZ
  have hZm : Z ∈ valueSpan g P :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (toLp_mem_valueSpan _)
  have hZae : ∀ᵐ ω ∂P, Z ω = L (J.restrict fun t ↦ g t ω) := by
    have h1 : ∀ᵐ ω ∂P, ∀ i : J, (e i • (hmem i).toLp (g i) : Lp ℝ 2 P) ω = g i ω * e i := by
      refine ae_all_iff.2 fun i ↦ ?_
      filter_upwards [Lp.coeFn_smul (e i) ((hmem i).toLp (g i)), (hmem i).coeFn_toLp] with ω a b
      rw [a, Pi.smul_apply, b, smul_eq_mul, mul_comm]
    have h2 : (Z : Ω → ℝ) =ᵐ[P] fun ω ↦ ∑ i : J, (e i • (hmem i).toLp (g i) : Lp ℝ 2 P) ω := by
      rw [hZ]
      refine (Lp.coeFn_finsetSum _ _).trans (.of_forall fun ω ↦ ?_)
      rw [Finset.sum_apply]
    filter_upwards [h1, h2] with ω a b
    rw [b, hL]
    exact Finset.sum_congr rfl fun i _ ↦ a i
  have hgX : ∀ t, Integrable (fun ω ↦ g t ω * X ω) P := fun t ↦ (hmem t).integrable_mul hX
  have hLc : L (J.restrict c) = ⟪Z, hX.toLp X⟫ := by
    have h1 : ∫ ω, Z ω * X ω ∂P = ∑ i : J, c i * e i := by
      have : (fun ω ↦ Z ω * X ω) =ᵐ[P] fun ω ↦ ∑ i : J, g i ω * X ω * e i := by
        filter_upwards [hZae] with ω h
        rw [h, hL, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.restrict_def]; ring
      rw [integral_congr_ae this, integral_finsetSum _ fun (i : J) _ ↦ (hgX i).mul_const _]
      simp_rw [integral_mul_const, hc]
    rw [L2.inner_def, hL]
    refine h1.symm.trans (integral_congr_ae ?_)
    filter_upwards [hX.coeFn_toLp] with ω h
    simp [h, mul_comm]
  have hZ0 : ∫ ω, cexp (Z ω * I) ∂P = cexp (-(‖Z‖ ^ 2 : ℝ) / 2) := by
    have := integral_cexp hg hg0 hZm (zero_mem _)
    rw [inner_zero_right, norm_zero] at this
    have h0 : (fun ω ↦ cexp (Z ω * I + ((0 : Lp ℝ 2 P) ω : ℂ))) =ᵐ[P]
        fun ω ↦ cexp (Z ω * I) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω h
      simp
    rw [integral_congr_ae h0] at this
    simpa using this
  have lhs : charFunDual (P.map fun ω ↦ J.restrict fun t ↦ g t ω + c t) L
      = cexp (-(‖Z‖ ^ 2 : ℝ) / 2) * cexp ((⟪Z, hX.toLp X⟫ : ℝ) * I) := by
    rw [charFunDual_apply, integral_map hm1.aemeasurable (by fun_prop), ← hZ0,
      ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [hZae] with ω h
    have : (J.restrict fun t ↦ g t ω + c t)
        = (J.restrict fun t ↦ g t ω) + J.restrict c := rfl
    rw [this, map_add, hLc, ← h, ← Complex.exp_add]
    push_cast
    ring_nf
  have rhs : charFunDual ((P.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (X ω - v / 2))).map
        (fun ω ↦ J.restrict fun t ↦ g t ω)) L
      = cexp (-(v : ℂ) / 2) * ∫ ω, cexp (Z ω * I + (hX.toLp X) ω) ∂P := by
    rw [charFunDual_apply, integral_map hm2.aemeasurable (by fun_prop),
      integral_withDensity_eq_integral_toReal_smul₀ hdm
        (.of_forall fun ω ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hZae, hX.coeFn_toLp] with ω h hx
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.real_smul, ← h, hx,
      Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [lhs, rhs, integral_cexp hg hg0 hZm hXg, norm_toLp_sq, ← hv, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  ring

end Phi44Eps.Proofs.LatticeChain
