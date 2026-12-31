module

public import SigmaModel.Defs.Hist.Deletion
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Derivative of a normalized nonnegative density, several real parameters

General lemma for HistoryScoreIdentity (u.hist.score, P2:L1997–2001): the parameter derivative of
`π_u[f_u]`, with `π_u` the normalization of a weight `W u`, is `π[∂f] + Cov_π(∂ log W, f)` as a
Fréchet derivative at a point of a finite-dimensional parameter space, under uniform bounds for
the weight, the complex test and their first derivatives on a neighbourhood. Where the weight
vanishes, the score is any number.

No hypothesis of the history part is used.
-/

public section

open MeasureTheory SigmaModel.Hist
open scoped ENNReal ComplexConjugate Topology

namespace SigmaModel.HistoryScoreIdentity

/-- A parameter derivative of measurable functions is measurable. -/
theorem stronglyMeasurable_fderiv_param {Γ V E : Type*} [MeasurableSpace Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {G : V → Γ → E} {p : V}
    (hm : ∀ u, StronglyMeasurable (G u)) (hd : ∀ γ, DifferentiableAt ℝ (fun u => G u γ) p) :
    StronglyMeasurable fun γ => fderiv ℝ (fun u => G u γ) p := by
  have happ : ∀ e : V, StronglyMeasurable fun γ => fderiv ℝ (fun u => G u γ) p e := by
    intro e
    refine stronglyMeasurable_of_tendsto Filter.atTop
      (f := fun (k : ℕ) γ => ((1 : ℝ) / (k + 1))⁻¹ •
        (G (p + ((1 : ℝ) / (k + 1)) • e) γ - G p γ))
      (fun k => ((hm _).sub (hm _)).const_smul _) (tendsto_pi_nhds.mpr fun γ => ?_)
    have h := (HasFDerivAt.hasLineDerivAt (hd γ).hasFDerivAt e).tendsto_slope_zero
    refine h.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun k => ?_⟩)
    exact (one_div_pos.mpr (by positivity : (0 : ℝ) < k + 1)).ne'
  let b := Module.finBasis ℝ V
  have he : (fun γ => fderiv ℝ (fun u => G u γ) p) = fun γ => ∑ i,
      ContinuousLinearMap.smulRightL ℝ V E (b.coord i).toContinuousLinearMap
        (fderiv ℝ (fun u => G u γ) p (b i)) := by
    funext γ
    refine ContinuousLinearMap.ext fun w => ?_
    conv_lhs => rw [← b.sum_repr w, map_sum]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  rw [he]
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
  exact (ContinuousLinearMap.continuous _).comp_stronglyMeasurable (happ (b i))

section Density

variable {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ} {w : Γ → ℝ} {Z : ℝ}

/-- Integrals against a density divided by a positive number. -/
theorem integral_density (hm : Measurable w) (h0 : ∀ γ, 0 ≤ w γ) (hZ : 0 < Z)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : Γ → G) :
    (∫ γ, g γ ∂ν.withDensity fun γ => ENNReal.ofReal (w γ / Z)) =
      Z⁻¹ • ∫ γ, w γ • g γ ∂ν ∧
    (Integrable (fun γ => w γ • g γ) ν →
      Integrable g (ν.withDensity fun γ => ENNReal.ofReal (w γ / Z))) := by
  have hd : Measurable fun γ => ENNReal.ofReal (w γ / Z) := (hm.div_const _).ennreal_ofReal
  have hlt : ∀ᵐ γ ∂ν, ENNReal.ofReal (w γ / Z) < ∞ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun γ => (ENNReal.ofReal (w γ / Z)).toReal • g γ) = fun γ => Z⁻¹ • (w γ • g γ) := by
    funext γ
    rw [ENNReal.toReal_ofReal (div_nonneg (h0 γ) hZ.le), smul_smul, div_eq_inv_mul]
  constructor
  · rw [integral_withDensity_eq_integral_toReal_smul hd hlt, he, integral_smul]
  · intro hi
    rw [integrable_withDensity_iff_integrable_smul' hd hlt, he]
    exact hi.smul Z⁻¹

/-- The normalized density is a probability. -/
theorem isProbabilityMeasure_density (h0 : ∀ γ, 0 ≤ w γ) (hi : Integrable w ν)
    (hZ : Z = ∫ γ, w γ ∂ν) (hp : 0 < Z) :
    IsProbabilityMeasure (ν.withDensity fun γ => ENNReal.ofReal (w γ / Z)) := by
  constructor
  rw [withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (.of_forall fun γ => div_nonneg (h0 γ) hp.le), integral_div, ← hZ, div_self hp.ne',
    ENNReal.ofReal_one]

end Density

/-- Covariance with a real first argument for a probability. -/
theorem histCov_real_eq {Γ : Type} [MeasurableSpace Γ] {π : Measure Γ} [IsProbabilityMeasure π]
    {s : Γ → ℝ} {f : Γ → ℂ} (hs : Integrable (fun γ => (s γ : ℂ)) π) (hf : Integrable f π)
    (hsf : Integrable (fun γ => (s γ : ℂ) * f γ) π) :
    histCov π (fun γ => (s γ : ℂ)) f =
      (∫ γ, (s γ : ℂ) * f γ ∂π) - (∫ γ, (s γ : ℂ) ∂π) * ∫ γ, f γ ∂π := by
  unfold histCov
  set ms := ∫ γ, (s γ : ℂ) ∂π with hms
  set mf := ∫ γ, f γ ∂π with hmf
  have hcm : conj ms = ms := by rw [hms, integral_complex_ofReal, Complex.conj_ofReal]
  have h1 : (fun γ => conj ((s γ : ℂ) - ms) * (f γ - mf)) =
      fun γ => ((s γ : ℂ) * f γ - (s γ : ℂ) * mf) - ms * (f γ - mf) := by
    funext γ
    rw [map_sub, Complex.conj_ofReal, hcm]
    ring
  have hf0 : ∫ γ, (f γ - mf) ∂π = 0 := by
    rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul,
      ← hmf, sub_self]
  have h2 : Integrable (fun γ => (s γ : ℂ) * f γ - (s γ : ℂ) * mf) π :=
    hsf.sub (hs.mul_const _)
  have h3 : Integrable (fun γ => ms * (f γ - mf)) π :=
    (hf.sub (integrable_const _)).const_mul _
  rw [h1, integral_sub h2 h3, integral_const_mul, hf0, mul_zero, sub_zero,
    integral_sub hsf (hs.mul_const _), integral_mul_const, ← hms]

/-- `∂ π[f] = π[∂ f] + Cov_π(∂ log W, f)` for the normalization `π` of the weight `W`. -/
theorem hasFDerivAt_normalized_integral {Γ : Type} {V : Type*} [MeasurableSpace Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ν : Measure Γ) [IsFiniteMeasure ν] {W : V → Γ → ℝ} {f : V → Γ → ℂ} {p : V} {s : Set V}
    (hs : s ∈ 𝓝 p) {A A' B B' : ℝ}
    (hWm : ∀ u, StronglyMeasurable (W u)) (hfm : ∀ u, StronglyMeasurable (f u))
    (hW0 : ∀ γ, 0 ≤ W p γ) (hZ : 0 < ∫ γ, W p γ ∂ν)
    (hWd : ∀ γ, ∀ u ∈ s, DifferentiableAt ℝ (fun w => W w γ) u)
    (hfd : ∀ γ, ∀ u ∈ s, DifferentiableAt ℝ (fun w => f w γ) u)
    (hWb : ∀ u ∈ s, ∀ γ, ‖W u γ‖ ≤ A ∧ ‖fderiv ℝ (fun w => W w γ) u‖ ≤ A')
    (hfb : ∀ u ∈ s, ∀ γ, ‖f u γ‖ ≤ B ∧ ‖fderiv ℝ (fun w => f w γ) u‖ ≤ B')
    (e : V) (sc : Γ → ℝ) (hsc : ∀ γ, sc γ * W p γ = fderiv ℝ (fun w => W w γ) p e) :
    ∃ D : V →L[ℝ] ℂ,
      HasFDerivAt (fun u => (∫ γ, W u γ ∂ν)⁻¹ • ∫ γ, W u γ • f u γ ∂ν) D p ∧
      D e =
        (∫ γ, fderiv ℝ (fun w => f w γ) p e
          ∂ν.withDensity fun γ => ENNReal.ofReal (W p γ / ∫ η, W p η ∂ν)) +
        histCov (ν.withDensity fun γ => ENNReal.ofReal (W p γ / ∫ η, W p η ∂ν))
          (fun γ => (sc γ : ℂ)) (f p) := by
  have hps : p ∈ s := mem_of_mem_nhds hs
  set Z := ∫ γ, W p γ ∂ν with hZd
  set Dw : Γ → (V →L[ℝ] ℝ) := fun γ => fderiv ℝ (fun w => W w γ) p with hDw
  set Df : Γ → (V →L[ℝ] ℂ) := fun γ => fderiv ℝ (fun w => f w γ) p with hDf
  set D' : V → Γ → (V →L[ℝ] ℂ) := fun u γ =>
    W u γ • fderiv ℝ (fun w => f w γ) u + (fderiv ℝ (fun w => W w γ) u).smulRight (f u γ)
    with hD'
  -- measurability and integrability
  have hDwm : StronglyMeasurable Dw :=
    stronglyMeasurable_fderiv_param hWm fun γ => hWd γ _ hps
  have hDfm : StronglyMeasurable Df :=
    stronglyMeasurable_fderiv_param hfm fun γ => hfd γ _ hps
  have hWi : Integrable (W p) ν :=
    .of_bound (hWm p).aestronglyMeasurable A (.of_forall fun γ => (hWb p hps γ).1)
  have hDwi : Integrable Dw ν :=
    .of_bound hDwm.aestronglyMeasurable A' (.of_forall fun γ => (hWb p hps γ).2)
  have hD'b : ∀ u ∈ s, ∀ γ, ‖D' u γ‖ ≤ A * B' + A' * B := by
    intro u hu γ
    have hA : 0 ≤ A := (norm_nonneg _).trans (hWb u hu γ).1
    have hA' : 0 ≤ A' := (norm_nonneg _).trans (hWb u hu γ).2
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul (hWb u hu γ).1 (hfb u hu γ).2 (norm_nonneg _) hA
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (hWb u hu γ).2 (hfb u hu γ).1 (norm_nonneg _) hA'
  have hD'm : StronglyMeasurable (D' p) :=
    ((hWm p).smul hDfm).add
      ((ContinuousLinearMap.smulRightL ℝ V ℂ).continuous₂.comp_stronglyMeasurable
        (hDwm.prodMk (hfm p)))
  have hD'i : Integrable (D' p) ν :=
    .of_bound hD'm.aestronglyMeasurable _ (.of_forall (hD'b p hps))
  have hWfi : Integrable (fun γ => W p γ • f p γ) ν := by
    refine .of_bound ((hWm p).smul (hfm p)).aestronglyMeasurable (A * B)
      (.of_forall fun γ => ?_)
    rw [norm_smul]
    exact mul_le_mul (hWb p hps γ).1 (hfb p hps γ).1 (norm_nonneg _)
      ((norm_nonneg _).trans (hWb p hps γ).1)
  -- differentiation of the normalizer and the numerator
  have hZder : HasFDerivAt (fun u => ∫ γ, W u γ ∂ν) (∫ γ, Dw γ ∂ν) p :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (bound := fun _ => A')
      (F' := fun u γ => fderiv ℝ (fun w => W w γ) u) hs
      (.of_forall fun u => (hWm u).aestronglyMeasurable) hWi hDwm.aestronglyMeasurable
      (.of_forall fun γ u hu => (hWb u hu γ).2) (integrable_const _)
      (.of_forall fun γ u hu => (hWd γ u hu).hasFDerivAt)
  have hNder : HasFDerivAt (fun u => ∫ γ, W u γ • f u γ ∂ν) (∫ γ, D' p γ ∂ν) p :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (F' := D')
      (bound := fun _ => A * B' + A' * B) hs
      (.of_forall fun u => ((hWm u).smul (hfm u)).aestronglyMeasurable) hWfi
      hD'm.aestronglyMeasurable (.of_forall fun γ u hu => hD'b u hu γ) (integrable_const _)
      (.of_forall fun γ u hu => (hWd γ u hu).hasFDerivAt.smul (hfd γ u hu).hasFDerivAt)
  have hquot := ((hasDerivAt_inv (x := Z) hZ.ne').comp_hasFDerivAt p hZder).smul hNder
  refine ⟨_, hquot, ?_⟩
  -- the three integrals for the law
  have hDfei : Integrable (fun γ => W p γ • Df γ e) ν := by
    refine .of_bound ((hWm p).smul
      ((ContinuousLinearMap.apply ℝ ℂ e).continuous.comp_stronglyMeasurable
        hDfm)).aestronglyMeasurable (A * (B' * ‖e‖)) (.of_forall fun γ => ?_)
    rw [norm_smul]
    exact mul_le_mul (hWb p hps γ).1 ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hfb p hps γ).2 (norm_nonneg _))) (norm_nonneg _)
      ((norm_nonneg _).trans (hWb p hps γ).1)
  have hDwei : Integrable (fun γ => Dw γ e) ν :=
    (ContinuousLinearMap.apply ℝ ℝ e).integrable_comp hDwi
  have hDfi : Integrable (fun γ => (Dw γ e) • f p γ) ν := by
    refine .of_bound (((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp_stronglyMeasurable
      hDwm).smul (hfm p)).aestronglyMeasurable (A' * ‖e‖ * B) (.of_forall fun γ => ?_)
    have hA' : 0 ≤ A' := (norm_nonneg _).trans (hWb p hps γ).2
    rw [norm_smul]
    exact mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hWb p hps γ).2 (norm_nonneg _)))
      (hfb p hps γ).1 (norm_nonneg _) (mul_nonneg hA' (norm_nonneg _))
  have hwsc : ∀ γ, W p γ • (sc γ : ℂ) = ((Dw γ e : ℝ) : ℂ) := by
    intro γ
    rw [Complex.real_smul, ← Complex.ofReal_mul, mul_comm, hsc]
  have hwscf : ∀ γ, W p γ • ((sc γ : ℂ) * f p γ) = (Dw γ e) • f p γ := by
    intro γ
    rw [← smul_mul_assoc, hwsc, Complex.real_smul]
  have hlaw := integral_density (ν := ν) (G := ℂ) (hWm p).measurable hW0 hZ
  have := isProbabilityMeasure_density (ν := ν) hW0 hWi hZd hZ
  have hsi := (hlaw fun γ => (sc γ : ℂ)).2 (by
    simp only [hwsc]
    exact Complex.ofRealCLM.integrable_comp hDwei)
  have hsfi := (hlaw fun γ => (sc γ : ℂ) * f p γ).2 (by simpa only [hwscf] using hDfi)
  have hfi := (hlaw (f p)).2 hWfi
  have hDZe : (∫ γ, Dw γ ∂ν) e = ∫ γ, Dw γ e ∂ν := ContinuousLinearMap.integral_apply hDwi e
  have hDNe : (∫ γ, D' p γ ∂ν) e =
      (∫ γ, W p γ • Df γ e ∂ν) + ∫ γ, (Dw γ e) • f p γ ∂ν := by
    rw [ContinuousLinearMap.integral_apply hD'i e, ← integral_add hDfei hDfi]
    rfl
  have hEs : (∫ γ, (sc γ : ℂ) ∂ν.withDensity fun γ => ENNReal.ofReal (W p γ / Z)) =
      Z⁻¹ • (((∫ γ, Dw γ ∂ν) e : ℝ) : ℂ) := by
    rw [(hlaw _).1, hDZe, ← integral_complex_ofReal]
    simp only [hwsc]
  have hEsf : (∫ γ, (sc γ : ℂ) * f p γ ∂ν.withDensity fun γ => ENNReal.ofReal (W p γ / Z)) =
      Z⁻¹ • ∫ γ, (Dw γ e) • f p γ ∂ν := by
    rw [(hlaw _).1]
    simp only [hwscf]
  change (Z⁻¹ • (∫ γ, D' p γ ∂ν) + ((-(Z ^ 2)⁻¹) • ∫ γ, Dw γ ∂ν).smulRight
    (∫ γ, W p γ • f p γ ∂ν)) e = (∫ γ, Df γ e ∂ν.withDensity fun γ =>
      ENNReal.ofReal (W p γ / Z)) + _
  rw [histCov_real_eq hsi hfi hsfi, hEsf, hEs, (hlaw (f p)).1, (hlaw fun γ => Df γ e).1,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_apply, hDNe]
  simp only [Complex.real_smul, smul_eq_mul]
  push_cast
  ring

end SigmaModel.HistoryScoreIdentity
