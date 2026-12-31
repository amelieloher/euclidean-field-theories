module

public import YMFlow.M1.Proofs.GaussCompare.Sums
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# The realizations of the field (helper of GaussCompare, note:1053)

For a field `X` on a probability space with `X - μ` centred Gaussian with covariance `Γ`: each term
`F(X(e_1), …, X(e_l))` is a continuous function of the coordinate vector, whose law is the Gaussian
law; Fubini--Tonelli for the sum over the links.
-/

public section

namespace YMFlow.M1.GaussCompare

open MeasureTheory ProbabilityTheory YMFlow

variable {N l : ℕ}

theorem field_eq (Y μ : Field ℤ (Lie N)) (es : Fin l → Link ℤ) :
    (fun i => (μ + Y) (es i)) =
      fun i => μ (es i) + ∑ a, (coordVec Y es) (i, a) • lieBasis N a := by
  funext i
  have h := (lieBasis N).sum_repr' (Y (es i))
  simp only [coordVec, Pi.add_apply]
  congr 1
  exact h.symm

theorem measurable_coordVec {Ω : Type} [MeasurableSpace Ω] {Y : Ω → Field ℤ (Lie N)}
    (hY : Measurable Y) (es : Fin l → Link ℤ) :
    Measurable fun ω => coordVec (Y ω) es := by
  refine (MeasurableEquiv.toLp 2 (Fin l × LieIdx N → ℝ)).measurable.comp ?_
  refine measurable_pi_lambda _ fun p => ?_
  exact (continuous_const.inner continuous_id).measurable.comp ((measurable_pi_apply (es p.1)).comp hY)

/-- The integrand of the `l`-th term, as a function of the coordinate vector. -/
@[expose] noncomputable def phi (μ : Field ℤ (Lie N)) (es : Fin l → Link ℤ)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (x : EuclideanSpace ℝ (Fin l × LieIdx N)) : ℝ :=
  F (fun i => μ (es i) + ∑ a, x (i, a) • lieBasis N a)

theorem continuous_phi (μ : Field ℤ (Lie N)) (es : Fin l → Link ℤ)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) : Continuous (phi μ es F) :=
  continuous_gaussIntegrand (fun i => μ (es i)) (fun a => lieBasis N a) F

theorem term_eq_phi (μ X : Field ℤ (Lie N)) (es : Fin l → Link ℤ)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    F (fun i => X (es i)) = phi μ es F (coordVec (X - μ) es) := by
  have := field_eq (X - μ) μ es
  simp only [add_sub_cancel] at this
  unfold phi
  rw [← this]

/-- Transfer of the integral of a continuous function of the coordinate vector. -/
theorem transfer {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {X : Ω → Field ℤ (Lie N)}
    {μ : Field ℤ (Lie N)} {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}
    (hX : IsCentredGaussianField Q (fun ω => X ω - μ) Γ) (es : Fin l → Link ℤ)
    {g : EuclideanSpace ℝ (Fin l × LieIdx N) → ℝ} (hg : Continuous g) :
    (∫ ω, g (coordVec (X ω - μ) es) ∂Q = ∫ x, g x ∂(multivariateGaussian 0 (covMatGen Γ es))) ∧
      (Integrable (fun ω => g (coordVec (X ω - μ) es)) Q ↔
        Integrable g (multivariateGaussian 0 (covMatGen Γ es))) := by
  have hcv := measurable_coordVec (Y := fun ω => X ω - μ) hX.1 es
  have hmap := (hX.2 l es).2
  refine ⟨?_, ?_⟩
  · rw [← hmap, integral_map hcv.aemeasurable (hg.aestronglyMeasurable)]
  · rw [← hmap, integrable_map_measure hg.aestronglyMeasurable hcv.aemeasurable]
    rfl

/-- Fubini--Tonelli for the sum over the links at one degree (note:1053). -/
theorem level_realized {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {X : Ω → Field ℤ (Lie N)} {μ : Field ℤ (Lie N)}
    {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}
    (hX : IsCentredGaussianField Q (fun ω => X ω - μ) Γ)
    (F : (Fin l → Link ℤ) → ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (hint : ∀ es, Integrable (phi μ es (F es)) (multivariateGaussian 0 (covMatGen Γ es)))
    (hsum : Summable fun es => ∫ x, |phi μ es (F es) x| ∂(multivariateGaussian 0 (covMatGen Γ es))) :
    (∀ᵐ ω ∂Q, Summable fun es => |F es (fun i => X ω (es i))|) ∧
      Integrable (fun ω => ∑' es, F es (fun i => X ω (es i))) Q ∧
      ∫ ω, ∑' es, F es (fun i => X ω (es i)) ∂Q = ∑' es, gaussTermGen Γ μ es (F es) := by
  set T : (Fin l → Link ℤ) → Ω → ℝ := fun es ω => F es (fun i => X ω (es i)) with hT
  have hTeq : ∀ es ω, T es ω = phi μ es (F es) (coordVec (X ω - μ) es) := fun es ω =>
    term_eq_phi μ (X ω) es (F es)
  have hcv : ∀ es : Fin l → Link ℤ, Measurable fun ω => coordVec (X ω - μ) es := fun es =>
    measurable_coordVec (Y := fun ω => X ω - μ) hX.1 es
  have hmeas : ∀ es, Measurable (T es) := fun es => by
    have : T es = fun ω => phi μ es (F es) (coordVec (X ω - μ) es) := funext (hTeq es)
    rw [this]
    exact (continuous_phi μ es (F es)).measurable.comp (hcv es)
  have hTint : ∀ es, Integrable (T es) Q := fun es => by
    have : T es = fun ω => phi μ es (F es) (coordVec (X ω - μ) es) := funext (hTeq es)
    rw [this]
    exact ((transfer hX es (continuous_phi μ es (F es))).2).2 (hint es)
  have hTval : ∀ es, ∫ ω, T es ω ∂Q = gaussTermGen Γ μ es (F es) := fun es => by
    have : T es = fun ω => phi μ es (F es) (coordVec (X ω - μ) es) := funext (hTeq es)
    rw [this, (transfer hX es (continuous_phi μ es (F es))).1]
    rfl
  have hnorm : ∀ es, ∫ ω, ‖T es ω‖ ∂Q =
      ∫ x, |phi μ es (F es) x| ∂(multivariateGaussian 0 (covMatGen Γ es)) := fun es => by
    have : (fun ω => ‖T es ω‖) = fun ω => |phi μ es (F es) (coordVec (X ω - μ) es)| := by
      funext ω
      rw [Real.norm_eq_abs, hTeq]
    rw [this]
    exact (transfer hX es (g := fun x => |phi μ es (F es) x|) (continuous_phi μ es (F es)).abs).1
  have hsum' : Summable fun es => ∫ ω, ‖T es ω‖ ∂Q := hsum.congr fun es => (hnorm es).symm
  have hlint : ∀ es, ∫⁻ ω, ‖T es ω‖ₑ ∂Q = ENNReal.ofReal (∫ ω, ‖T es ω‖ ∂Q) := fun es =>
    (ofReal_integral_norm_eq_lintegral_enorm (hTint es)).symm
  have hfin : ∑' es, ∫⁻ ω, ‖T es ω‖ₑ ∂Q ≠ ⊤ := by
    simp_rw [hlint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun es => integral_nonneg fun ω => norm_nonneg _) hsum']
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ ω ∂Q, Summable fun es => ‖T es ω‖ := by
    refine summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl
      (fun es => (hTint es).1) ?_
    simp_rw [eLpNorm_one_eq_lintegral_enorm]
    exact hfin
  refine ⟨hae.mono fun ω h => by simpa using h, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset (Fin l → Link ℤ)))
        (f := fun s ω => ∑ es ∈ s, T es ω) (fun s => ?_) ?_
      · exact (Finset.aestronglyMeasurable_fun_sum s fun es _ => (hTint es).1)
      · filter_upwards [hae] with ω hω
        exact (hω.of_norm).hasSum
    · have h1 : ∀ ω, ‖∑' es, T es ω‖ₑ ≤ ∑' es, ‖T es ω‖ₑ := fun ω => enorm_tsum_le_tsum_enorm
      calc ∫⁻ ω, ‖∑' es, T es ω‖ₑ ∂Q ≤ ∫⁻ ω, ∑' es, ‖T es ω‖ₑ ∂Q := lintegral_mono h1
        _ = ∑' es, ∫⁻ ω, ‖T es ω‖ₑ ∂Q := lintegral_tsum fun es => (hTint es).1.enorm
        _ < ⊤ := hfin.lt_top
  · have := (hasSum_integral_of_summable_integral_norm hTint hsum').tsum_eq
    rw [← this]
    exact tsum_congr hTval

end YMFlow.M1.GaussCompare
