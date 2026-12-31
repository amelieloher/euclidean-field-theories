module

public import SigmaModel.Proofs.Point.DifferenceGraph.Transfer
public import SigmaModel.Proofs.Point.DifferenceGraph.FiniteWeak

/-! The difference-quotient budget of RangeDifferenceGraph, transferred to the
finite marginal without loss (L7429–L7435). -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.DifferenceGraph

open Bg

noncomputable section

variable {n t w : ℕ} {μ : Measure (Config (Site t w) n)}

def marginal (Q : Finset (Site t w)) (μ : Measure (Config (Site t w) n)) :
    Measure (Config Q n) :=
  μ.map Q.restrict

instance (Q : Finset (Site t w)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (marginal Q μ) := by
  unfold marginal
  exact ⟨by rw [Measure.map_apply (Finset.measurable_restrict Q) MeasurableSet.univ]; simp⟩

theorem restrict_preserving (Q : Finset (Site t w)) :
    MeasurePreserving Q.restrict μ (marginal Q μ) :=
  ⟨Finset.measurable_restrict Q, rfl⟩

/-- Pull a square-integrable marginal class back to the ambient configuration. -/
def liftClass (Q : Finset (Site t w)) : Lp ℂ 2 (marginal Q μ) →ₗᵢ[ℝ] FunL2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ Q.restrict (restrict_preserving Q)

theorem liftClass_ae (Q : Finset (Site t w)) (F : Lp ℂ 2 (marginal Q μ)) :
    liftClass Q F =ᵐ[μ] fun q => F (Q.restrict q) :=
  Lp.coeFn_compMeasurePreserving F (restrict_preserving Q)

theorem supported_marginal (Q : Finset (Site t w)) (f : FunL2 μ)
    (hf : RangeSupported Q f) :
    ∃ F : Lp ℂ 2 (marginal Q μ), f = liftClass Q F := by
  obtain ⟨F, hF, he⟩ := hf
  have hr := restrict_preserving (μ := μ) Q
  have hFL : MemLp F 2 (marginal Q μ) :=
    (memLp_map_measure_iff hF.aestronglyMeasurable hr.measurable.aemeasurable).2
      ((Lp.memLp f).ae_eq he)
  refine ⟨hFL.toLp F, Lp.ext ?_⟩
  have he' : (fun q => hFL.toLp F (Q.restrict q)) =ᵐ[μ] fun q => F (Q.restrict q) :=
    ae_of_ae_map hr.measurable.aemeasurable (hFL.coeFn_toLp)
  exact he.trans (he'.symm.trans (liftClass_ae Q (hFL.toLp F)).symm)

theorem marginal_comparable [IsProbabilityMeasure μ] (hn : 0 < n) (β : ℝ)
    (hμ : IsGibbsLaw β μ) (Q : Finset (Site t w)) :
    Nonempty (ComparableMeasures (marginal Q μ) (productUnif Q n)) := by
  obtain ⟨c, hc, h₁, h₂⟩ := marginal_domination hn β μ hμ Q
  exact ⟨⟨c, hc, h₁, h₂⟩⟩

theorem rotation_difference_ae [IsProbabilityMeasure μ] (hn : 0 < n) (β : ℝ)
    (hμ : IsGibbsLaw β μ) (Q : Finset (Site t w))
    (h : ComparableMeasures (marginal Q μ) (productUnif Q n))
    (F : Lp ℂ 2 (marginal Q μ)) (x : Q) (τ : RotPlane n) {θ : ℝ} (hθ : θ ≠ 0) :
    (θ • liftClass Q (weightedQuotient h x τ θ F)) =ᵐ[μ]
      fun q => liftClass Q F (rangeMove x.val τ θ q) - liftClass Q F q := by
  have hr := restrict_preserving (μ := μ) Q
  have hf := liftClass_ae Q F
  have hq := move_quasi hn β μ hμ Q x τ θ
  have he := ae_of_ae_map hr.measurable.aemeasurable (weightedQuotient_ae h x τ θ F)
  filter_upwards [Lp.coeFn_smul θ (liftClass Q (weightedQuotient h x τ θ F)),
    liftClass_ae Q (weightedQuotient h x τ θ F), hf, hq.ae hf, he]
      with q h₁ h₂ h₃ h₄ h₅
  rw [h₁, Pi.smul_apply, h₂, h₅, smul_smul, mul_inv_cancel₀ hθ, one_smul,
    rangeMove_eq, h₃, h₄, restrict_move]

theorem rotation_norm_eq [IsProbabilityMeasure μ] (hn : 0 < n) (β : ℝ)
    (hμ : IsGibbsLaw β μ) (Q : Finset (Site t w))
    (h : ComparableMeasures (marginal Q μ) (productUnif Q n))
    (F : Lp ℂ 2 (marginal Q μ)) (x : Q) (τ : RotPlane n) {θ : ℝ} (hθ : θ ≠ 0) :
    eLpNorm (fun q => liftClass Q F (rangeMove x.val τ θ q) - liftClass Q F q) 2 μ ^ 2 =
      ENNReal.ofReal (θ ^ 2) * ENNReal.ofReal (‖weightedQuotient h x τ θ F‖ ^ 2) := by
  rw [← eLpNorm_congr_ae (rotation_difference_ae hn β hμ Q h F x τ hθ)]
  have he (f : FunL2 μ) : eLpNorm (↑f : Config (Site t w) n → ℂ) 2 μ =
      ENNReal.ofReal ‖f‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  rw [he, norm_smul, LinearIsometry.norm_map, Real.norm_eq_abs, ← ENNReal.ofReal_pow
    (mul_nonneg (abs_nonneg _) (norm_nonneg _)), mul_pow, sq_abs,
    ENNReal.ofReal_mul (sq_nonneg _)]

/-- The marginal quotients obey the same asymptotic squared-norm bound. -/
theorem weighted_bound [IsProbabilityMeasure μ] (hn : 0 < n) (β : ℝ)
    (hμ : IsGibbsLaw β μ) (Q : Finset (Site t w))
    (h : ComparableMeasures (marginal Q μ) (productUnif Q n))
    {J : Type} [Fintype J] (F : J → Lp ℂ 2 (marginal Q μ))
    (x : Q) (τ : RotPlane n) (K : ℝ≥0∞) (hK : K ≠ ∞)
    (hb : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
      ∑ j, eLpNorm (fun q => liftClass Q (F j) (rangeMove x.val τ θ q) -
        liftClass Q (F j) q) 2 μ ^ 2 ≤ ENNReal.ofReal (θ ^ 2) * (K + ε)) :
    ∀ δ > 0, ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
      ∑ j, ‖weightedQuotient h x τ θ (F j)‖ ^ 2 ≤ K.toReal + δ := by
  intro δ hδ
  have hne : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), θ ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hb (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ), hne] with θ hθ hθ0
  simp_rw [rotation_norm_eq hn β hμ Q h _ x τ hθ0, ← Finset.mul_sum] at hθ
  have hpos : ENNReal.ofReal (θ ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hθ0)).ne'
  have he := (ENNReal.mul_le_mul_iff_left hpos ENNReal.ofReal_ne_top).mp
    (show _ * ENNReal.ofReal (θ ^ 2) ≤ _ * ENNReal.ofReal (θ ^ 2) by
      simpa only [mul_comm (ENNReal.ofReal (θ ^ 2))] using hθ)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _),
    ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr ⟨hK, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add hK ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at he
  exact he

end

end SigmaModel.DifferenceGraph
