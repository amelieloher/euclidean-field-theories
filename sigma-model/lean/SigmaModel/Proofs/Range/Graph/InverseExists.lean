module

public import SigmaModel.Statements.Range.Spectral
import SigmaModel.Proofs.Model.Heat.Semigroup
import SigmaModel.Proofs.Range.Gap.Support
import SigmaModel.Proofs.Range.Graph.ShiftedGraph
import SigmaModel.Proofs.Range.Graph.WeakInverse
import SigmaModel.Proofs.Range.Upper.InverseUnique

/-!
# RelaxInverseExists (P2:L303–305, P2:L6351–6354)

Subtracting the mean preserves the gradient. The gap gives spectral support
for the centred data, so the weak solution gives the inverse at every shift.

-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.RelaxGraph

/-- The mean-subtracted form datum has the same gradient and has zero mean. -/
private theorem centre_graph_pair {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    {μ : Measure (Config ι n)} [IsProbabilityMeasure μ]
    {F : WithLp 2 (FunL2 μ × FormL2 μ)} (hF : F ∈ gradGraph μ) :
    let c := Lp.const 2 μ (∫ q, F.fst q ∂μ)
    WithLp.toLp 2 (F.fst - c, F.snd) ∈ gradGraph μ ∧
      (∫ q, (F.fst - c : FunL2 μ) q ∂μ) = 0 := by
  let m := ∫ q, F.fst q ∂μ
  let c := Lp.const 2 μ m
  constructor
  · have h := (gradGraph μ).sub_mem hF (RelaxGap.const_mem_graph m)
    have he : F - WithLp.toLp 2 (c, (0 : FormL2 μ)) =
        WithLp.toLp 2 (F.fst - c, F.snd) := by
      apply WithLp.ofLp_injective
      exact Prod.ext rfl (sub_zero _)
    exact he ▸ h
  · have hae : (F.fst - c : FunL2 μ) =ᵐ[μ] fun q => F.fst q - m := by
      filter_upwards [Lp.coeFn_sub F.fst c, Lp.coeFn_const (p := 2) (μ := μ) m]
        with q hsub hc
      change c q = m at hc
      rw [hsub, Pi.sub_apply, hc]
    rw [integral_congr_ae hae, integral_sub ((Lp.memLp F.fst).integrable (by norm_num))
      (integrable_const m)]
    simp [m]

/-- A shifted inverse with its scalar adjoint, for form data with arbitrary mean. -/
theorem inverse_with_centred_adjoint {ι : Type} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} {μ : Measure (Config ι n)}
    [IsProbabilityMeasure μ] {P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ}
    (hP : Bg.Spectrum.IsFormCalculus (gradGraph μ) P)
    {g v : ℝ} (hg : 0 < g) (hgap : ENNReal.ofReal g ≤ gap μ) (hv : 0 ≤ v)
    {F : WithLp 2 (FunL2 μ × FormL2 μ)} (hF : F ∈ gradGraph μ) :
    let f := F.fst - Lp.const 2 μ (∫ q, F.fst q ∂μ)
    ∃ (u : FunL2 μ) (X : FormL2 μ), IsGradientInverse μ v F.snd X ∧
      Bg.GraphAdjoint (gradGraph μ) X (f - (v : ℂ) • u) := by
  let f := F.fst - Lp.const 2 μ (∫ q, F.fst q ∂μ)
  obtain ⟨hF₀, hc⟩ := centre_graph_pair hF
  have hs := RelaxGapSupport.proof ι n μ P hP g hg hgap f hc
  have hgv : 0 < g + v := add_pos_of_pos_of_nonneg hg hv
  obtain ⟨u, X, _, hX, hadj⟩ := RelaxShiftedGraph.proof ι n μ P hP g v hg.le hv hgv f hs
  exact ⟨u, X, inverse_of_weak_shift hF₀ hX hadj, hadj⟩

end SigmaModel.RelaxGraph

namespace SigmaModel

theorem RelaxInverseExists.proof : RelaxInverseExists.Stmt := by
  intro ι _ _ _ n μ _ hclosed g hg hgap v hv F hF
  obtain ⟨P, hP, _, _⟩ := ModelHeatCalculus.proof μ hclosed
  obtain ⟨_, X, hX, _⟩ := RelaxGraph.inverse_with_centred_adjoint hP hg hgap hv hF
  exact ⟨X, hX, fun _ hY => RelaxUpper.inverse_unique hv hY hX⟩

end SigmaModel
