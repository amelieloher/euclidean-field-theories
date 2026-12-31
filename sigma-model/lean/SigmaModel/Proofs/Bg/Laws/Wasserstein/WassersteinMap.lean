module

public import SigmaModel.Statements.Bg.Laws.Wasserstein

/-!
# Lipschitz maps of couplings

Proves `WassersteinMap.Stmt` for the interpolation and finite-mode maps at L8268 and L8299.



-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.Bg

private theorem map_coupling_rms {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ ν : Measure X} {π : Measure (X × X)} {L : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith L f) (hπ : IsCoupling μ ν π) :
    IsCoupling (μ.map f) (ν.map f) (π.map (Prod.map f f)) ∧
      couplingRms (π.map (Prod.map f f)) ≤ (L : ℝ≥0∞) * couplingRms π := by
  have hm : Measurable f := hf.continuous.measurable
  have hff : Measurable (Prod.map f f) := hm.prodMap hm
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Measure.map_map measurable_fst hff, ← hπ.1, Measure.map_map hm measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd hff, ← hπ.2, Measure.map_map hm measurable_snd]
    rfl
  · unfold couplingRms
    calc
      (∫⁻ p, edist p.1 p.2 ^ 2 ∂π.map (Prod.map f f)) ^ (1 / 2 : ℝ)
          ≤ (∫⁻ p, (L : ℝ≥0∞) ^ 2 * edist p.1 p.2 ^ 2 ∂π) ^ (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow ((lintegral_map_le _ hff.aemeasurable).trans ?_) (by norm_num)
        refine lintegral_mono fun p => ?_
        rw [← mul_pow]
        exact pow_le_pow_left' (hf p.1 p.2) 2
      _ = _ := by
        rw [lintegral_const_mul' _ _ (by simp), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

theorem WassersteinMap.proof : WassersteinMap.Stmt := by
  intro X Y _ _ _ _ _ _ μ ν _ _ L f hf
  refine ⟨?_, fun _ hπ => map_coupling_rms hf hπ⟩
  have : Nonempty {π : Measure (X × X) // IsCoupling μ ν π} := by
    exact ⟨μ.prod ν, by simp, by simp⟩
  unfold wasserstein2
  rw [iInf_subtype', iInf_subtype', ENNReal.mul_iInf (fun h => absurd h ENNReal.coe_ne_top)]
  exact le_iInf fun π =>
    iInf_le_of_le ⟨_, (map_coupling_rms hf π.2).1⟩ (map_coupling_rms hf π.2).2

end SigmaModel.Bg
