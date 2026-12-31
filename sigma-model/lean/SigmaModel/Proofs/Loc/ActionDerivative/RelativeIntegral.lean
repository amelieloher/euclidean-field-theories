module

public import SigmaModel.Proofs.Loc.ActionDerivative.CompactIntegral
public import SigmaModel.Proofs.Loc.ActionDerivative.Jets

/-! Relative derivatives are preserved by integration against the microscopic
reference law in `LocActionDerivative` (L2760). -/

public section

namespace SigmaModel.LocDerivative

open MeasureTheory

theorem compact_integral_relative {E D Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [SecondCountableTopology Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {F : E × D → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) {g : Ω → D} (hg : Continuous g) {r : ℕ} {x : E} {B : ℝ}
    (h : ∀ z, JetBound r (fun t => F (t, g z)) x (F (x, g z)) B) :
    JetBound r (fun t => ∫ z, F (t, g z) ∂μ) x (∫ z, F (x, g z) ∂μ) B := by
  intro j hj
  rw [(compact_integral μ hF hg).2 j x, ← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  have hc := (continuous_section_jet hF hg j).comp
    ((continuous_const (y := x)).prodMk continuous_id)
  have hf := (hF.continuous.comp ((continuous_const (y := x)).prodMk hg)).mul
    (continuous_const (y := B ^ j))
  exact integral_mono
    (hc.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun z => h z j hj)

theorem compact_integral_weighted_relative {E D Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [SecondCountableTopology Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : E × D → ℝ} {P : D → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hP : ContDiff ℝ (⊤ : ℕ∞) P) {g : Ω → D} (hg : Continuous g) {r : ℕ} {x : E} {B : ℝ}
    (hp : ∀ z, 0 ≤ P (g z))
    (h : ∀ z, JetBound r (fun t => F (t, g z)) x (F (x, g z)) B) :
    JetBound r (fun t => ∫ z, P (g z) * F (t, g z) ∂μ) x
      (∫ z, P (g z) * F (x, g z) ∂μ) B := by
  refine compact_integral_relative μ ((hP.comp contDiff_snd).mul hF) hg fun z => ?_
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun t => F (t, g z)) :=
    hF.comp (contDiff_prodMk_left (g z))
  change JetBound r (fun t => P (g z) * F (t, g z)) x (P (g z) * F (x, g z)) B
  simpa only [smul_eq_mul, abs_of_nonneg (hp z)] using (h z).const_smul hc (P (g z))

end SigmaModel.LocDerivative
