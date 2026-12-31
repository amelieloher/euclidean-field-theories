module

public import KPZ.Defs.Noise
public import KPZ.Defs.Products
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Comparing bridge masses with periodic and planar white noise -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- Lemma 10.1 (Torus and plane).

"Let ω be a deterministic probability measure on ℝ² × ℝ², and let Mˡ and M∞ be its masses
on [s,t], s < t, with an active set I, driven by the noise of 𝕋ₗ and of the plane. If
φ ∈ C²(0,∞) is concave and |φ(z)| + z|φ′(z)| + z²|φ″(z)| ≤ Cφ(1+z+|log z|), then
E[φ(Mˡ)] ≤ E[φ(M∞)]. In particular E[log Mˡ] ≤ E[log M∞], and for real u and
1 ≤ p < ∞, ‖(log Mˡ − u)₊‖ₚ ≤ ‖(log M∞ − u)₊‖ₚ + p + 1."

The noises can live on different spaces since the comparisons use marginal laws.
Use `0 < d ≤ l < ∞`, `v ≥ 0` and no window (the covariance comparison holds throughout
this range, including the deterministic case v = 0). Positivity and finiteness of both masses
justify the real logarithms and the tests; all stated real means are integrable. The two
positive-part norms are finite and are compared in ℝ≥0∞. -/
def PeriodicMassComparison.Stmt : Prop :=
  ∀ (η : Mollifier) (p : ℝ), 1 ≤ p →
  ∀ (l : ℝ≥0∞), l < ⊤ →
  ∀ (Ωl : Type) [MeasurableSpace Ωl] (Pl : Measure Ωl) [IsProbabilityMeasure Pl]
    (ξl : NoiseSpace l → Ωl → ℝ), IsRegularWhiteNoise l ξl Pl →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ (d v : ℝ), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
  ∀ (s t : ℝ), s < t → ∀ I : Set ℝ, IsActiveSet I →
  ∀ ν : Measure (Plane × Plane), IsProbabilityMeasure ν →
    let Ml := mass η d v ξl I s t (Kernel.const Ωl ν)
    let M := mass η d v ξ I s t (Kernel.const Ω ν)
    let Ll := fun ω => Real.log (Ml ω).toReal
    let L := fun ω => Real.log (M ω).toReal
    (∀ᵐ ω ∂Pl, 0 < Ml ω ∧ Ml ω < ⊤) ∧ (∀ᵐ ω ∂P, 0 < M ω ∧ M ω < ⊤) ∧
    (∀ (φ : ℝ → ℝ) (Cφ : ℝ), ContDiffOn ℝ 2 φ (Set.Ioi 0) →
      ConcaveOn ℝ (Set.Ioi 0) φ →
      (∀ z > 0, |φ z| + z * |deriv φ z| + z ^ 2 * |deriv (deriv φ) z| ≤
        Cφ * (1 + z + |Real.log z|)) →
      Integrable (fun ω => φ (Ml ω).toReal) Pl ∧ Integrable (fun ω => φ (M ω).toReal) P ∧
      (∫ ω, φ (Ml ω).toReal ∂Pl) ≤ ∫ ω, φ (M ω).toReal ∂P) ∧
    Integrable Ll Pl ∧ Integrable L P ∧ (∫ ω, Ll ω ∂Pl) ≤ (∫ ω, L ω ∂P) ∧
    ∀ u : ℝ,
      MemLp (fun ω => max (Ll ω - u) 0) (ENNReal.ofReal p) Pl ∧
      MemLp (fun ω => max (L ω - u) 0) (ENNReal.ofReal p) P ∧
      eLpNorm (fun ω => max (Ll ω - u) 0) (ENNReal.ofReal p) Pl ≤
        eLpNorm (fun ω => max (L ω - u) 0) (ENNReal.ofReal p) P + ENNReal.ofReal (p + 1)

end KPZ
