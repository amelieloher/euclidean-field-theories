module

public import Phi44.Statements.S1314.Columns
import Phi44.Proofs.S1314.TwoGrad.OneFormBilinear
import Phi44.Proofs.S1314.TwoGrad.WeakDomain
import Phi44.Proofs.S1314.TwoGrad.WeakLinear

/-!
# Differentiating a response equation in the form sense

The corrector column identity (e.Ncolumn) converts the weak
response gradient into a solution of the one-form resolvent
equation. This supplies the intertwining used at line 5285.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.TwoGrad

variable {L : ℕ} [NeZero L]

private theorem hVecDomain_congr_ae {μ : Measure (TorusField L)}
    (hμ : (volume : Measure (TorusField L)) ≪ μ)
    {u v : TorusField L → TorusSite L → ℂ}
    {U : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hu : HVecDomain μ u U) (hv : ∀ i, (fun φ => u φ i) =ᵐ[μ] fun φ => v φ i) :
    HVecDomain μ v U := by
  intro i
  exact ⟨weakGrad_congr_ae hμ (hu i).1 (hv i) (fun _ => EventuallyEq.rfl),
    (hu i).2.ae_eq ((hv i).mono fun φ h => congrArg (fun z : ℂ => (φ i : ℂ) * z) h)⟩

private theorem hForm_congr_ae {μ : Measure (TorusField L)} (mass g : ℝ)
    (w : TorusField L → TorusSite L → ℂ) (W U : TorusSite L → TorusField L → TorusSite L → ℂ)
    {u v : TorusField L → TorusSite L → ℂ}
    (h : ∀ i, (fun φ => u φ i) =ᵐ[μ] fun φ => v φ i) :
    hForm μ mass g w W u U = hForm μ mass g w W v U := by
  unfold hForm
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr h] with φ hφ
  simp only [hφ]

private theorem pairing_congr_ae {μ : Measure (TorusField L)}
    (w : TorusField L → TorusSite L → ℂ)
    {u v : TorusField L → TorusSite L → ℂ}
    (h : ∀ i, (fun φ => u φ i) =ᵐ[μ] fun φ => v φ i) :
    l2InnerField μ w u = l2InnerField μ w v := by
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr h] with φ hφ
  simp only [hφ]

/-- At zero momentum the form action of a response gradient is
`A ∂X - R⁻² G`. The column identity makes this a statement on the
full one-form domain. -/
public theorem response_gradient_form (hBridge : CorrectorResponseBridge.Stmt)
    {mass g r A : ℝ} (hg : 0 < g) (hr : 0 < r)
    (hD : HasGibbsDensity (gibbsEnergy L mass g))
    (Z : TorusField L → ℂ) (G N : TorusField L → TorusSite L → ℂ)
    (GN : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hZ : IsResponse (torusGibbs L mass g) (wave 0) (waveCoeff 0) r A Z G)
    (hN : IsCorrector (torusGibbs L mass g) mass g r N GN) :
    ∃ GG, HVecDomain (torusGibbs L mass g) G GG ∧
      ∀ v V, HVecDomain (torusGibbs L mass g) v V →
        hForm (torusGibbs L mass g) mass g v V G GG =
          l2InnerField (torusGibbs L mass g) v
            (fun φ x => (A : ℂ) * waveCoeff 0 x - (((r ^ 2)⁻¹ : ℝ) : ℂ) * G φ x) := by
  let μ := torusGibbs L mass g
  let l := ((L : ℂ) ^ 2)⁻¹
  let c := ((r ^ 2 * A : ℝ) : ℂ) * l
  let G' (φ : TorusField L) (x : TorusSite L) := c * N φ x
  let GG (x : TorusSite L) (φ : TorusField L) (y : TorusSite L) := c * GN x φ y
  have hn : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne L)
  have he (x : TorusSite L) : (fun φ => G' φ x) =ᵐ[μ] fun φ => G φ x := by
    filter_upwards [((hBridge L mass g hg r hr A Z G hZ N GN hN).2 x).1] with φ hφ
    change c * N φ x = _
    rw [show c * N φ x = l * (((r ^ 2 * A : ℝ) : ℂ) * N φ x) by dsimp [c]; ring, ← hφ]
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hdom : HVecDomain μ G' GG := by
    simpa only [zero_mul, add_zero, G', GG] using hVecDomain_lincomb hN.2.2.1 hN.2.2.1 c 0
  have hμ : (volume : Measure (TorusField L)) ≪ μ := absolutelyContinuous_tilted hD.1
  refine ⟨GG, hVecDomain_congr_ae hμ hdom he, ?_⟩
  intro v V hv
  have hP := hN.2.2.2 v V hv
  rw [← hForm_congr_ae mass g v V GG he]
  have h₁ : hForm μ mass g v V G' GG = c * hForm μ mass g v V N GN := by
    simpa only [zero_mul, add_zero, G', GG] using hForm_lincomb mass g hv hN.2.2.1 hN.2.2.1 c 0
  have h₂ : c * l2InnerField μ v N = l2InnerField μ v G := by
    rw [← pairing_congr_ae v he]
    simpa only [zero_mul, add_zero, G'] using (l2InnerField_lincomb
      (fun i => (hv i).1.1) (fun i => (hN.2.2.1 i).1.1) (fun i => (hN.2.2.1 i).1.1) c 0).symm
  have hprob : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  have hconst : l2InnerField μ v (fun _ x => waveCoeff 0 x) = l * l2InnerField μ v (fun _ _ => 1) := by
    simpa only [waveCoeff_zero_eq, zero_mul, add_zero, mul_one, l] using
      l2InnerField_lincomb (fun i => (hv i).1.1)
        (fun _ => memLp_const (1 : ℂ)) (fun _ => memLp_const (1 : ℂ)) l 0
  have hscalar : c * (((r ^ 2)⁻¹ : ℝ) : ℂ) = (A : ℂ) * l := by
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only [c, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
    field_simp [hr']
  have hf (x : TorusSite L) : MemLp (fun _ : TorusField L => waveCoeff 0 x) 2 μ := memLp_const _
  rw [show (fun φ x => (A : ℂ) * waveCoeff 0 x - ((r ^ 2)⁻¹ : ℝ) * G φ x) =
    (fun φ x => (A : ℂ) * waveCoeff 0 x + (-(((r ^ 2)⁻¹ : ℝ) : ℂ)) * G φ x) by
      funext φ x; ring, l2InnerField_lincomb (fun i => (hv i).1.1) hf hZ.2.1.2.1,
      hconst, h₁, ← h₂, ← mul_assoc, ← hscalar]
  linear_combination c * hP

end Phi44.Proofs.TwoGrad
