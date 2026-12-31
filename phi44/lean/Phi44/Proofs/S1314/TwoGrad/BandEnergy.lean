module

public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.S1314.Columns
import Phi44.Proofs.S1314.TwoGrad.ResponseEnergy
import Phi44.Proofs.S1314.TwoGrad.Band

/-!
# One-form energy of the normalized response increment

The spin energy of the vector (∂F) equals the second
moment of the generator in line 5234.
-/

open MeasureTheory

namespace Phi44.Proofs.TwoGrad

/-- The generator and the vector energy use the same normalized
coefficients as the response increment. -/
public theorem response_increment_energy (hIdent : ResponseIdentities.Stmt)
    (hBridge : CorrectorResponseBridge.Stmt) {L : ℕ} [NeZero L] {mass g : ℝ} (hg : 0 < g)
    (hD : HasGibbsDensity (gibbsEnergy L mass g))
    (hX : MemLp (wave (0 : TorusSite L)) 2 (torusGibbs L mass g))
    (A : ℝ → ℝ) (Z : ℝ → TorusField L → ℂ) (G : ℝ → TorusField L → TorusSite L → ℂ)
    (hResp : IsResponseFamily (torusGibbs L mass g) (wave 0) (waveCoeff 0) A Z G)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    {NR Nr : TorusField L → TorusSite L → ℂ}
    {UR Ur : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hNR : IsCorrector (torusGibbs L mass g) mass g R NR UR)
    (hNr : IsCorrector (torusGibbs L mass g) mass g r Nr Ur)
    (q : ℝ) :
    let μ := torusGibbs L mass g
    let X := wave (0 : TorusSite L)
    let α := fun s => responseCoeff μ X (Z s)
    let W := fun s => nonlinearResponse μ X (Z s)
    0 < α R → 0 < α r →
    let F (φ : TorusField L) := (q : ℂ) * (W R φ / (α R : ℂ) - W r φ / (α r : ℂ))
    let GF (φ : TorusField L) (x : TorusSite L) := (q : ℂ) * (G R φ x / (α R : ℂ) - G r φ x / (α r : ℂ))
    let h (φ : TorusField L) := (q : ℂ) * ((((R ^ 2)⁻¹ : ℝ) : ℂ) * W R φ / (α R : ℂ) -
        (((r ^ 2)⁻¹ : ℝ) : ℂ) * W r φ / (α r : ℂ) +
        ((((α r)⁻¹ - (α R)⁻¹) * (sqNorm μ X).toReal⁻¹ : ℝ) : ℂ) * X φ)
    IsWeakGenerator μ F GF h ∧ ∃ GG, HVecDomain μ GF GG ∧
      (hForm μ mass g GF GG GF GG).re = (sqNorm μ h).toReal := by
  intro μ X α W hαR hαr F GF h
  let cR : ℂ := ↑q / ↑(α R)
  let cr : ℂ := -(↑q / ↑(α r))
  let J (s : ℝ) (φ : TorusField L) : ℂ :=
    -((((sqNorm μ X).toReal⁻¹ : ℝ) : ℂ) * X φ - (((s ^ 2)⁻¹ : ℝ) : ℂ) * W s φ)
  have hc (u v : ℂ) :
      cR * u + cr * v = (q : ℂ) * (u / (α R : ℂ) - v / (α r : ℂ)) := by
    dsimp only [cR, cr]
    simp only [div_eq_mul_inv]
    ring
  have hF : (fun φ => cR * Z R φ + cr * Z r φ) = F := by
    funext φ
    rw [hc]
    exact congrArg ((q : ℂ) * ·) (normalized_response_sub μ X (Z R) (Z r) φ hαR hαr).symm
  have hG : (fun φ x => cR * G R φ x + cr * G r φ x) = GF :=
    funext fun φ => funext fun x => hc (G R φ x) (G r φ x)
  have hh : (fun φ => cR * J R φ + cr * J r φ) = h := by
    funext φ
    rw [hc]
    dsimp only [J,h]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_inv, div_eq_mul_inv]
    ring
  have hProof := response_linear_gradient_energy hIdent hBridge hg hD hX A Z G hResp hR hr hNR hNr cR cr
  change IsWeakGenerator μ (fun φ => cR * Z R φ + cr * Z r φ)
    (fun φ x => cR * G R φ x + cr * G r φ x) (fun φ => cR * J R φ + cr * J r φ) ∧
      ∃ GG, HVecDomain μ (fun φ x => cR * G R φ x + cr * G r φ x) GG ∧
        (hForm μ mass g (fun φ x => cR * G R φ x + cr * G r φ x) GG
          (fun φ x => cR * G R φ x + cr * G r φ x) GG).re =
        (sqNorm μ (fun φ => cR * J R φ + cr * J r φ)).toReal at hProof
  rwa [hF,hG,hh] at hProof

end Phi44.Proofs.TwoGrad
