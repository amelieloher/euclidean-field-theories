module

public import Phi44.Statements.S12.ResponseIdentities
import Phi44.Proofs.S1314.TwoGrad.Band
import Phi44.Proofs.S1314.TwoGrad.WeakLinear

/-!
# Weak equation for the response increment

The spin components of two normalized responses cancel in the
increment at line 5228. Applying (e.identities) to each response
gives the generator formula at line 5234.
-/

open MeasureTheory

namespace Phi44.Proofs.TwoGrad

/-- The increment belongs to the domain of the weak generator and
satisfies the formula of line 5234. -/
public theorem response_increment_generator (hIdent : ResponseIdentities.Stmt)
    {L : ℕ} [NeZero L] (mass g : ℝ) (hg : 0 < g) (k : TorusSite L)
    (A : ℝ → ℝ) (Z : ℝ → TorusField L → ℂ) (G : ℝ → TorusField L → TorusSite L → ℂ)
    (hResp : IsResponseFamily (torusGibbs L mass g) (wave k) (waveCoeff k) A Z G)
    (R r q : ℝ) (hR : 0 < R) (hr : 0 < r)
    (hαR : 0 < responseCoeff (torusGibbs L mass g) (wave k) (Z R))
    (hαr : 0 < responseCoeff (torusGibbs L mass g) (wave k) (Z r)) :
    let μ := torusGibbs L mass g
    let X := wave k
    let α := fun s => responseCoeff μ X (Z s)
    let W := fun s => nonlinearResponse μ X (Z s)
    IsWeakGenerator μ (fun ψ => (q : ℂ) * (W R ψ / α R - W r ψ / α r))
      (fun ψ x => (q : ℂ) * (G R ψ x / α R - G r ψ x / α r))
      (fun ψ => (q : ℂ) * (((R ^ 2)⁻¹ : ℝ) * W R ψ / α R -
        (((r ^ 2)⁻¹ : ℝ) : ℂ) * W r ψ / α r +
        ((((α r)⁻¹ - (α R)⁻¹) * (sqNorm μ X).toReal⁻¹ : ℝ) : ℂ) * X ψ)) := by
  dsimp only
  let μ := torusGibbs L mass g
  let X := wave k
  let α := fun s => responseCoeff μ X (Z s)
  let W := fun s => nonlinearResponse μ X (Z s)
  let n := (sqNorm μ X).toReal
  let cR : ℂ := ↑q / ↑(α R)
  let cr : ℂ := -(↑q / ↑(α r))
  let J (s : ℝ) (ψ : TorusField L) : ℂ :=
    -(((n⁻¹ : ℝ) : ℂ) * X ψ - (((s ^ 2)⁻¹ : ℝ) : ℂ) * W s ψ)
  have hJR : IsWeakGenerator μ (Z R) (G R) (J R) :=
    by simpa only [J, n, μ, X, W, Complex.ofReal_inv, Complex.ofReal_pow] using
      (hIdent L mass g hg k A Z G hResp R hR).2.2.2.2.2
  have hJr : IsWeakGenerator μ (Z r) (G r) (J r) :=
    by simpa only [J, n, μ, X, W, Complex.ofReal_inv, Complex.ofReal_pow] using
      (hIdent L mass g hg k A Z G hResp r hr).2.2.2.2.2
  have combine (u v : ℂ) :
      cR * u + cr * v = (q : ℂ) * (u / (α R : ℂ) - v / (α r : ℂ)) := by
    dsimp only [cR, cr]
    simp only [div_eq_mul_inv]
    ring
  have hF : (fun ψ => cR * Z R ψ + cr * Z r ψ) =
      fun ψ => (q : ℂ) * (W R ψ / (α R : ℂ) - W r ψ / (α r : ℂ)) := by
    funext ψ
    rw [combine, normalized_response_sub μ X (Z R) (Z r) ψ hαR hαr]
  have hG : (fun ψ x => cR * G R ψ x + cr * G r ψ x) =
      fun ψ x => (q : ℂ) * (G R ψ x / (α R : ℂ) - G r ψ x / (α r : ℂ)) :=
    funext fun ψ => funext fun x => combine (G R ψ x) (G r ψ x)
  have hJ : (fun ψ => cR * J R ψ + cr * J r ψ) = fun ψ =>
      (q : ℂ) * ((((R ^ 2)⁻¹ : ℝ) : ℂ) * W R ψ / (α R : ℂ) -
        (((r ^ 2)⁻¹ : ℝ) : ℂ) * W r ψ / (α r : ℂ) +
        ((((α r)⁻¹ - (α R)⁻¹) * n⁻¹ : ℝ) : ℂ) * X ψ) := by
    funext ψ
    rw [combine]
    simp only [J, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_inv, div_eq_mul_inv]
    ring
  have hgen := weakGenerator_lincomb hJR hJr cR cr
  rw [hF, hG, hJ] at hgen
  exact hgen

end Phi44.Proofs.TwoGrad
