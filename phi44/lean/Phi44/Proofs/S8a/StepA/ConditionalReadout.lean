module

public import Phi44.Proofs.S8a.StepA.Transport
import Phi44.Proofs.S8a.StepA.HessianExpansion

/-!
# Reading the transported Hessian in matrix form

The conditional average of the remainder Hessian is the two-index
transport of its input average, which is the fitted matrix.
This yields the Hessian identity on paper line 2053.
-/

open Matrix MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t r gm : ℝ} {H : TorusField (b * N) → ℝ}

/-- Assemble the order-two readout of the Gaussian step. -/
public theorem stepA_conditional_readout (R : TorusField (b * N) → ℝ) (W E : TorusField N → ℝ)
    (Q : Matrix (TorusSite N) (TorusSite N) ℝ) (c : ℝ) :
    let T := (b : ℝ)^2 * t
    let P := quarticPart b (m + 1) N ν T gm
    let U := fun z : TorusField N => ∫ φ, R φ ∂conditionalLaw b (refQuad b m (b * N) ν t) z
    let F := coordF2 b m (b * N) t H ν r
    let J := (refJ b m N ν t)ᵀ * F * refJ b m N ν t
    let S := stepS b m N ν t
    let Lt := refInvDerivT b (m + 1) N ν T
    let Ea := refAvgHessian b (m + 1) N ν T E
    (refCov b m (b * N) ν t).PosDef → (refCov b (m + 1) N ν T).PosDef →
    (refInvDerivT b m (b * N) ν t)ᵀ = refInvDerivT b m (b * N) ν t → Ltᵀ = Lt →
    R = stepVr b m (b * N) ν t r gm H →
    ContDiff ℝ 8 R → ContDiff ℝ 8 W → ContDiff ℝ 8 E →
    (∀ k, k ≤ 8 → StepAMeanIdentity (m := m) (ν := ν) (t := t) k R
      (fun z : TorusField N => conditionalLaw b (refQuad b m (b * N) ν t) z)) →
    (∀ x y, Integrable (fun φ => hessian P φ x y) (refLaw b (m + 1) N ν T) ∧
      Integrable (fun φ => hessian W φ x y) (refLaw b (m + 1) N ν T) ∧
      Integrable (fun φ => hessian E φ x y) (refLaw b (m + 1) N ν T)) →
    (∀ x y, refAvgHessian b (m + 1) N ν T W x y = ν^4 * gm^2 * (12 * S x y)) →
    Q = (refCov b (m + 1) N ν T)⁻¹ + ((b : ℝ)^2 * ν * r) • Lt →
    (rgStep b N H = fun z => (1 / 2 : ℝ) * (z ⬝ᵥ Q *ᵥ z) + P z + U z - (1 / 2) * W z + E z + c) →
    coordB b (m + 1) N T (rgStep b N H) ν = ((b : ℝ)^2 * ν * r) • Lt + J +
      (-6 * ν^4 * gm^2) • S + Ea := by
  intro T P U F J S Lt Ea hcf hcT hTF hTT hR hRc hWc hEc hMean hInt hWH hQ hExpansion
  have hRInput : ContDiff ℝ 2 (stepVr b m (b * N) ν t r gm H) := hR ▸ hRc.of_le (by norm_num)
  have hIInput (xs : Fin 2 → TorusSite (b * N)) : Integrable
      (fun φ => derivEntry 2 (stepVr b m (b * N) ν t r gm H) φ xs) (refLaw b m (b * N) ν t) :=
    hR ▸ (hMean 2 (by decide)).2.2.1 xs
  rw [hQ] at hExpansion
  have hInput := stepA_inputHessian hcf hTF
    hRInput hIInput
  have hUavg (x y : TorusSite N) :
      refAvgHessian b (m + 1) N ν ((b : ℝ)^2 * t) U x y =
      contractJ b m N ν t (fun xs => F (xs 0) (xs 1)) ![x, y] := by
    have hpt (xs : Fin 2 → TorusSite (b * N)) : refAvgDeriv b m (b * N) ν t 2 R xs =
        F (xs 0) (xs 1) := by
      have hxs : ![xs 0, xs 1] = xs := by funext i; fin_cases i <;> rfl
      have hh := congrFun (congrFun hInput (xs 0)) (xs 1)
      simpa only [refAvgHessian, hessian, Matrix.of_apply, hxs, refAvgDeriv, F, hR] using hh
    simpa only [refAvgHessian, Matrix.of_apply, hessian, refAvgDeriv, show (fun xs =>
      F (xs 0) (xs 1)) = refAvgDeriv b m (b * N) ν t 2 R from (funext hpt).symm]
      using ((hMean 2 (by decide)).2.2.2 ![x, y]).2.2
  have hPout : ContDiff ℝ 2 (quarticPart b (m + 1) N ν ((b : ℝ)^2 * t) gm) := by
    unfold quarticPart
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  exact stepA_outputHessian U W E c hcT hTT hExpansion
    hPout ((hMean 2 (by decide)).2.1.of_le (by simp)) (hWc.of_le (by norm_num)) (hEc.of_le (by norm_num))
    (fun x y => ⟨(hInt x y).1, ((hMean 2 (by decide)).2.2.2 ![x, y]).2.1, (hInt x y).2.1, (hInt x y).2.2⟩)
    hUavg hWH

end Phi44.Proofs
