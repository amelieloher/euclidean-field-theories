module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S8a.StepObjects
import Phi44.Proofs.S8a.StepA.Contraction
import Phi44.Proofs.S8a.StepA.Quadratic
import Phi44.Proofs.S8a.StepA.Readout
import Phi44.Proofs.S8a.StepA.WickHessian

/-!
# The averaged Hessian of the renormalized energy

The input remainder has the fitted Hessian mean. The Gaussian
interpolation transports that matrix, the output Wick polynomial has
zero averaged Hessian, and the variance supplies the term with
the sunset kernel (paper lines 2050–2053).
-/

open Matrix MeasureTheory

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t r g : ℝ}

private theorem stepA_quadCombine {L : ℕ} [NeZero L]
    (M A : Matrix (TorusSite L) (TorusSite L) ℝ) (c : ℝ) (φ : TorusField L) :
    (1 / 2 : ℝ) * (φ ⬝ᵥ (M + c • A) *ᵥ φ) =
      (1 / 2) * (φ ⬝ᵥ M *ᵥ φ) + c * ((1 / 2) * (φ ⬝ᵥ A *ᵥ φ)) := by
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- The averaged Hessian of the input remainder equals the fitted
second-order matrix. -/
public theorem stepA_inputHessian {H : TorusField N → ℝ}
    (hC : (refCov b m N ν t).PosDef)
    (hT : (refInvDerivT b m N ν t)ᵀ = refInvDerivT b m N ν t)
    (hR : ContDiff ℝ 2 (stepVr b m N ν t r g H))
    (hi : ∀ xs, Integrable (fun φ => derivEntry 2 (stepVr b m N ν t r g H) φ xs)
      (refLaw b m N ν t)) :
    refAvgHessian b m N ν t (stepVr b m N ν t r g H) = coordF2 b m N t H ν r := by
  let R := stepVr b m N ν t r g H
  let P := quarticPart b m N ν t g
  let A := refInvDerivT b m N ν t
  let M := (refCov b m N ν t)⁻¹
  have hM : Mᵀ = M := hC.isHermitian.isSymm.inv.eq
  have hQ : (M + (ν * r) • A)ᵀ = M + (ν * r) • A := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, hM, hT]
  have hP : ContDiff ℝ 2 P := by unfold P quarticPart; simp only [Matrix.mulVec, dotProduct]; fun_prop
  let Z : TorusField N → ℝ := fun _ => 0
  have hZ : ContDiff ℝ 2 Z := contDiff_const
  have hZh (φ : TorusField N) (x y : TorusSite N) : hessian Z φ x y = 0 := by
    simp [Z, hessian, derivEntry, iteratedFDeriv_const_of_ne (by decide : 2 ≠ 0)]
  have he : H = fun φ => (1 / 2 : ℝ) * (φ ⬝ᵥ (M + (ν * r) • A) *ᵥ φ) +
      P φ + R φ - (1 / 2) * Z φ + Z φ + H 0 := by
    funext φ
    rw [stepA_quadCombine]
    dsimp [P, R, Z, stepVr, expandRemainder, refQuad, massQuad, M, A]
    simp
    ring
  have hiZ (x y : TorusSite N) : Integrable (fun φ => hessian Z φ x y) (refLaw b m N ν t) := by
    simp only [hZh]; exact integrable_zero _ _ _
  have ⟨_, hh⟩ := stepA_hessian_readout _ hQ H P R Z Z (H 0) he hP hR hZ hZ
    (fun x y => ⟨(stepA_wickHessian_avg hC x y).1, hi ![x, y], hiZ x y, hiZ x y⟩)
  have hP₀ : refAvgHessian b m N ν t P = 0 := by
    ext x y
    simpa only [refAvgHessian, Matrix.of_apply, Matrix.zero_apply] using (stepA_wickHessian_avg hC x y).2
  have hZ₀ : refAvgHessian b m N ν t Z = 0 := by
    ext x y
    simp only [refAvgHessian, Matrix.of_apply, hZh, integral_zero, Matrix.zero_apply]
  rw [hP₀, hZ₀, add_zero, smul_zero, sub_zero, add_zero] at hh
  unfold coordF2 coordB
  rw [hh]
  abel

/-- The second-order expansion gives the averaged Hessian identity
relative to the old stiffness. -/
public theorem stepA_outputHessian {H : TorusField (b * N) → ℝ} (R W E : TorusField N → ℝ)
    (c : ℝ) :
    let T := (b : ℝ)^2 * t
    let P := quarticPart b (m + 1) N ν T g
    let A := refInvDerivT b (m + 1) N ν T
    let M := (refCov b (m + 1) N ν T)⁻¹
    let F := coordF2 b m (b * N) t H ν r
    let J := refJ b m N ν t
    (refCov b (m + 1) N ν T).PosDef → Aᵀ = A →
    (rgStep b N H = fun φ => (1 / 2 : ℝ) * (φ ⬝ᵥ (M + ((b : ℝ)^2 * ν * r) • A) *ᵥ φ) +
      P φ + R φ - (1 / 2) * W φ + E φ + c) →
    ContDiff ℝ 2 P → ContDiff ℝ 2 R → ContDiff ℝ 2 W → ContDiff ℝ 2 E →
    (∀ x y, Integrable (fun φ => hessian P φ x y) (refLaw b (m + 1) N ν T) ∧
      Integrable (fun φ => hessian R φ x y) (refLaw b (m + 1) N ν T) ∧
      Integrable (fun φ => hessian W φ x y) (refLaw b (m + 1) N ν T) ∧
      Integrable (fun φ => hessian E φ x y) (refLaw b (m + 1) N ν T)) →
    (∀ x y, refAvgHessian b (m + 1) N ν T R x y =
      contractJ b m N ν t (fun xs => F (xs 0) (xs 1)) ![x, y]) →
    (∀ x y, refAvgHessian b (m + 1) N ν T W x y = ν^4 * g^2 * (12 * stepS b m N ν t x y)) →
    coordB b (m + 1) N T (rgStep b N H) ν =
      ((b : ℝ)^2 * ν * r) • A + Jᵀ * F * J + (-6 * ν^4 * g^2) • stepS b m N ν t +
        refAvgHessian b (m + 1) N ν T E := by
  intro T P A M F J hC hA he hP hR hW hE hi hr hw
  have hM : Mᵀ = M := hC.isHermitian.isSymm.inv.eq
  have hQ : (M + ((b : ℝ)^2 * ν * r) • A)ᵀ = M + ((b : ℝ)^2 * ν * r) • A := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, hM, hA]
  have h := (stepA_hessian_readout _ hQ (rgStep b N H) P R W E c he hP hR hW hE hi).2
  unfold coordB
  rw [h]
  ext x y
  have hp := (stepA_wickHessian_avg hC (g := g) x y).2
  simp only [stepA_contractJ_two, refAvgHessian, Matrix.of_apply] at hr hw
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    refAvgHessian, Matrix.of_apply]
  rw [hp, hr x y, hw x y]
  dsimp only [M, J]
  ring

end Phi44.Proofs
