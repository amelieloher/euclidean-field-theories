module

public import SigmaModel.Defs.Drift.Tensors
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Separation of the differentiated map entries

L2264–L2271 and L2435. The scalar Schur term is quadratic. For the remaining
terms the powers of the inverse coupling come outside the outer derivative.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapFold

theorem schur_quadratic_smooth {d : ℕ} {Y : Type} [Fintype Y]
    (K : Matrix Y Y ℝ) (m : ℕ) :
    ContDiff ℝ m (fun v : Y → Amb d =>
      (∑ x, ∑ y, K x y * inner ℝ (v x) (v y)) / 2) := by
  apply ContDiff.div_const
  apply ContDiff.sum
  intro x _
  apply ContDiff.sum
  intro y _
  exact contDiff_const.mul
    (ContDiff.inner ℝ (contDiff_apply ℝ (Amb d) x) (contDiff_apply ℝ (Amb d) y))

theorem finite_map_eq_corrections {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (Q : Matrix Y X ℝ) (T : DriftTensors d X) (t : ℝ)
    (m : ℕ)
    (h₁ : ContDiffAt ℝ m (fun v =>
      (driftGaussianTerms Q T (Matrix.of T.K + Qᵀ * Q)⁻¹ v).1) 0)
    (h₂ : ContDiffAt ℝ m (fun v =>
      (driftGaussianTerms Q T (Matrix.of T.K + Qᵀ * Q)⁻¹ v).2) 0)
    (I : Fin m → Y) (w : Fin m → Amb d) :
    let C := (Matrix.of T.K + Qᵀ * Q)⁻¹
    let S (v : Y → Amb d) :=
      (∑ x, ∑ y, (1 - Q * C * Qᵀ : Matrix Y Y ℝ) x y * inner ℝ (v x) (v y)) / 2
    let D := driftFiniteCorrections Q T m
    driftFiniteMap Q T t m I w =
      (if m = 2 then driftDerivative S I w else 0) +
      (if m = 2 then t * D.1 I w else if m = 4 then D.1 I w else 0) +
      t ^ (3 - m / 2) * D.2 I w := by
  intro C S D
  let G₁ (v : Y → Amb d) := (driftGaussianTerms Q T C v).1
  let G₂ (v : Y → Amb d) := (driftGaussianTerms Q T C v).2
  let a : ℝ := if m = 2 then 1 else 0
  let b : ℝ := if m = 2 then t else if m = 4 then 1 else 0
  let c : ℝ := t ^ (3 - m / 2)
  have hS : ContDiffAt ℝ m S 0 := (schur_quadratic_smooth _ m).contDiffAt
  have hF :
      driftFiniteMap Q T t m I w =
        driftDerivative (fun v => (a • S v + b • G₁ v) + c • G₂ v) I w := by
    unfold driftFiniteMap
    congr 1
    funext v
    change (if m = 2 then S v else 0) +
      (if m = 2 then t * G₁ v else if m = 4 then G₁ v else 0) + c * G₂ v = _
    by_cases h : m = 2 <;> by_cases h' : m = 4 <;> simp [a, b, h, h', smul_eq_mul]
  have hD₁ : ContDiffAt ℝ m G₁ 0 := h₁
  have hD₂ : ContDiffAt ℝ m G₂ 0 := h₂
  rw [hF]
  unfold driftDerivative
  let f₁ (v : Y → Amb d) := a • S v
  let f₂ (v : Y → Amb d) := b • G₁ v
  let f₃ (v : Y → Amb d) := c • G₂ v
  change iteratedFDeriv ℝ m ((f₁ + f₂) + f₃) 0 (fun i => Pi.single (I i) (w i)) = _
  have hf₁ : ContDiffAt ℝ m f₁ 0 := hS.const_smul a
  have hf₂ : ContDiffAt ℝ m f₂ 0 := hD₁.const_smul b
  have hf₃ : ContDiffAt ℝ m f₃ 0 := hD₂.const_smul c
  have hf₁₂ : ContDiffAt ℝ m (f₁ + f₂) 0 := hf₁.add hf₂
  rw [iteratedFDeriv_add_apply hf₁₂ hf₃, iteratedFDeriv_add_apply hf₁ hf₂]
  unfold f₁ f₂ f₃
  rw [iteratedFDeriv_const_smul_apply' hS, iteratedFDeriv_const_smul_apply' hD₁,
    iteratedFDeriv_const_smul_apply' hD₂]
  simp only [add_apply, smul_apply]
  by_cases h : m = 2 <;> by_cases h' : m = 4 <;>
    simp [D, driftFiniteCorrections, G₁, G₂, C, a, b, c, h, h', smul_eq_mul, driftDerivative]

end SigmaModel.DriftMapFold

