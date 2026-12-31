module

public import SigmaModel.Proofs.Drift.JetDefects.WickReconstruct
public import SigmaModel.Statements.Drift.FiniteParts2
import all SigmaModel.Proofs.Drift.MapFolding.ActionSlots
import SigmaModel.Proofs.Drift.MapFolding.FiniteMapAlgebra
import SigmaModel.Proofs.Drift.MapFolding.SchurFold
import SigmaModel.Proofs.Drift.PlaneMap.FiniteSmooth

/-!
# Reconstruction of the nonconstant finite action, L2264–2271

The finite map records the homogeneous quadratic, quartic and sextic
parts of the two conditional Gaussian cumulants.
-/

public section

open Finset
open scoped Matrix

namespace SigmaModel.DriftJetDefects

open DriftMapFold ActionMonomial

noncomputable section

/-- Summing inserted site derivatives recovers the diagonal derivative.
Adapted from sigma-model, `SigmaModel/Proofs/Drift/FiniteExpansion/Chart.lean`.
-/
theorem derivative_diag {X : Type} [Fintype X] [DecidableEq X] {d m : ℕ}
    (f : (X → Amb d) → ℝ) (v : X → Amb d) :
    (driftDerivative (m := m) f).diag v = iteratedFDeriv ℝ m f 0 (fun _ => v) := by
  let D := iteratedFDeriv ℝ m f 0
  change (∑ I : Fin m → X, D (fun i => Pi.single (I i) (v (I i)))) = D (fun _ => v)
  have h := D.map_sum (fun (_ : Fin m) (x : X) => Pi.single x (v x))
  rw [LinearMap.sum_single_apply] at h
  exact h.symm

private theorem gaussian_degree_reconstruct {d : ℕ} {J X Y : Type}
    [Fintype J] [Fintype X] [DecidableEq X] [Fintype Y]
    (weight : J → ℝ) (hw : (∑ j, weight j) ≠ 0) (site : Y → J → X)
    (T : DriftTensors d X) (C : Matrix X X ℝ)
    (hF : ∀ I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, T.F I w = A w)
    (hG : ∀ I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, T.G I w = A w)
    (hC : C.PosSemidef) (fallback : X × Fin d) (v : Y → Amb d) :
    let Q : Matrix Y X ℝ := fun y x => ∑ j, if site y j = x then weight j else 0
    homogeneousSum {0, 2, 4} (fun v => (driftGaussianTerms Q T C v).1) v =
      (driftGaussianTerms Q T C v).1 ∧
    homogeneousSum {0, 2, 4, 6} (fun v => (driftGaussianTerms Q T C v).2) v =
      (driftGaussianTerms Q T C v).2 := by
  intro Q
  obtain ⟨a₁, a₂, hT⟩ := actionTerms_slot_sum weight hw site T hF hG
  have hK : (Matrix.of (fun x y : X × Fin d => if x.2 = y.2 then C x.1 y.1 else 0)).PosSemidef := by
    have he : Matrix.of (fun x y : X × Fin d => if x.2 = y.2 then C x.1 y.1 else 0) =
        Matrix.kronecker C (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext x y
      by_cases h : x.2 = y.2 <;> simp [Matrix.one_apply, h]
    rw [he]
    exact hC.kronecker Matrix.PosSemidef.one
  apply gaussian_reconstruct Q T C (firstActionMonomial T a₁ site)
    (secondActionMonomial T a₂ site) hT _ _ fallback v hK
  · rintro (i | i | i) <;> simp [firstActionMonomial, tensorMonomial, blockMonomial, areaQuadratic]
  · rintro (i | i | i) <;> simp [secondActionMonomial, tensorMonomial, blockMonomial, areaQuartic]

/-- The nonconstant effective action is the finite map evaluated on diagonals
with the respective scale powers. -/
theorem output_action_reconstruct {d : ℕ} {J X Y : Type}
    [Fintype J] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (weight : J → ℝ) (hw : ∑ j, weight j = 1) (site : Y → J → X)
    (T : DriftTensors d X) (Q : Matrix Y X ℝ)
    (hQ : Q = (fun y x => ∑ j, if site y j = x then weight j else 0))
    (hF : ∀ I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, T.F I w = A w)
    (hG : ∀ I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, T.G I w = A w)
    (hC : ((Matrix.of T.K + Qᵀ * Q)⁻¹ : Matrix X X ℝ).PosSemidef)
    (fallback : X × Fin d) (t : ℝ) (v : Y → Amb d) :
    driftFiniteOutputAction Q T t v =
      (driftFiniteMap Q T t 2).diag v / 2 +
      t * (driftFiniteMap Q T t 4).diag v / 24 +
      t ^ 2 * (driftFiniteMap Q T t 6).diag v / 720 + driftFiniteAreaAction t v := by
  let C := (Matrix.of T.K + Qᵀ * Q)⁻¹
  let S : Matrix Y Y ℝ := 1 - Q * C * Qᵀ
  let G₁ (v : Y → Amb d) := (driftGaussianTerms Q T C v).1
  let G₂ (v : Y → Amb d) := (driftGaussianTerms Q T C v).2
  have hQ' (y : Y) : (∑ x, Q y x) ≠ 0 := by
    rw [hQ, Finset.sum_comm]
    simpa using hw.trans_ne one_ne_zero
  have hre := hQ.symm ▸ gaussian_degree_reconstruct weight (by rw [hw]; norm_num)
    site T C hF hG hC fallback v
  have h₁ : G₁ v - G₁ 0 =
      (iteratedFDeriv ℝ 2 G₁ 0 (fun _ => v)) / 2 +
      (iteratedFDeriv ℝ 4 G₁ 0 (fun _ => v)) / 24 := by
    have hh := hre.1
    norm_num [homogeneousSum, iteratedFDeriv_zero_apply, G₁] at hh
    change G₁ v - G₁ 0 = _
    linarith
  have h₂ : G₂ v - G₂ 0 =
      (iteratedFDeriv ℝ 2 G₂ 0 (fun _ => v)) / 2 +
      (iteratedFDeriv ℝ 4 G₂ 0 (fun _ => v)) / 24 +
      (iteratedFDeriv ℝ 6 G₂ 0 (fun _ => v)) / 720 := by
    have hh := hre.2
    norm_num [homogeneousSum, iteratedFDeriv_zero_apply, G₂] at hh
    change G₂ v - G₂ 0 = _
    linarith
  have hS (x y : Y) : S x y = S y x := by
    have hCt : Cᵀ = C := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hC.isHermitian.eq
    have hs : Sᵀ = S := by
      simp only [S, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose, hCt, Matrix.mul_assoc]
    exact congrFun (congrFun hs y) x
  have hj (m : ℕ) (I : Fin m → Y) (w : Fin m → Amb d) :=
    finite_map_eq_corrections Q T t m
      (DriftPlaneMap.gaussian_terms_smooth (n := m) Q T C hQ' hF hG).1.contDiffAt
      (DriftPlaneMap.gaussian_terms_smooth (n := m) Q T C hQ' hF hG).2.contDiffAt I w
  have hj₂ (I : Fin 2 → Y) (w : Fin 2 → Amb d) : driftFiniteMap Q T t 2 I w =
      S (I 0) (I 1) * inner ℝ (w 0) (w 1) +
      t * driftDerivative G₁ I w + t ^ 2 * driftDerivative G₂ I w := by
    have h := hj 2 I w
    change driftFiniteMap Q T t 2 I w =
      driftDerivative (driftFiniteQuadratic S) I w +
      t * driftDerivative G₁ I w + t ^ 2 * driftDerivative G₂ I w at h
    unfold driftFiniteQuadratic at h
    rw [quadratic_entry S hS] at h
    exact h
  have hj₄ (I : Fin 4 → Y) (w : Fin 4 → Amb d) : driftFiniteMap Q T t 4 I w =
      driftDerivative G₁ I w + t * driftDerivative G₂ I w := by
    have h := hj 4 I w
    change driftFiniteMap Q T t 4 I w =
      0 + driftDerivative G₁ I w + t ^ 1 * driftDerivative G₂ I w at h
    simpa only [zero_add, pow_one] using h
  have hj₆ (I : Fin 6 → Y) (w : Fin 6 → Amb d) : driftFiniteMap Q T t 6 I w =
      driftDerivative G₂ I w := by
    have h := hj 6 I w
    change driftFiniteMap Q T t 6 I w = 0 + 0 + t ^ 0 * driftDerivative G₂ I w at h
    simpa only [zero_add, pow_zero, one_mul] using h
  have hm₂ : (driftFiniteMap Q T t 2).diag v =
      2 * driftFiniteQuadratic S v +
      t * iteratedFDeriv ℝ 2 G₁ 0 (fun _ => v) +
      t ^ 2 * iteratedFDeriv ℝ 2 G₂ 0 (fun _ => v) := by
    unfold DriftTensor.diag
    simp_rw [hj₂, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hq : (∑ I : Fin 2 → Y, S (I 0) (I 1) * inner ℝ (v (I 0)) (v (I 1))) =
        2 * driftFiniteQuadratic S v := by
      rw [← (finTwoArrowEquiv Y).symm.sum_comp]
      simp [driftFiniteQuadratic, Fintype.sum_prod_type]
      ring
    rw [hq]
    change 2 * driftFiniteQuadratic S v + t * (driftDerivative G₁).diag v +
      t ^ 2 * (driftDerivative G₂).diag v = _
    rw [derivative_diag, derivative_diag]
  have hm₄ : (driftFiniteMap Q T t 4).diag v =
      iteratedFDeriv ℝ 4 G₁ 0 (fun _ => v) +
      t * iteratedFDeriv ℝ 4 G₂ 0 (fun _ => v) := by
    unfold DriftTensor.diag
    simp_rw [hj₄, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (driftDerivative G₁).diag v + t * (driftDerivative G₂).diag v = _
    rw [derivative_diag, derivative_diag]
  have hm₆ : (driftFiniteMap Q T t 6).diag v =
      iteratedFDeriv ℝ 6 G₂ 0 (fun _ => v) := by
    unfold DriftTensor.diag
    simp_rw [hj₆]
    exact derivative_diag G₂ v
  rw [hm₂, hm₄, hm₆]
  change driftFiniteQuadratic S v + t * G₁ v + t ^ 2 * G₂ v -
    (driftFiniteQuadratic S 0 + t * G₁ 0 + t ^ 2 * G₂ 0) + driftFiniteAreaAction t v = _
  have hz : driftFiniteQuadratic S (0 : Y → Amb d) = 0 := by simp [driftFiniteQuadratic]
  rw [hz]
  linear_combination t * h₁ + t ^ 2 * h₂

end

end SigmaModel.DriftJetDefects
