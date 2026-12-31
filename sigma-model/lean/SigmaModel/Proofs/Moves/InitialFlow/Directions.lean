module

public import SigmaModel.Proofs.Moves.InitialFlow.EnergyCurve
public import SigmaModel.Proofs.Moves.Caps.DescendingCaps
public import SigmaModel.Proofs.Moves.PairTrace.Pair

/-! The linear slope and symmetric curvature matrix for CompactInitialFlowTests, P2:L1592. -/

public section

namespace SigmaModel.CompactInitialFlowTests

open Compact PairTrace MoveCaps MeasureTheory
open scoped InnerProductSpace

noncomputable section

variable {n : ℕ}

private theorem matrixPair_sub (A B : Matrix (Fin n) (Fin n) ℝ) (z : Amb n) :
    matrixPair (A - B) z z = matrixPair A z z - matrixPair B z z := by
  simp only [matrixPair, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

private theorem matrixPair_scale (s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (z : Amb n) :
    matrixPair (s • A) z z = s * matrixPair A z z := by
  simp only [matrixPair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem matrixPair_id (z : Sph n) :
    matrixPair (1 : Matrix (Fin n) (Fin n) ℝ) z z = 1 := by
  calc
    _ = ⟪(z : Amb n), (z : Amb n)⟫_ℝ := by
      rw [PiLp.inner_apply]
      simp [matrixPair, Matrix.one_apply, mul_ite, ite_mul, pow_two]
    _ = 1 := by simp

private def symOuter (u v : Amb n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (u i * v j + v i * u j) / 2

private theorem matrixPair_outer (u v z : Amb n) :
    matrixPair (fun i j => u i * v j) z z = ⟪u, z⟫_ℝ * ⟪v, z⟫_ℝ := by
  simp only [matrixPair, PiLp.inner_apply, Real.inner_apply]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem matrixPair_symOuter (u v z : Amb n) :
    matrixPair (symOuter u v) z z = ⟪u, z⟫_ℝ * ⟪v, z⟫_ℝ := by
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => u i * v j
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => v i * u j
  have h : symOuter u v = (2 : ℝ)⁻¹ • (A + B) := by
    ext i j
    change (u i * v j + v i * u j) / 2 = (2 : ℝ)⁻¹ * (u i * v j + v i * u j)
    ring
  have hadd (A B : Matrix (Fin n) (Fin n) ℝ) :
      matrixPair (A + B) z z = matrixPair A z z + matrixPair B z z := by
    simp only [matrixPair, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  rw [h, matrixPair_scale, hadd]
  rw [show matrixPair A z z = _ from matrixPair_outer u v z,
    show matrixPair B z z = _ from matrixPair_outer v u z]
  ring

private def curvatureMatrix (a b : ℝ) (u v : Amb n) : Matrix (Fin n) (Fin n) ℝ :=
  let r := ⟪u, v⟫_ℝ
  let A := a*r-b
  let B := b*r-a
  (a*A + b*B) • 1 - (2*a*A) • symOuter u u -
    (2*b*B) • symOuter v v - (a*B+b*A) • symOuter u v

private theorem curvatureMatrix_transpose (a b : ℝ) (u v : Amb n) :
    (curvatureMatrix a b u v).transpose = curvatureMatrix a b u v := by
  ext i j
  simp only [curvatureMatrix, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, eq_comm (a := j), symOuter]
  ring

private theorem curvatureMatrix_eval (a b : ℝ) (z u v : Sph n) :
    matrixPair (curvatureMatrix a b (u : Amb n) (v : Amb n)) (z : Amb n) z =
      deriv (deriv (pairDeficit a b z u v)) 0 := by
  rw [(pairDeficit_hasDerivAt_deriv a b 0 z u v).deriv]
  simp only [projectedFlow_zero, curvatureMatrix, matrixPair_sub, matrixPair_scale,
    matrixPair_id, matrixPair_symOuter, real_inner_comm (z : Amb n) (u : Amb n),
    real_inner_comm (z : Amb n) (v : Amb n), pairCurvature]
  ring

private def slopeVector (a b : ℝ) (u v : Amb n) : Amb n :=
  (a * ⟪u, v⟫_ℝ - b) • u + (b * ⟪u, v⟫_ℝ - a) • v

private theorem slopeVector_eval (a b : ℝ) (z u v : Sph n) :
    ⟪slopeVector a b u v, (z : Amb n)⟫_ℝ = deriv (pairDeficit a b z u v) 0 := by
  rw [(pairDeficit_deriv a b z u v 0).deriv]
  simp only [projectedFlow_zero, slopeVector, inner_add_left, real_inner_smul_left,
    real_inner_comm _ (z : Amb n)]

private theorem matrixPair_sum {ι : Type*} (S : Finset ι)
    (A : ι → Matrix (Fin n) (Fin n) ℝ) (z : Amb n) :
    matrixPair (∑ e ∈ S, A e) z z = ∑ e ∈ S, matrixPair (A e) z z := by
  simp only [matrixPair, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := S)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private theorem directional_forms {R : ℕ} [NeZero R] (η : Site R R → ℝ)
    (q : Config (Site R R) n) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (v : Amb n), A.transpose = A ∧
      (∀ z : Sph n, matrixPair A z z = flowSecond η (torusEnergy 1) q z) ∧
      ∀ z : Sph n, ⟪v, (z : Amb n)⟫_ℝ = flowFirst η (torusEnergy 1) q z := by
  let A (e : Bond R) := curvatureMatrix (η e.1) (η e.tip) (q e.1 : Amb n) (q e.tip)
  let v (e : Bond R) := slopeVector (η e.1) (η e.tip) (q e.1 : Amb n) (q e.tip)
  refine ⟨∑ e, A e, ∑ e, v e, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun e _ => curvatureMatrix_transpose _ _ _ _
  · intro z
    rw [energyCurve_flowSecond, (energyCurve_second η q z 0).deriv, matrixPair_sum]
    exact Finset.sum_congr rfl fun e _ => curvatureMatrix_eval _ _ _ _ _
  · intro z
    rw [energyCurve_flowFirst, (energyCurve_deriv η q z 0).deriv, sum_inner]
    exact Finset.sum_congr rfl fun e _ => slopeVector_eval _ _ _ _ _

/-- A trace bound and a uniform bound on directional curvature give measurable
downhill caps of uniformly positive mass for the unit-temperature energy. -/
theorem initial_caps (n : ℕ) (hn : 3 ≤ n) (M h : ℝ) (hh : 0 < h) (hM : 0 < M) :
    ∃ m : ℝ, 0 < m ∧ ∀ R [NeZero R], ∀ (η : Site R R → ℝ) (q : Config (Site R R) n),
      (∀ z : Sph n, |flowSecond η (torusEnergy 1) q z| ≤ M) →
      flowTrace η (torusEnergy 1) q ≤ -5 * n * h →
      let good : Set (Sph n) := {z |
        flowFirst η (torusEnergy 1) q z ≤ 0 ∧ flowSecond η (torusEnergy 1) q z ≤ -4 * h}
      MeasurableSet good ∧ ENNReal.ofReal m ≤ sphUnif n good := by
  obtain ⟨m, hm, hcap⟩ := CompactDescendingCaps.proof n hn M h hh hM
  refine ⟨m, hm, ?_⟩
  intro R _ η q hbound htrace
  obtain ⟨A, v, hA, hsecond, hfirst⟩ := directional_forms η q
  have hdiag (i : Fin n) : A i i = matrixPair A (basisSpin i : Amb n) (basisSpin i : Amb n) := by
    simp [matrixPair, basisSpin, PiLp.single_apply, ite_mul, mul_ite]
  have ht : (∑ i : Fin n, A i i) ≤ -5 * n * h := by
    simp_rw [hdiag, hsecond]
    exact htrace
  have hc := hcap A v hA (fun z => by
    change |matrixPair A z z| ≤ M
    rw [hsecond]
    exact hbound z) ht
  change (MeasurableSet {z : Sph n | ⟪v, (z : Amb n)⟫_ℝ ≤ 0 ∧
      matrixPair A z z ≤ -4 * h} ∧ ENNReal.ofReal m ≤ sphUnif n
      {z : Sph n | ⟪v, (z : Amb n)⟫_ℝ ≤ 0 ∧ matrixPair A z z ≤ -4 * h}) at hc
  simp_rw [hfirst, hsecond] at hc
  exact hc

end
end SigmaModel.CompactInitialFlowTests
