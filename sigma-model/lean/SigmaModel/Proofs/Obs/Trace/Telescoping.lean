module

public import SigmaModel.Proofs.Obs.Trace.Normal
public import SigmaModel.Proofs.Obs.Trace.Centered
public import SigmaModel.Proofs.Obs.Trace.Green

/-! Telescope the centred covariance squares on a finite tower (L899-L913). -/

public section

open scoped Matrix

namespace SigmaModel.ObsTrace

/-- Mean-zero projection in the finite site space. -/
@[expose] noncomputable def centerMatrix (X : Type) [Fintype X] [DecidableEq X] :
    Matrix X X ℝ := 1 - meanMatrix X

theorem center_symmetric (X : Type) [Fintype X] [DecidableEq X] :
    (centerMatrix X)ᵀ = centerMatrix X := by
  rw [centerMatrix, Matrix.transpose_sub, Matrix.transpose_one]
  rfl

/-- The centred inverses and their identities along a finite torus chain. -/
structure GreenFamily (D : TraceTower) (X : TorusChain) [∀ i, DecidableEq (X.Grp i)] where
  G : ∀ i, Matrix (X.Grp i) (X.Grp i) ℝ
  left : ∀ i, D.foldedK X i * G i = centerMatrix (X.Grp i)
  right : ∀ i, G i * D.foldedK X i = centerMatrix (X.Grp i)
  project : ∀ i, G i * centerMatrix (X.Grp i) = G i
  symmetric : ∀ i, (G i)ᵀ = G i

namespace GreenFamily

variable {D : TraceTower} {X : TorusChain} [∀ i, DecidableEq (X.Grp i)] (E : GreenFamily D X)

theorem project_left (i : ℕ) : centerMatrix (X.Grp i) * E.G i = E.G i := by
  have h := congrArg Matrix.transpose (E.project i)
  simpa only [Matrix.transpose_mul, E.symmetric, center_symmetric] using h

private theorem center_read {U V : Type} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (T : Matrix U V ℝ) (ht : ∀ x, ∑ y, T x y = 1) :
    centerMatrix U * T * centerMatrix V = centerMatrix U * T := by
  have h := projected_read T (meanMatrix U) (meanMatrix V) (fun _ _ => rfl)
    (fun _ _ => rfl) ht
  change centerMatrix U * T * (1 - meanMatrix V) = _
  rw [Matrix.mul_sub, Matrix.mul_one]
  change _ - (1 - meanMatrix U) * T * meanMatrix V = _
  rw [h, sub_zero]

theorem green_step {j i : ℕ} (hX : X.IsCompatible D.grid j) (hi : i < j) :
    centerMatrix (X.Grp i) *
      (D.foldedCov X i + D.foldedPred X i * E.G (i + 1) * (D.foldedPred X i)ᵀ) *
      centerMatrix (X.Grp i) = E.G i := by
  obtain ⟨hKC,hKP⟩ := D.folded_normals X hX hi
  have h := projected_read (D.foldedPred X i) (meanMatrix (X.Grp i))
    (meanMatrix (X.Grp (i + 1))) (fun _ _ => rfl) (fun _ _ => rfl) (D.foldedPred_mass X i)
  have hJ : meanMatrix (X.Grp (i + 1)) * (D.foldedPred X i)ᵀ *
      centerMatrix (X.Grp i) = 0 := by
    change centerMatrix (X.Grp i) * D.foldedPred X i * meanMatrix (X.Grp (i + 1)) = 0 at h
    have hh := congrArg Matrix.transpose h
    simpa only [Matrix.transpose_mul, Matrix.transpose_zero, center_symmetric,
      show (meanMatrix (X.Grp (i + 1)))ᵀ = meanMatrix (X.Grp (i + 1)) from rfl,
      Matrix.mul_assoc] using hh
  exact centered_step (D.foldedK X i) (D.foldedCov X i) (E.G i) (centerMatrix (X.Grp i))
    (D.foldedK X (i + 1)) (E.G (i + 1)) (meanMatrix (X.Grp (i + 1)))
    (D.foldedAvg X i) (D.foldedPred X i) (E.right i) (E.project i)
    hKC hKP (E.left (i + 1)) hJ

@[expose] noncomputable def contribution (D : TraceTower) (X : TorusChain)
    [∀ i, DecidableEq (X.Grp i)] (k h : ℕ) : Matrix (X.Grp k) (X.Grp k) ℝ :=
  centerMatrix (X.Grp k) * D.foldedVariance X k h * centerMatrix (X.Grp k)

@[expose] noncomputable def residual (k h : ℕ) : Matrix (X.Grp k) (X.Grp k) ℝ :=
  centerMatrix (X.Grp k) * D.foldedRow X k h * E.G (k + h) *
    (D.foldedRow X k h)ᵀ * centerMatrix (X.Grp k)

private theorem residual_step {j k h : ℕ} (hX : X.IsCompatible D.grid j) (hh : k + h < j) :
    E.residual k h = contribution D X k h + E.residual k (h + 1) := by
  let R := centerMatrix (X.Grp k)
  let S := centerMatrix (X.Grp (k + h))
  let T := D.foldedRow X k h
  let P := D.foldedPred X (k + h)
  let C := D.foldedCov X (k + h)
  let H := E.G (k + h + 1)
  have hread : R * T * S = R * T := center_read T (D.foldedRow_mass X k h)
  have hreadT : S * Tᵀ * R = Tᵀ * R := by
    have he := congrArg Matrix.transpose hread
    simpa only [Matrix.transpose_mul, show Rᵀ = R from center_symmetric _,
      show Sᵀ = S from center_symmetric _, Matrix.mul_assoc] using he
  have hStep : S * (C + P * H * Pᵀ) * S = E.G (k + h) := E.green_step hX hh
  change R * T * E.G (k + h) * Tᵀ * R = _
  calc
    _ = R * T * (S * (C + P * H * Pᵀ) * S) * Tᵀ * R := by rw [hStep]
    _ = (R * T * S) * (C + P * H * Pᵀ) * (S * Tᵀ * R) := by
      simp only [Matrix.mul_assoc]
    _ = (R * T) * (C + P * H * Pᵀ) * (Tᵀ * R) := by rw [hread, hreadT]
    _ = R * (T * C * Tᵀ) * R + R * (T * P) * H * (T * P)ᵀ * R := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [contribution, D.foldedVariance_eq X hX hh, residual, D.foldedRow_succ X hX hh]
      rfl

theorem telescope {j k m : ℕ} (hX : X.IsCompatible D.grid j) (hm : k + m ≤ j) :
    E.G k = (∑ h ∈ Finset.range m, contribution D X k h) + E.residual k m := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, residual,
      D.foldedRow_zero, Nat.add_zero, Matrix.transpose_one, Matrix.mul_one]
    rw [E.project_left k, E.project k]
  | succ m ih =>
    rw [ih (by omega), E.residual_step hX (by omega), Finset.sum_range_succ]
    abel

end GreenFamily

end SigmaModel.ObsTrace
