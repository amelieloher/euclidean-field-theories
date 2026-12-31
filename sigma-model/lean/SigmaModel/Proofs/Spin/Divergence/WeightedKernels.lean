module

public import SigmaModel.Proofs.Spin.Divergence.SpatialEnvelope
public import SigmaModel.Proofs.Loc.Score.Kinetic
public import SigmaModel.Proofs.Exp.FarPrediction.Moments
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Obs.Covariance.Covariance

/-!
# Weighted rows of the folded Gaussian kernels

L3349–L3356. Exponential kernel estimates dominate the slower
scale-dependent weight of the finite inverse.
-/

public section

namespace SigmaModel.SpinDivergence

open Bg

theorem inverse_weight_exp {c : ℝ} (hc : 0 < c) :
    ∃ α B : ℝ, 0 < α ∧ 0 < B ∧ α ≤ c / 4 ∧
      ∀ σ d : ℝ, 1 ≤ σ → 0 ≤ d →
        spinInverseWeight α σ d ≤ B * Real.exp (c * d) := by
  let α := min 1 (c / 4)
  have hα : 0 < α := lt_min zero_lt_one (by positivity)
  obtain ⟨B,hB,hpoly⟩ := FarPrediction.polynomial_le_exp (a := c/2) (by positivity) 10
  refine ⟨α, B, hα, hB, min_le_right _ _, fun σ d hσ hd => ?_⟩
  have hσ' : 1 ≤ σ^6 := one_le_pow₀ hσ
  have hd' : α*d/σ^6 ≤ c/2*d := by
    calc
      _ ≤ α*d := div_le_self (mul_nonneg hα.le hd) hσ'
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((min_le_right 1 (c/4)).trans (by linarith)) hd
  have hp : (1+α*d)^10 ≤ (1+d)^10 := by
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add_right (mul_le_of_le_one_left hd (min_le_left _ _)) _
  unfold spinInverseWeight
  calc
    _ ≤ (1+d)^10 * Real.exp (c/2*d) := by
      gcongr
    _ ≤ (B * Real.exp (c/2*d)) * Real.exp (c/2*d) :=
      mul_le_mul_of_nonneg_right (hpoly d hd) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem covariance_exponential_rows (A : ℕ → ℝ) (F : FormClass) (L : ℕ) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
      ∀ g : StepGrid, g.IsRegular A → g.side = L →
      ∀ (κ : Lattice → ℝ) (P : Lattice → Lattice → ℝ),
        IsForm F κ → g.IsCovariance κ P →
      ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X]
        (T : Periods X) (U : Periods Y), T.IsCoarse g U →
        KernelLe (fun x y => (T.graphDist x y : ℝ)) c
          (foldKernel T.lift T.proj P) B B := by
  obtain ⟨c,B,hc,hB,H⟩ := Covariance.proof A F L
  refine ⟨c/2, B, by positivity, hB, ?_⟩
  intro g hg hL κ P hκ hP X Y _ _ _ T U hTU
  obtain ⟨_, P₀, _, hp, hk, _⟩ := H g hg hL κ hκ
  apply LocScore.foldedGraphBound T hc.le
  · exact fun t ht x y => LocScore.covariancePeriodInvariant T U hg hκ hP hTU t ht x y
  · rwa [hp P hP]

theorem lifted_weighted_row {X : Type} [AddCommGroup X] [Fintype X]
    (T : Periods X) (n : ℕ) {c B α A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (P : X → X → ℝ) (hP : KernelLe (fun x y => (T.graphDist x y : ℝ)) c P B B)
    (σ : ℝ) (hσ : 1 ≤ σ)
    (hw : ∀ σ d : ℝ, 1 ≤ σ → 0 ≤ d →
      spinInverseWeight α σ d ≤ A * Real.exp (c*d)) (i : X × Fin n) :
    ∑ j, spinInverseWeight α σ (T.dist i.1 j.1) * |spinCovCoords n P i j| ≤ A*B := by
  classical
  rw [Fintype.sum_prod_type]
  have he (y : X) : (∑ j : Fin n, spinInverseWeight α σ (T.dist i.1 y) *
      |spinCovCoords n P i (y,j)|) =
      spinInverseWeight α σ (T.dist i.1 y) * |P i.1 y| := by
    simp only [spinCovCoords, apply_ite abs, abs_zero, mul_ite, mul_zero]
    rw [Finset.sum_eq_single i.2]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp_rw [he]
  calc
    _ ≤ ∑ y, A * (Real.exp (c*(T.graphDist i.1 y : ℝ)) * |P i.1 y|) := by
      apply Finset.sum_le_sum
      intro y _
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact (hw σ _ hσ (Tools.dist_nonneg _ _ _)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (Tools.dist_le_graphDist T _ _) hc.le)) hA)
    _ = _ * (∑ y, Real.exp (c*(T.graphDist i.1 y : ℝ)) * |P i.1 y|) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [tsum_fintype, Real.norm_eq_abs] using (hP.1 i.1).2) hA

/-- For the Neumann derivative envelope, weighted row multiplication
requires a column bound on the Hessian and a row bound on the covariance. -/
theorem envelope_weighted_row {I : Type} [Fintype I] [DecidableEq I]
    (w : I → I → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hdiag : ∀ i, w i i = 1) (htri : ∀ i j k, w i k ≤ w i j * w j k)
    (P H : Matrix I I ℝ) (s : I → ℝ) (A B C : ℝ) (hA : 0 ≤ A)
    (hH : ∀ i j, 0 ≤ H i j) (hs : ∀ i, 0 ≤ s i)
    (hProw : ∀ i, ∑ j, w i j * |P i j| ≤ A)
    (hHcol : ∀ j, ∑ i, w j i * H i j ≤ B)
    (hscore : ∑ i, s i * Real.sqrt (P i i) ≤ C) (j : I) :
    ∑ k, w j k * |spinInverseEnvelope P s H j k| ≤ A*B+C := by
  have hscore₀ : 0 ≤ ∑ i, s i * Real.sqrt (P i i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hs i) (Real.sqrt_nonneg _)
  have he (k : I) : 0 ≤ spinInverseEnvelope P s H j k := by
    unfold spinInverseEnvelope
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hH i j) (abs_nonneg _))
      (by split <;> positivity)
  simp_rw [abs_of_nonneg (he _), spinInverseEnvelope, mul_add, Finset.sum_add_distrib]
  have hd : (∑ k, w j k * (if j = k then ∑ i, s i * Real.sqrt (P i i) else 0)) =
      ∑ i, s i * Real.sqrt (P i i) := by
    rw [Finset.sum_eq_single j]
    · simp [hdiag]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  rw [hd]
  apply add_le_add _ hscore
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i, (w j i * H i j) * (∑ k, w i k * |P i k|) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      calc
        _ ≤ (w j i * w i k) * (H i j * |P i k|) :=
          mul_le_mul_of_nonneg_right (htri j i k) (mul_nonneg (hH i j) (abs_nonneg _))
        _ = _ := by ring
    _ ≤ ∑ i, (w j i * H i j) * A := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hProw i) (mul_nonneg (hw j i) (hH i j))
    _ = A * ∑ i, w j i * H i j := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hHcol j) hA

end SigmaModel.SpinDivergence
