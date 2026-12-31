module

public import SigmaModel.Proofs.Geom.Sampling.RowSum

/-!
# Comparison to the second moment matrix, P2:L3986
-/

@[expose] public section

namespace SigmaModel.Sampling

open scoped InnerProductSpace

noncomputable section

/-- Third absolute moment weight. -/
def momentWeight (K : Bg.Lattice → ℝ) (p : Bg.Lattice) : ℝ :=
  |K p| * (1 + ‖latticeVector p‖) ^ 3

theorem momentWeight_nonneg (K : Bg.Lattice → ℝ) (p : Bg.Lattice) :
    0 ≤ momentWeight K p := by
  unfold momentWeight
  positivity

theorem momentWeight_le (K : Bg.Lattice → ℝ) (p : Bg.Lattice) :
    |K p| * ‖latticeVector p‖ ^ 2 ≤ momentWeight K p ∧
    |K p| * ‖latticeVector p‖ ^ 3 ≤ momentWeight K p := by
  have h := norm_nonneg (latticeVector p)
  constructor <;> unfold momentWeight <;> apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  · nlinarith [sq_nonneg ‖latticeVector p‖]
  · exact pow_le_pow_left₀ h (by linarith) 3

private theorem coordinate_bound (p : Bg.Lattice) (i : Fin 2) :
    |(p i : ℝ)| ≤ ‖latticeVector p‖ := by
  simpa [latticeVector, Real.norm_eq_abs] using PiLp.norm_apply_le (latticeVector p) i

private theorem moment_summable {K : Bg.Lattice → ℝ} (hs : Summable (momentWeight K))
    (i j : Fin 2) : Summable (fun p => K p * (p i : ℝ) * (p j : ℝ)) := by
  apply Summable.of_norm
  apply hs.of_nonneg_of_le (fun p => norm_nonneg _)
  intro p
  simp only [Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ |K p| * ‖latticeVector p‖ ^ 2 := by
      rw [pow_two, ← mul_assoc]
      gcongr
      · exact coordinate_bound p i
      · exact coordinate_bound p j
    _ ≤ _ := (momentWeight_le K p).1

private theorem lattice_expansion (p : Bg.Lattice) :
    latticeVector p = ∑ i : Fin 2, (p i : ℝ) • EuclideanSpace.single i 1 := by
  have h := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (latticeVector p)
  rw [← h]
  simp [EuclideanSpace.basisFun_apply, latticeVector]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem linear_energy_expand (L : E2 →L[ℝ] F) (p : Bg.Lattice) :
    ‖L (latticeVector p)‖ ^ 2 =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (p i : ℝ) * (p j : ℝ) * ⟪L (EuclideanSpace.single i 1),
          L (EuclideanSpace.single j 1)⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, lattice_expansion p, map_sum]
  simp only [map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1))]
  ring

/-- The approximate second moment identity controls the quadratic form of any
linear map from the Euclidean plane. -/
theorem linear_moment_error {K : Bg.Lattice → ℝ} (hs : Summable (momentWeight K))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hm : ∀ i j : Fin 2,
      |(∑' p : Bg.Lattice, K p * (p i : ℝ) * (p j : ℝ)) +
        (if i = j then 2 else 0)| ≤ ε) (L : E2 →L[ℝ] F) :
    |(∑' p, K p * ‖L (latticeVector p)‖ ^ 2) +
      2 * ∑ i : Fin 2, ‖L (EuclideanSpace.single i 1)‖ ^ 2| ≤
        4 * ε * ‖L‖ ^ 2 := by
  classical
  let H := fun i j : Fin 2 => ⟪L (EuclideanSpace.single i 1),
    L (EuclideanSpace.single j 1)⟫_ℝ
  let m := fun i j : Fin 2 => ∑' p : Bg.Lattice, K p * (p i : ℝ) * (p j : ℝ)
  have hsum (i : Fin 2) : Summable (fun p : Bg.Lattice =>
      ∑ j : Fin 2, (K p * (p i : ℝ) * (p j : ℝ)) * H i j) :=
    summable_sum (s := Finset.univ) fun j _ => (moment_summable hs i j).mul_right (H i j)
  have he : (∑' p, K p * ‖L (latticeVector p)‖ ^ 2) =
      ∑ i : Fin 2, ∑ j : Fin 2, m i j * H i j := by
    calc
      _ = ∑' p : Bg.Lattice, ∑ i : Fin 2, ∑ j : Fin 2,
          (K p * (p i : ℝ) * (p j : ℝ)) * H i j := by
        apply tsum_congr
        intro p
        rw [linear_energy_expand, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [H]
        ring
      _ = _ := by
        rw [Summable.tsum_finsetSum (fun i _ => hsum i)]
        apply Finset.sum_congr rfl
        intro i _
        rw [Summable.tsum_finsetSum (fun j _ => (moment_summable hs i j).mul_right (H i j))]
        apply Finset.sum_congr rfl
        intro j _
        exact (moment_summable hs i j).tsum_mul_right _
  have hdiag : 2 * (∑ i : Fin 2, ‖L (EuclideanSpace.single i 1)‖ ^ 2) =
      ∑ i : Fin 2, ∑ j : Fin 2, (if i = j then 2 else 0) * H i j := by
    simp [H]
    ring
  have hH (i j : Fin 2) : |H i j| ≤ ‖L‖ ^ 2 := by
    have hb (i : Fin 2) : ‖L (EuclideanSpace.single i 1)‖ ≤ ‖L‖ := by
      simpa using L.le_opNorm (EuclideanSpace.single i 1)
    calc
      _ ≤ ‖L (EuclideanSpace.single i 1)‖ * ‖L (EuclideanSpace.single j 1)‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ _ := by rw [pow_two]; gcongr <;> apply hb
  rw [he, hdiag, ← Finset.sum_add_distrib]
  calc
    _ = |∑ i : Fin 2, ∑ j : Fin 2, (m i j + (if i = j then 2 else 0)) * H i j| := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ i : Fin 2, |∑ j : Fin 2, (m i j + (if i = j then 2 else 0)) * H i j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ε * ‖L‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hm i j) (hH i j) (abs_nonneg _) hε
    _ = _ := by simp; ring

end
end SigmaModel.Sampling
