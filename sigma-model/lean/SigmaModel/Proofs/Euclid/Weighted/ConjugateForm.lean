module

public import SigmaModel.Proofs.Euclid.Weighted.CoreSequence

/-! Conjugation of the weak equation by constant index weights, P2:L2566. -/

public section

namespace SigmaModel.EuclidWeighted

open MeasureTheory Finset
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d j : ℕ}
variable {b γ : ℝ} {W : EuclidCoords ι d → ℝ}
variable {u f : EuclidCoords ι d → EuclidTensor ι d j}
variable {du : EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ}

/-- Constant coordinate multipliers commute with the distributional derivative. -/
theorem weakJet_mul (hu : EuclidWeakJet b W u du) (k : EuclidIndex ι d j → ℝ) :
    EuclidWeakJet b W (fun z A => k A * u z A) (fun z A c => k A * du z A c) := by
  refine ⟨fun A => (hu.1 A).const_mul _, fun A c => (hu.2.1 A c).const_mul _, ?_⟩
  intro A c φ hφ
  simp_rw [mul_assoc, integral_const_mul]
  rw [hu.2.2 A c φ hφ]
  simp only [mul_assoc]

/-- Moving the constant diagonal multiplier to the compact test conjugates the mass
and leaves the weak derivative term unchanged. -/
theorem conjugate_weak (hn : EuclidNormalize.Stmt) (hb : 0 < b) (hW : EuclidPotential W γ)
    (hs : EuclidSolves b W f u du) (k : EuclidIndex ι d j → ℝ)
    (v : EuclidCoords ι d → EuclidTensor ι d j)
    (hv : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) v) (hvc : HasCompactSupport v) :
    (∫ z, b⁻¹ * (∑ A, ∑ c, (k A * du z A c) *
        Bg.coordDeriv c (fun t => v t A) z) +
      ∑ A, (k A * (euclidMass W z (u z) A - f z A)) * v z A ∂euclidLaw b W) = 0 := by
  let μ := euclidLaw b W
  let V := fun z A => k A * v z A
  have hvp (A : EuclidIndex ι d j) := compact_coord_poly hv hvc A
  have hVp (A : EuclidIndex ι d j) : Bg.HasPolynomialJets (fun z => V z A) := by
    exact (Bg.HasPolynomialJetsAlgebra.proof _ _
      ((Bg.HasPolynomialJetsAlgebra.proof _ _ (hvp A) (hvp A)).2.2.1 (k A)) (hvp A)).2.1
  have htest := hs.2.2 V hVp
  have hderiv (A : EuclidIndex ι d j) (c : EuclidCoord ι d) (z : EuclidCoords ι d) :
      Bg.coordDeriv c (fun t => V t A) z = k A * Bg.coordDeriv c (fun t => v t A) z := by
    unfold Bg.coordDeriv V
    rw [fderiv_const_mul ((hvp A).1.differentiable (by simp)).differentiableAt]
    rfl
  have hpoly (g : EuclidCoords ι d → ℝ) (hg : Bg.HasPolynomialJets g) :
      MemLp g 2 μ := by
    simpa only [ENNReal.coe_ofNat] using (hn d γ b W hb hW).2.2.2 g hg 2
  have hvi (A : EuclidIndex ι d j) := hpoly _ (hVp A)
  have hvd (A : EuclidIndex ι d j) (c : EuclidCoord ι d) :=
    hpoly _ ((Bg.HasPolynomialJetsAlgebra.proof _ _ (hVp A) (hVp A)).2.2.2.2 c)
  have hiL : Integrable (fun z => b⁻¹ * (∑ A, ∑ c, du z A c *
      Bg.coordDeriv c (fun t => V t A) z) + ∑ A, euclidMass W z (u z) A * V z A) μ :=
    ((integrable_finsetSum _ fun A _ => integrable_finsetSum _ fun c _ =>
      (hs.1.2.1 A c).integrable_mul (hvd A c)).const_mul b⁻¹).add
      (integrable_finsetSum _ fun A _ => (mass_memLp hW hs.1.1 A).integrable_mul (hvi A))
  have hiR : Integrable (fun z => ∑ A, f z A * V z A) μ :=
    integrable_finsetSum _ fun A _ => (hs.2.1 A).integrable_mul (hvi A)
  have he (z : EuclidCoords ι d) :
      b⁻¹ * (∑ A, ∑ c, (k A * du z A c) * Bg.coordDeriv c (fun t => v t A) z) +
      ∑ A, k A * (euclidMass W z (u z) A - f z A) * v z A =
      (b⁻¹ * (∑ A, ∑ c, du z A c * Bg.coordDeriv c (fun t => V t A) z) +
        ∑ A, euclidMass W z (u z) A * V z A) - ∑ A, f z A * V z A := by
    simp_rw [hderiv]
    have heq : (∑ A, ∑ c, k A * du z A c * Bg.coordDeriv c (fun t => v t A) z) =
        ∑ A, ∑ c, du z A c * (k A * Bg.coordDeriv c (fun t => v t A) z) := by
      exact sum_congr rfl fun A _ => sum_congr rfl fun c _ => by ring
    rw [heq, add_sub_assoc, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun A _ => by dsimp [V]; ring
  simp_rw [he]
  rw [integral_sub hiL hiR, htest, sub_self]

end
end SigmaModel.EuclidWeighted
