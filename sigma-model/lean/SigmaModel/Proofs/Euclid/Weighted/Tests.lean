module

public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets
public import SigmaModel.Statements.Euclid.Gibbs
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Compact smooth tests and L² pairings for the weak equation at P2:L2566. -/

public section

namespace SigmaModel.EuclidWeighted

open MeasureTheory Finset
open scoped ENNReal NNReal
noncomputable section

/-- Compact smooth scalar functions have polynomially bounded jets of every order. -/
theorem compact_polynomialJets {I : Type*} [Fintype I] {v : (I → ℝ) → ℝ}
    (hv : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) v) (hc : HasCompactSupport v) :
    Bg.HasPolynomialJets v := by
  refine ⟨hv, fun r => ?_⟩
  obtain ⟨C, hC⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) r).exists_bound_of_continuous
    (hv.continuous_iteratedFDeriv (by simp))
  refine ⟨max C 0, 0, le_max_right _ _, fun z => ?_⟩
  rw [pow_zero, mul_one]
  exact (hC z).trans (le_max_left C 0)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d j : ℕ}
variable {W : EuclidCoords ι d → ℝ} {b γ : ℝ}
variable {u : EuclidCoords ι d → EuclidTensor ι d j}

theorem mass_memLp (hW : EuclidPotential W γ)
    (hu : ∀ A, MemLp (fun z => u z A) 2 (euclidLaw b W)) (A : EuclidIndex ι d j) :
    MemLp (fun z => euclidMass W z (u z) A) 2 (euclidLaw b W) := by
  obtain ⟨K, hK⟩ := hW.2.2.2
  have hH : ∀ a c, Continuous (fun z => euclidHess W z a c) := by
    intro a c
    have ha := (Bg.HasPolynomialJetsAlgebra.proof W W hW.2.1 hW.2.1).2.2.2.2 a
    exact ((Bg.HasPolynomialJetsAlgebra.proof _ _ ha ha).2.2.2.2 c).1.continuous
  apply memLp_finsetSum
  intro k _
  apply memLp_finsetSum
  intro c _
  apply ((hu (Function.update A k c)).norm.const_mul (max K 0)).mono'
  · exact (hH (A k) c).aestronglyMeasurable.mul (hu _).aestronglyMeasurable
  · filter_upwards with z
    rw [norm_mul, Real.norm_eq_abs]
    gcongr
    exact (hK z (A k) c).trans (le_max_left _ _)

private theorem mass_sum {Y : Type*} [Fintype Y]
    (u : Y → EuclidTensor ι d j) (z : EuclidCoords ι d) (A : EuclidIndex ι d j) :
    euclidMass W z (∑ y, u y) A = ∑ y, euclidMass W z (u y) A := by
  simp only [euclidMass, Finset.sum_apply, mul_sum]
  rw [sum_congr rfl (fun k _ => sum_comm), sum_comm]

/-- Finite sums of solutions solve the equation with the summed source. -/
theorem sum_solves (hn : EuclidNormalize.Stmt) (hb : 0 < b) (hW : EuclidPotential W γ)
    {Y : Type*} [Fintype Y] (f u : Y → EuclidCoords ι d → EuclidTensor ι d j)
    (du : Y → EuclidCoords ι d → EuclidIndex ι d j → EuclidCoord ι d → ℝ)
    (hs : ∀ y, EuclidSolves b W (f y) (u y) (du y)) :
    EuclidSolves b W (fun z => ∑ y, f y z) (fun z => ∑ y, u y z)
      (fun z => ∑ y, du y z) := by
  let μ := euclidLaw b W
  have hpoly (g : EuclidCoords ι d → ℝ) (hg : Bg.HasPolynomialJets g) :
      MemLp g 2 μ := by
    simpa only [ENNReal.coe_ofNat] using (hn d γ b W hb hW).2.2.2 g hg 2
  have hdu (A : EuclidIndex ι d j) (c : EuclidCoord ι d) :
      MemLp (fun z => ∑ y, du y z A c) 2 μ :=
    memLp_finsetSum _ fun y _ => (hs y).1.2.1 A c
  have hu (A : EuclidIndex ι d j) : MemLp (fun z => ∑ y, u y z A) 2 μ :=
    memLp_finsetSum _ fun y _ => (hs y).1.1 A
  have hf (A : EuclidIndex ι d j) : MemLp (fun z => ∑ y, f y z A) 2 μ :=
    memLp_finsetSum _ fun y _ => (hs y).2.1 A
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [Finset.sum_apply] using hu
  · simpa only [Finset.sum_apply] using hdu
  · intro A c φ hφ
    have hp := compact_polynomialJets hφ.1 hφ.2
    have hp' := (Bg.HasPolynomialJetsAlgebra.proof φ φ hp hp).2.2.2.2 c
    have h1 := hpoly φ hp
    have hgrad := (Bg.HasPolynomialJetsAlgebra.proof W W hW.2.1 hW.2.1).2.2.2.2 c
    have hh := (Bg.HasPolynomialJetsAlgebra.proof _ _ hgrad hp).2.1
    have h2 : MemLp (fun z => b * euclidGrad W z c * φ z - Bg.coordDeriv c φ z) 2 μ := by
      convert ((hpoly _ hh).const_mul b).sub (hpoly _ hp') using 1
      funext z
      simp only [euclidGrad, Pi.mul_apply, Pi.sub_apply]
      ring
    simp only [Finset.sum_apply, sum_mul]
    have hi1 (y : Y) : Integrable (fun z => du y z A c * φ z) μ :=
      ((hs y).1.2.1 A c).integrable_mul h1
    have hi2 (y : Y) : Integrable
        (fun z => u y z A * (b * euclidGrad W z c * φ z - Bg.coordDeriv c φ z)) μ :=
      ((hs y).1.1 A).integrable_mul h2
    rw [integral_finsetSum _ (fun y _ => hi1 y), integral_finsetSum _ (fun y _ => hi2 y)]
    exact sum_congr rfl fun y _ => (hs y).1.2.2 A c φ hφ
  · simpa only [Finset.sum_apply] using hf
  · intro v hv
    have hv2 (A : EuclidIndex ι d j) := hpoly _ (hv A)
    have hvd (A : EuclidIndex ι d j) (c : EuclidCoord ι d) :=
      hpoly _ ((Bg.HasPolynomialJetsAlgebra.proof _ _ (hv A) (hv A)).2.2.2.2 c)
    have hL (y : Y) : Integrable (fun z =>
        b⁻¹ * (∑ A, ∑ c, du y z A c * Bg.coordDeriv c (fun t => v t A) z) +
        ∑ A, euclidMass W z (u y z) A * v z A) μ := by
      apply Integrable.add
      · apply Integrable.const_mul
        exact integrable_finsetSum _ fun A _ => integrable_finsetSum _ fun c _ =>
          ((hs y).1.2.1 A c).integrable_mul (hvd A c)
      · exact integrable_finsetSum _ fun A _ =>
          (mass_memLp hW (hs y).1.1 A).integrable_mul (hv2 A)
    have hR (y : Y) : Integrable (fun z => ∑ A, f y z A * v z A) μ :=
      integrable_finsetSum _ fun A _ => ((hs y).2.1 A).integrable_mul (hv2 A)
    rw [show (fun z => b⁻¹ * (∑ A, ∑ c, (∑ y, du y z) A c *
          Bg.coordDeriv c (fun t => v t A) z) +
        ∑ A, euclidMass W z (∑ y, u y z) A * v z A) =
        (fun z => ∑ y, (b⁻¹ * (∑ A, ∑ c, du y z A c *
          Bg.coordDeriv c (fun t => v t A) z) +
          ∑ A, euclidMass W z (u y z) A * v z A)) by
      funext z
      simp only [Finset.sum_apply, sum_mul, mass_sum, sum_add_distrib, mul_sum]
      congr 1
      · rw [sum_congr rfl (fun A _ => sum_comm), sum_comm]
      · rw [sum_comm]]
    rw [show (fun z => ∑ A, (∑ y, f y z) A * v z A) =
        (fun z => ∑ y, ∑ A, f y z A * v z A) by
      funext z
      simp only [Finset.sum_apply, sum_mul]
      rw [sum_comm]]
    rw [integral_finsetSum _ (fun y _ => hL y), integral_finsetSum _ (fun y _ => hR y)]
    exact sum_congr rfl fun y _ => (hs y).2.2 v hv

end
end SigmaModel.EuclidWeighted
