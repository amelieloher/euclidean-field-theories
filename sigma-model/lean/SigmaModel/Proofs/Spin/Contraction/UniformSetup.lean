module

public import SigmaModel.Proofs.Spin.Contraction.WindowRows
public import SigmaModel.Proofs.Spin.Contraction.UniformRowMass
public import SigmaModel.Proofs.Spin.Contraction.RealizedCovariance
public import SigmaModel.Proofs.Spin.Contraction.ChartMoments
public import SigmaModel.Proofs.Spin.Contraction.FinalArithmetic
public import SigmaModel.Proofs.Spin.Contraction.RealizedScore
public import SigmaModel.Proofs.Spin.Auxiliary.Windows

/-!
# The order of constants in the contraction

L3424 and L3470. Choose the side threshold before the degree, then
choose the size constant using only Gaussian site moments at fixed side.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory Bg
open scoped ENNReal

/-- Choose J simultaneously for the finitely many size moments used in the contraction. -/
theorem common_size_constant (n : ℕ) {K B C₀ : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀)
    (hchart : ∀ (e : Sph n) (g σ : ℝ), 0 < σ →
      |g| * (2 * σ ^ 20) ≤ 1 / 2 → ∀ x y : Amb n,
      let read := fun t : Amb n => (spinChartPoint e g σ
        (spinChartProject e (fun j : Unit × Fin n => t j.2) ()) : Amb n)
      ‖read x - read y‖ ≤ C₀ * |g| * ‖x - y‖) :
    ∃ J₀ : ℝ, 1 ≤ J₀ ∧
      ∀ {X : Type} [Fintype X] [DecidableEq X] {S : Finset Lattice} (o : S) (ι : S → X)
      (e : Sph n) (b σ J A : ℝ), 0 < spinNoise b → 0 < σ →
      |spinNoise b| * (2 * σ ^ 20) ≤ 1 / 2 → J₀ ≤ J → 1 ≤ A →
      ∀ (P : Matrix (X × Fin n) (X × Fin n) ℝ) (m : X × Fin n → ℝ)
      (μ : Measure (X × Fin n → ℝ)) [IsProbabilityMeasure μ],
      P.PosSemidef → μ ≤ ENNReal.ofReal B • gaussianCoords m P →
      (∀ x, P x x ≤ K) →
      (∀ y : S, ‖(WithLp.toLp 2 fun j => m (ι y,j) - m (ι o,j) : Amb n)‖ ≤
        (A - 1) * J * euclNorm (y.1 - o.1) ^ 2 / (C₀ + 1)) →
      let q := fun z y => spinChartReadAmbient e (spinNoise b) σ z (ι y)
      let a := fun z => (spinSize o b J (q z)).toReal
      ∀ p : ℕ, 2 ≤ p → p ≤ 14 →
        Integrable (fun z => a z ^ p) μ ∧ (∫ z, a z ^ p ∂μ) ≤ (2 * A) ^ p := by
  classical
  let I := {p : Fin 15 // 2 ≤ p.1}
  choose J₁ hJ₁ hMom using fun p : I =>
    chart_size_moments n p.1.1 p.2 hK hB hC₀ hchart
  let J₀ := 1 + ∑ p : I, J₁ p
  have hJ₀ : 1 ≤ J₀ := le_add_of_nonneg_right
    (Finset.sum_nonneg fun p _ => zero_le_one.trans (hJ₁ p))
  refine ⟨J₀, hJ₀, ?_⟩
  intro X _ _ S o ι e b σ J A hg hσ hclip hJ hA P m μ _ hP hμ hdiag hmean q a p hp hp'
  let j : I := ⟨⟨p, by omega⟩, hp⟩
  have hJ' : J₁ j ≤ J := (Finset.single_le_sum (f := J₁)
    (fun i _ => zero_le_one.trans (hJ₁ i)) (Finset.mem_univ j)).trans
      ((le_add_of_nonneg_left zero_le_one).trans hJ)
  exact hMom j o ι e b σ J A hg hσ hclip hJ' hA P m μ hP hμ hdiag hmean

end SigmaModel.SpinContraction
