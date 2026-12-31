module

public import Phi44.Statements.S7.WeightRenewal
public import Phi44.Statements.S7.Coercivity
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S7.WeightedLaplacianBound
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.BlockAveragePlaneWave
public import Phi44.Statements.S7.ReferenceInequalities
public import Phi44.Statements.Foundations.S7.CapacityNormalization
public import Phi44.Statements.Foundations.Fnd.Inequalities
public import Phi44.Statements.Foundations.Fnd.Fourier
import Phi44.Proofs.S7.Capacity.LowerBound
import Phi44.Proofs.S7.Capacity.UpperBound

/-!
# Proposition 7.7

Capacity attainment, curvature renewal and the localized columns
of the perturbed precision, at common thresholds.
-/

open Filter Matrix Finset

namespace Phi44.Proofs

/-- Weight renewal, paper lines 1025–1188. -/
public theorem weightRenewal_of (h1 : CoercivityWithMultiplier.Stmt)
    (_h2 : BoundsAtEveryField.Stmt) (h3 : BoundsAtEveryField.deltaw.Stmt)
    (h4 : GaussianReference.Stmt) (h5 : GaussianReference.planeWave.Stmt)
    (h6 : GaussianReference.inequalities.Stmt) (h7 : CapacityNormalization.Stmt)
    (_h8 : TorusSobolevHardy.Stmt) (h9 : CompletingSquare.Stmt) (h10 : NeumannPoincare.box.Stmt)
    (h11 : BlockAverage.adjointPlaneWave.Stmt) : WeightRenewal.Stmt := by
  obtain ⟨M, hM, hLower⟩ := capacity_lower_bound_of h1 h3 h4 h5 h6 h7 h9 h10 h11
  have hUpper := capacity_upper_bound_of h1 h3 h4 h5 h7 h9 h11 hM
  unfold WeightRenewal.Stmt
  filter_upwards [hLower, hUpper] with ϱ hLower hUpper
  filter_upwards [hLower, hUpper] with κ hLower hUpper
  filter_upwards [hLower, hUpper] with δ hLower hUpper
  filter_upwards [hLower, hUpper] with Λ hLower hUpper
  intro r hr
  obtain ⟨C, hC, hUpper⟩ := hUpper r hr
  refine ⟨max M C, hM.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hLower r hr, hUpper] with b hLower hUpper
  obtain ⟨θ₀, hθ₀, εl, hεl, hLower⟩ := hLower
  obtain ⟨εu, hεu, hUpper⟩ := hUpper
  refine ⟨θ₀, hθ₀, min εl εu, lt_min hεl hεu, ?_⟩
  intro θ hθ ε hε _ hb N _ hN m ν hν t ht S hS hConv hPert D w hD hw hCurv
  have hεl' : ε ∈ Set.Ioc 0 εl := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεu' : ε ∈ Set.Ioc 0 εu := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  have htu : t ∈ Set.Ioc 0 ((1 / 2) / (b : ℝ) ^ 2) :=
    ⟨ht.1, ht.2.trans (div_le_div_of_nonneg_right (hθ.2.trans hθ₀.2) (sq_nonneg _))⟩
  obtain ⟨hΘ, hΘD, hAtt, hmean, hform⟩ :=
    hLower θ hθ ε hεl' hb N hN m ν hν t ht S hS hConv hPert D w hD hw hCurv
  obtain ⟨hEntry, hCol⟩ :=
    hUpper ε hεu' hb N hN m ν hν t htu S hS hConv hPert D w hD hw hCurv hΘ hΘD hAtt hmean
  have hW (y : TorusSite N) : 0 ≤ capacityWeight b ϱ δ D w y :=
    nonneg_of_mul_nonneg_right
      ((mul_nonneg (by positivity : 0 ≤ ((b : ℝ) ^ 4)⁻¹) (sum_nonneg fun x _ => (hw x).1)).trans
        (hmean y)) hM
  refine ⟨hΘ, hΘD, hAtt, hform, hEntry, fun y => (hmean y).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (hW y)), ?_⟩
  intro y
  exact (hCol y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (sum_nonneg fun x _ => mul_nonneg (hW x) (Real.exp_pos _).le))

end Phi44.Proofs
