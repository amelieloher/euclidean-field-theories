module

public import Phi44.Proofs.S1011.Cum.MomentReadout
public import Phi44.Proofs.S1011.Cum.ScaleSelection
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Defs.S1011.TwoTori
import Phi44.Proofs.S1011.Cum.ColumnMass
import Phi44.Proofs.S12.Metric.TunedMoments

/-!
# The early levels of Lemma 11.7

The fourth moments are integrable by (S3). A uniform bound on the
cumulants and the fourth-power column mass gives the estimate at the
finitely many levels below the admissibility cutoff, paper line 3690.
-/

public section

open MeasureTheory

namespace Phi44.Proofs.Cum

theorem tuned_site_cumulant_bound {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    {K : ℝ} (hK : 0 < K) {M j : ℕ} (hj : j ≤ M) [IsProbabilityMeasure (T.law M j)]
    (hS : SubGaussianMoments D.b D.Q M K (T.lam M) g M) :
    let B := 2 * Real.exp (K ^ 2 * Real.exp 1)
    Integrable (fun φ => φ 0 ^ 4) (T.law M j) ∧ Integrable (fun φ => φ 0 ^ 2) (T.law M j) ∧
      |cum4 (T.law M j) (fun φ => φ 0)| ≤ 24 * B + 12 * B ^ 2 := by
  let : IsProbabilityMeasure (levelLaw D.b D.Q M (T.lam M) g j) :=
    ‹IsProbabilityMeasure (T.law M j)›
  obtain ⟨⟨he, hB⟩, _⟩ := Phi44.Proofs.metric_level_exponential_moments hK hS j hj 0 1
  dsimp only at he hB
  simp only [one_mul, one_pow] at he hB
  exact cumulant_bound_from_exponential (measurable_pi_apply 0) he hB

theorem early_tuned_cumulants (hRef : GaussianReference.Stmt) :
    ∀ K > (0 : ℝ), ∀ B > (0 : ℝ), ∀ m₁ : ℕ, ∃ A > (0 : ℝ),
    ∀ {D : TunedSetup} {g : ℝ} (T : TunedFlow D g) {M m : ℕ},
      3 ≤ D.b → Odd D.b → Even D.Q → 1 ≤ m → m ≤ M → m < m₁ →
      T.nu M m ∈ Set.Icc (1 / 2 : ℝ) 2 →
      schedAt D.b M D.θ m ∈ Set.Ioc (0 : ℝ) 1 →
      1 ≤ schedAt D.b M D.θ m * (D.levSide M m : ℝ) ^ 2 →
      IsProbabilityMeasure (T.law M m) → IsProbabilityMeasure (T.law (M - 1) (m - 1)) →
      SubGaussianMoments D.b D.Q M K (T.lam M) g M →
      SubGaussianMoments D.b D.Q (M - 1) K (T.lam (M - 1)) g (M - 1) →
      |twoToriQ T M m| ≤ B → ∀ {E : ℝ}, 0 ≤ E →
      Integrable (fun φ => φ 0 ^ 4) (T.law M m) ∧
      Integrable (fun φ => φ 0 ^ 4) (T.law (M - 1) (m - 1)) ∧
      |cum4 (T.law M m) (fun φ => φ 0) - cum4 (T.law (M - 1) (m - 1)) (fun φ => φ 0) +
        6 * twoToriQ T M m * latticeBlockIntegral D.b m (D.levSide M m) (T.nu M m) (schedAt D.b M D.θ m)| ≤
        A * (E + (1 / 2 : ℝ) ^ m) := by
  obtain ⟨U, hU, hcol⟩ := reference_column_fourth_mass hRef
  intro K hK B hB m₁
  let C := 2 * Real.exp (K ^ 2 * Real.exp 1)
  let L := 24 * C + 12 * C ^ 2
  let A := (2 * L + 6 * B * U) * (2 : ℝ) ^ m₁
  have hC : 0 < C := by dsimp [C]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro D g T M m hb ho hQ hm hmM hsmall hν ht hsize hprob hprob' hS hS' hq E hE
  let : IsProbabilityMeasure (T.law M m) := hprob
  let : IsProbabilityMeasure (T.law (M - 1) (m - 1)) := hprob'
  obtain ⟨h4, _, hA⟩ := tuned_site_cumulant_bound T hK hmM hS
  obtain ⟨h4', _, hB'⟩ := tuned_site_cumulant_bound T hK (show m - 1 ≤ M - 1 by omega) hS'
  let I := latticeBlockIntegral D.b m (D.levSide M m) (T.nu M m) (schedAt D.b M D.θ m)
  have hI₀ : 0 ≤ I := Finset.sum_nonneg fun _ _ => by positivity
  have hI : I ≤ U :=
    hcol D.b (D.levSide M m) hb ho (hQ.mul_right _) m _ _ hν ht hsize 0
  have hcoef : |6 * twoToriQ T M m * I| ≤ 6 * B * U := by
    rw [abs_mul, abs_mul, abs_of_nonneg hI₀, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) hI hI₀ (by positivity)
  have habs : |cum4 (T.law M m) (fun φ => φ 0) - cum4 (T.law (M - 1) (m - 1)) (fun φ => φ 0) +
      6 * twoToriQ T M m * I| ≤ 2 * L + 6 * B * U := by
    refine (abs_add_le ..).trans (add_le_add ((abs_sub _ _).trans (add_le_add hA hB')) hcoef |>.trans_eq ?_)
    dsimp only [L, C]
    ring
  exact ⟨h4, h4', uniform_early_level_bound (by positivity) hE hsmall habs⟩

end Phi44.Proofs.Cum
