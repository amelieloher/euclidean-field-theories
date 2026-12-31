module

public import Phi44.Proofs.P1.OU.SlowDrift
import Phi44.Proofs.P1.OU.ScaledDriftMultiplier

/-!
# Rescaled drift estimate uniform over the Fourier coefficients

The annular drift multiplier bound and the nonlinear response bound
give an estimate valid for every coefficient family with a common
rescaled squared norm. This is the bound needed along the backward
heat profile in paper lines 4989–4997.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

/-- On the annulus, the errors from the response and from the drift
multiplier are bounded independently of time and of the torus size. -/
public theorem ou_uniform_slow_drift_le {L : ℕ} [NeZero L]
    (mass g : ℝ) (J : Finset (TorusSite L)) (p : TorusSite L → ℝ)
    (Z : TorusSite L → TorusField L → ℂ)
    {R a η ν κ δ K Q : ℝ} (hR : 0 < R) (ha : 0 < a) (hη : 0 < η) (hν : 0 < ν)
    (hκ : 0 < κ) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hQ : 0 ≤ Q) :
    let μ := torusGibbs L mass g
    let X := fun j : TorusSite L => wave j
    let α := fun j => responseCoeff μ (X j) (Z j)
    let W := fun j => nonlinearResponse μ (X j) (Z j)
    let n := fun j => (sqNorm μ (X j)).toReal
    let gen := fun j φ => -((n j)⁻¹ : ℝ) * (X j φ) + (((a * R) ^ 2)⁻¹ : ℝ) * W j φ
    (∀ x : TorusSite L, μ.map (torusShiftField x) = μ) →
    (∀ j ∈ J, MemLp (X j) 2 μ ∧ MemLp (Z j) 2 μ) →
    (∀ j ∈ J, InSector μ j (X j) ∧ InSector μ j (Z j)) →
    (∀ j ∈ J, 0 < p j ∧ R * p j ≤ a⁻¹ ∧ 1 ≤ α j ∧ κ * p j ^ 2 ≤ (n j)⁻¹ ∧
      |(n j)⁻¹ - ν * p j ^ 2| ≤ δ * p j ^ 2 ∧ |α j - η⁻¹| ≤ δ ∧
      sqNorm μ (W j) ≤ ENNReal.ofReal ((K * (a * R)) ^ 2)) →
    ∀ c : TorusSite L → ℂ, R ^ 2 * ∑ j ∈ J, ‖c j‖ ^ 2 ≤ Q ^ 2 →
    lpNorm (fun φ => ∑ j ∈ J, c j *
      (((R ^ 2 : ℝ) : ℂ) * gen j φ / (α j : ℂ) + ((η * ν * (R * p j) ^ 2 : ℝ) : ℂ) * X j φ))
      2 μ ≤ (δ * (1 + η * ν) / a / Real.sqrt κ + K / a) * Q := by
  intro μ X α W n gen hShift hLp hSector hData c hc
  let B := δ * (1 + η * ν) / a / Real.sqrt κ
  have hB : 0 ≤ B := by unfold B; positivity
  have hMode (j : TorusSite L) (hj : j ∈ J) :
      (η * ν * (R * p j) ^ 2 - R ^ 2 * (n j)⁻¹ / α j) ^ 2 * n j ≤ (R * B) ^ 2 := by
    obtain ⟨hp, hband, hα, hn, hsym, hmob, _⟩ := hData j hj
    have hh := ou_scaled_drift_multiplier_le hη hν hα hκ hp hR hδ hband hn hsym hmob
    rw [inv_inv] at hh
    refine hh.trans_eq ?_
    dsimp only [B]
    rw [mul_pow]
    simp only [div_pow, Real.sq_sqrt hκ.le]
    exact mul_comm _ _
  have hW (j : TorusSite L) (hj : j ∈ J) : sqNorm μ (W j) ≤ ENNReal.ofReal ((K * (a * R)) ^ 2) :=
    (hData j hj).2.2.2.2.2.2
  have hh := ou_slow_drift_le mass g J c Z (fun j => η * ν * (R * p j) ^ 2)
    R (a * R) (R * B) K (mul_pos ha hR) (mul_nonneg hR.le hB) hK
    hShift hLp hSector (fun j hj => (hData j hj).2.2.1) hMode hW
  have hs : R * Real.sqrt (∑ j ∈ J, ‖c j‖ ^ 2) ≤ Q := by
    apply (sq_le_sq₀ (by positivity) hQ).mp
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hc
  refine hh.trans ?_
  have hDiv : R ^ 2 / (a * R) * K = R * (K / a) := by
    field_simp [ha.ne', hR.ne']
  rw [hDiv, ← mul_add, mul_assoc, mul_left_comm R]
  exact mul_le_mul_of_nonneg_left hs (add_nonneg hB (div_nonneg hK ha.le))

end Phi44.Proofs
