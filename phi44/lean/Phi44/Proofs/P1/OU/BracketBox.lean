module

public import Phi44.Proofs.P1.OU.BracketMixing
public import Phi44.Defs.P1b.Dynamics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval

/-!
# Concentration of the local bracket in a box

This specializes the mixing estimate to the weights in paper line 4973,
restricted to a box of radius proportional to the scale as in line 4987.
-/

open Filter MeasureTheory ProbabilityTheory Topology

namespace Phi44.Proofs

private theorem ou_box_card (m : ℕ) : (box m).card = (2 * m + 1) ^ 4 := by
  rw [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  have h : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
  rw [h]

private noncomputable def ou_bracketWeight (h : SchwartzTestFn) (R : ℝ) (x : Site) : ℝ :=
  (R⁻¹) ^ 4 * (h (R⁻¹ • WithLp.toLp 2 (fun k : Fin 4 => (x k : ℝ)))) ^ 2

/-- The box-truncated weighted local bracket concentrates under the critical
mixing law in the infinite-volume step of the argument. -/
public theorem ou_box_bracket_centered_L1 {μ : Measure Field} [IsProbabilityMeasure μ]
    (hShift : IsTranslationInvariant μ) (hMix : IsMixing μ)
    (s : Finset Site) (f : (s → ℝ) → ℝ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ z, |f z| ≤ B) (h : SchwartzTestFn) {a : ℝ} (ha : 0 ≤ a) :
    let Θ := fun (R : ℝ) φ => ∑ x ∈ box ⌊a * R⌋₊,
      (R⁻¹) ^ 4 * (h (R⁻¹ • WithLp.toLp 2 (fun k : Fin 4 => (x k : ℝ)))) ^ 2 *
        f (restrictTo s (shiftField x φ))
    Tendsto (fun R => ∫ φ, |Θ R φ - ∫ ψ, Θ R ψ ∂μ| ∂μ) atTop (𝓝 0) := by
  let F := fun R : ℝ => box ⌊a * R⌋₊
  let D := SchwartzMap.seminorm ℝ 0 0 h
  have hD : 0 ≤ D := apply_nonneg _ _
  have hpt (R : ℝ) (x : Site) : ou_bracketWeight h R x ≤ (R⁻¹) ^ 4 * D ^ 2 := by
    refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (by positivity)
    rw [abs_of_nonneg hD]
    simpa only [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ h
      (R⁻¹ • WithLp.toLp 2 (fun k : Fin 4 => (x k : ℝ)))
  let A := (2 * a + 1) ^ 4 * D ^ 2 + 1
  have hA : 0 < A := by dsimp [A]; positivity
  change Tendsto (fun R : ℝ =>
    ∫ φ, |(∑ x ∈ F R, ou_bracketWeight h R x * f (restrictTo s (shiftField x φ))) -
      ∫ ψ, ∑ x ∈ F R, ou_bracketWeight h R x * f (restrictTo s (shiftField x ψ)) ∂μ| ∂μ)
    atTop (𝓝 0)
  apply ou_local_weighted_centered_L1 hShift hMix s f hf hB F (ou_bracketWeight h) hA
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hp : 0 < R := zero_lt_one.trans_le hR
    have hcard : ((F R).card : ℝ) ≤ ((2 * a + 1) * R) ^ 4 := by
      have hfloor := Nat.floor_le (mul_nonneg ha hp.le)
      simp only [F, ou_box_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      apply pow_le_pow_left₀ (by positivity) _ 4
      linarith only [hfloor, hR]
    refine ⟨fun x _ => by unfold ou_bracketWeight; positivity, ?_⟩
    calc
      _ ≤ ∑ _x ∈ F R, (R⁻¹) ^ 4 * D ^ 2 := Finset.sum_le_sum fun x _ => hpt R x
      _ = ((F R).card : ℝ) * ((R⁻¹) ^ 4 * D ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * a + 1) * R) ^ 4 * ((R⁻¹) ^ 4 * D ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 * a + 1) ^ 4 * D ^ 2 := by
        rw [mul_pow, ← mul_assoc, mul_assoc ((2 * a + 1) ^ 4), ← mul_pow,
          mul_inv_cancel₀ hp.ne', one_pow, mul_one]
      _ ≤ A := le_add_of_nonneg_right zero_le_one
  · intro ε hε
    have hlim : Tendsto (fun R : ℝ => (R⁻¹) ^ 4 * D ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (4 : ℕ) ≠ 0), zero_mul] using
        (tendsto_inv_atTop_zero.pow 4).mul_const (D ^ 2)
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with R hR x _
    exact (hpt R x).trans hR.le

end Phi44.Proofs
