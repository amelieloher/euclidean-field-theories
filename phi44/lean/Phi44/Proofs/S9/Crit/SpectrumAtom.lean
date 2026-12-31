module

public import Phi44.Proofs.S9.Crit.AtomicSpectrum
public import Phi44.Proofs.S9.Crit.GridTail
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! No mass remains at the zero momentum in a tuned-torus spectral limit,
paper line 2894. -/

open Filter MeasureTheory Finset
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

private theorem inv_symbol_nonneg (p : Fin 4 → ℝ) : 0 ≤ (latticeSymbol p)⁻¹ := by
  apply inv_nonneg.mpr
  exact mul_nonneg two_pos.le (sum_nonneg fun k _ => sub_nonneg.mpr (Real.cos_le_one _))

private theorem atomic_thickened_zero_bound {N : ℕ} [NeZero N] (w : TorusSite N → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hu : ∀ j, j ≠ 0 → w j ≤ (latticeSymbol (criticalCenteredMomentum j))⁻¹)
    {δ : ℝ} (hδ : 0 < δ) :
    (∫⁻ p, ((thickenedIndicator hδ ({0} : Set (Fin 4 → ℝ)) p : ℝ≥0) : ℝ≥0∞)
      ∂(criticalAtomicSpectrum N w : Measure (Fin 4 → ℝ))) ≤
        ENNReal.ofReal ((N : ℝ)⁻¹ ^ 4 * w 0 + 5 * (4 * δ ^ 2) / (4 * Real.pi ^ 2)) := by
  classical
  let F := thickenedIndicator hδ ({0} : Set (Fin 4 → ℝ))
  let a := (N : ℝ)⁻¹ ^ 4
  let q (j : TorusSite N) := criticalCenteredMomentum j
  let u (j : TorusSite N) := if (∑ k, q j k ^ 2) ≤ 4 * δ ^ 2 then (latticeSymbol (q j))⁻¹ else 0
  have ha : 0 ≤ a := by positivity
  have hunn (j : TorusSite N) : 0 ≤ u j := by
    unfold u
    split_ifs
    · exact inv_symbol_nonneg _
    · exact le_rfl
  have hterm (j : TorusSite N) :
      a * w j * (F (q j) : ℝ) ≤ (if j = 0 then a * w 0 else 0) + a * u j := by
    have hF : ((F (q j) : ℝ≥0) : ℝ) ≤ 1 := by
      exact_mod_cast thickenedIndicator_le_one hδ ({0} : Set (Fin 4 → ℝ)) (q j)
    by_cases hj : j = 0
    · subst j
      rw [ite_eq_left rfl]
      exact (mul_le_of_le_one_right (mul_nonneg ha (hw 0)) hF).trans
        (le_add_of_nonneg_right (mul_nonneg ha (hunn 0)))
    · rw [ite_eq_right hj, zero_add]
      by_cases hp : q j ∈ Metric.ball 0 δ
      · have hb (k : Fin 4) : |q j k| ≤ δ := by
          have hd : dist (q j) (0 : Fin 4 → ℝ) ≤ δ := (Metric.mem_ball.mp hp).le
          simpa only [Real.dist_eq, Pi.zero_apply, sub_zero] using (dist_pi_le_iff hδ.le).mp hd k
        have hsq : ∑ k, q j k ^ 2 ≤ 4 * δ ^ 2 := by
          calc
            _ ≤ ∑ _ : Fin 4, δ ^ 2 := sum_le_sum fun k _ => by
              simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (q j k)) hδ.le).2 (hb k)
            _ = _ := by simp
        have hcut : u j = (latticeSymbol (q j))⁻¹ := ite_eq_left hsq
        rw [hcut]
        exact (mul_le_of_le_one_right (mul_nonneg ha (hw j)) hF).trans (mul_le_mul_of_nonneg_left (hu j hj) ha)
      · have hz : F (q j) = 0 := thickenedIndicator_zero hδ _ (by rwa [Metric.thickening_singleton])
        rw [hz, NNReal.coe_zero, mul_zero]
        exact mul_nonneg ha (hunn j)
  change (∫⁻ p, (F p : ℝ≥0∞) ∂(criticalAtomicSpectrum N w : Measure (Fin 4 → ℝ))) ≤ _
  rw [critical_atomic_lintegral]
  have hconv (j : TorusSite N) :
      ENNReal.ofReal (a * w j) * (F (q j) : ℝ≥0∞) = ENNReal.ofReal (a * w j * (F (q j) : ℝ)) := by
    rw [ENNReal.ofReal_mul (mul_nonneg ha (hw j)), ENNReal.ofReal_coe_nnreal]
  have hh : (∑ j : TorusSite N, ENNReal.ofReal ((N : ℝ)⁻¹ ^ 4 * w j) *
      (F (criticalCenteredMomentum j) : ℝ≥0∞)) =
      ENNReal.ofReal (∑ j : TorusSite N, a * w j * (F (q j) : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (mul_nonneg ha (hw j)) (NNReal.coe_nonneg _))]
    exact sum_congr rfl fun j _ => hconv j
  rw [hh]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ j : TorusSite N, ((if j = 0 then a * w 0 else 0) + a * u j) := sum_le_sum fun j _ => hterm j
    _ = a * w 0 + a * ∑ j : TorusSite N, u j := by
      rw [sum_add_distrib, ← mul_sum, sum_ite_eq', ite_eq_left (mem_univ _)]
    _ ≤ _ := add_le_add_right (critical_inverse_symbol_small_ball N (4 * δ ^ 2) (by positivity)) _

/-- Uniform infrared bounds off zero and vanishing normalized zero weights
exclude an atom at zero in every weak cluster point. -/
public theorem critical_spectrum_zero_atom {L : ℕ → ℕ} [∀ n, NeZero (L n)]
    {w : ∀ n, TorusSite (L n) → ℝ} (hw : ∀ n j, 0 ≤ w n j)
    (hu : ∀ᶠ n in atTop, ∀ j, j ≠ 0 → w n j ≤ (latticeSymbol (criticalCenteredMomentum j))⁻¹)
    (hz : Tendsto (fun n => (L n : ℝ)⁻¹ ^ 4 * w n 0) atTop (𝓝 0))
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {μ : FiniteMeasure (Fin 4 → ℝ)}
    (hμ : Tendsto (fun n => criticalAtomicSpectrum (L n) (w n)) l (𝓝 μ)) :
    (μ : Measure (Fin 4 → ℝ)) {0} = 0 := by
  have hbound (δ : ℝ) (hδ : 0 < δ) :
      (μ : Measure (Fin 4 → ℝ)) {0} ≤ ENNReal.ofReal (5 * (4 * δ ^ 2) / (4 * Real.pi ^ 2)) := by
    let F := thickenedIndicator hδ ({0} : Set (Fin 4 → ℝ))
    refine (measure_le_lintegral_thickenedIndicator (μ : Measure (Fin 4 → ℝ)) (measurableSet_singleton _) hδ).trans ?_
    have hlim := (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hμ) F
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hz.mono_left hl).add_const (5 * (4 * δ ^ 2) / (4 * Real.pi ^ 2)))
    rw [zero_add] at ht
    exact le_of_tendsto_of_tendsto hlim ht ((hu.filter_mono hl).mono fun n hn =>
      atomic_thickened_zero_bound (w n) (hw n) hn hδ)
  apply le_antisymm _ bot_le
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (show Tendsto (fun δ : ℝ => 5 * (4 * δ ^ 2) / (4 * Real.pi ^ 2)) (𝓝[>] 0) (𝓝 0) by
      have hh : Continuous (fun δ : ℝ => 5 * (4 * δ ^ 2) / (4 * Real.pi ^ 2)) := by fun_prop
      have ht' := hh.continuousAt (x := (0 : ℝ))
      change Tendsto _ (𝓝 (0 : ℝ)) (𝓝 (5 * (4 * (0 : ℝ) ^ 2) / (4 * Real.pi ^ 2))) at ht'
      rw [zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero, zero_div] at ht'
      exact ht'.mono_left nhdsWithin_le_nhds)
  rw [ENNReal.ofReal_zero] at ht
  exact ge_of_tendsto ht ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).mono hbound)

end Phi44.Proofs
