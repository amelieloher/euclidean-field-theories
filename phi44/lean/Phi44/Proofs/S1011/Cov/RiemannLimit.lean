module

public import Phi44.Statements.Foundations.Fnd.Fourier
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecificLimits.Basic

/-! Riemann convergence for continuous test functions at paper line 3085. -/

namespace Phi44.Proofs

open Filter MeasureTheory Set
open scoped Topology

/-- The left-endpoint sums on a four-dimensional cube converge to the integral
of a function continuous on the cube. -/
public theorem covariance_grid_riemann_tendsto (hR : RiemannSum.ofCellOscillation.Stmt)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (c : Fin 4 → ℝ) {a : ℝ} (ha : 0 < a) {F : (Fin 4 → ℝ) → E}
    (hF : ContinuousOn F (Icc c (fun k => c k + a))) :
    Tendsto (fun n : ℕ => (a / n) ^ 4 •
      ∑ j : Fin 4 → Fin n, F (fun k => c k + a / n * ((j k : ℕ) : ℝ))) atTop
      (𝓝 (∫ u in Icc c (fun k => c k + a), F u)) := by
  let S := Icc c (fun k => c k + a)
  have hc : IsCompact S := isCompact_Icc
  have hint : IntegrableOn F S := hF.integrableOn_compact hc
  have huc := Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hF)
  have hmesh : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul a
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / (2 * a ^ 4)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ, hclose⟩ := huc η hη
  filter_upwards [hmesh.eventually (gt_mem_nhds hδ), eventually_ge_atTop (1 : ℕ)] with n hn hn'
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let t := a / (n : ℝ)
  have ht : 0 < t := div_pos ha hn0
  have htn : t * n = a := div_mul_cancel₀ _ hn0.ne'
  have hosc (j : Fin 4 → Fin n) (u : Fin 4 → ℝ)
      (hu : ∀ k, c k + t * ((j k : ℕ) : ℝ) ≤ u k ∧ u k ≤ c k + t * (((j k : ℕ) : ℝ) + 1)) :
      ‖F (fun k => c k + t * ((j k : ℕ) : ℝ)) - F u‖ ≤ η := by
    let x (k : Fin 4) := c k + t * ((j k : ℕ) : ℝ)
    have hxlo (k) : c k ≤ x k := le_add_of_nonneg_right (mul_nonneg ht.le (Nat.cast_nonneg _))
    have hxhi (k) : c k + t * (((j k : ℕ) : ℝ) + 1) ≤ c k + a := by
      rw [← htn]
      have hj : (((j k : ℕ) : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (j k).isLt
      exact add_le_add_right (mul_le_mul_of_nonneg_left hj ht.le) _
    have hx : x ∈ S := ⟨hxlo, fun k => (hu k).1.trans ((hu k).2.trans (hxhi k))⟩
    have huS : u ∈ S := ⟨fun k => (hxlo k).trans (hu k).1, fun k => (hu k).2.trans (hxhi k)⟩
    have hdist : dist x u ≤ t := by
      rw [dist_pi_le_iff ht.le]
      intro k
      rw [Real.dist_eq, abs_le]
      have h := hu k
      dsimp only [x]
      constructor <;> linarith only [h.1, h.2]
    simpa only [dist_eq_norm, x] using (hclose x hx u huS (hdist.trans_lt hn)).le
  have hsum := hR E c a n F (fun _ => η) ha (by omega) hint hosc
  rw [dist_eq_norm]
  refine hsum.trans_lt ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  change t ^ 4 * ((n : ℝ) ^ 4 * η) < ε
  rw [← mul_assoc, ← mul_pow, htn]
  have hval : a ^ 4 * η = ε / 2 := by dsimp [η]; field_simp [ha.ne']
  linarith only [hval, hε]

end Phi44.Proofs
