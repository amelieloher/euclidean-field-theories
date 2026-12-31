module

public import Phi44Eps.Statements.S10.FixedPoint
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Theorem C, the functional of the fixed point is not quadratic

Paper `paper/phi44eps.tex`, line 3403. The fourth derivative `d⁴W_*(0)[q,q,q,q] = -χ̄_*⁴ ∫∫ ∏ q(a + z_i) da dμ_{2,*}(z)` is negative for a function `q ≥ 0` that is one on a large ball, since the
total mass of `μ_{2,*}` is positive. A quadratic functional has the fourth derivative zero.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.TheoremC

/-- A nonzero finite measure on configurations gives a positive mass to a smooth test function that is one on a large ball. -/
private theorem exists_test {n : ℕ} (hn : 0 < n) (μ : Measure (Fin n → Space)) [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    ∃ q : Space → ℝ, IsC2c q ∧ 0 < ∫ z, (∫ a : Space, ∏ i, q (a + z i)) ∂μ := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, μ (Metric.closedBall 0 r) ≠ 0 := by
    by_contra! h
    refine hμ (Measure.measure_univ_eq_zero.1 ?_)
    rw [← Metric.iUnion_closedBall_nat (0 : Fin n → Space)]
    exact measure_iUnion_null h
  let b : ContDiffBump (0 : Space) := ⟨r + 1, r + 2, by positivity, by linarith⟩
  have hbc : Continuous b := b.continuous
  have hbi : Integrable b := hbc.integrable_of_hasCompactSupport b.hasCompactSupport
  have hcont : Continuous fun p : (Fin n → Space) × Space => ∏ i, b (p.2 + p.1 i) := by fun_prop
  have h0 (z : Fin n → Space) (a : Space) : 0 ≤ ∏ i, b (a + z i) := Finset.prod_nonneg fun _ _ => b.nonneg
  have h1 (z : Fin n → Space) (a : Space) : ∏ i, b (a + z i) ≤ b (a + z ⟨0, hn⟩) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    exact mul_le_of_le_one_right b.nonneg (Finset.prod_le_one₀ (fun _ _ => b.nonneg) fun _ _ => b.le_one)
  have hin (z : Fin n → Space) : Integrable fun a : Space => ∏ i, b (a + z i) :=
    (hbi.comp_add_right (z ⟨0, hn⟩)).mono' (hcont.comp (Continuous.prodMk_right z)).aestronglyMeasurable
      (.of_forall fun a => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 z a)]; exact h1 z a)
  have hF0 (z : Fin n → Space) : 0 ≤ ∫ a : Space, ∏ i, b (a + z i) := integral_nonneg (h0 z)
  have hF : Integrable (fun z : Fin n → Space => ∫ a : Space, ∏ i, b (a + z i)) μ := by
    refine Integrable.of_bound (C := ∫ a, b a) hcont.stronglyMeasurable.integral_prod_right.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 z), ← integral_add_right_eq_self b (z ⟨0, hn⟩)]
    exact integral_mono (hin z) (hbi.comp_add_right _) (h1 z)
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport⟩, (integral_pos_iff_support_of_nonneg hF0 hF).2 ((pos_iff_ne_zero.2 hr).trans_le (measure_mono fun z hz => ?_))⟩
  refine ((integral_pos_iff_support_of_nonneg (h0 z) (hin z)).2 ((Metric.measure_ball_pos volume (0 : Space) one_pos).trans_le (measure_mono fun a ha => ?_))).ne'
  refine (Finset.prod_pos fun i _ => ?_).ne'
  have h2 : ‖z i‖ ≤ r := (norm_le_pi_norm z i).trans (by simpa using hz)
  have h3 : ‖a‖ < 1 := by simpa using ha
  refine b.pos_of_mem_ball ?_
  rw [mem_ball_zero_iff]
  calc ‖a + z i‖ ≤ ‖a‖ + ‖z i‖ := norm_add_le _ _
    _ < (r : ℝ) + 2 := by linarith

/-- A quadratic function of `t` has no term of order four. -/
private theorem quartic_eq_zero {β c₂ c₄ M : ℝ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t ^ 2 * β - (t ^ 2 / 2 * c₂ + t ^ 4 / 24 * c₄)| ≤ M * t ^ 6) : c₄ = 0 := by
  have h1 (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : |(β - c₂ / 2) - t ^ 2 * (c₄ / 24)| ≤ M * t ^ 4 := by
    have h2 := h t ⟨ht.1.le, ht.2.le⟩
    have h3 : t ^ 2 * β - (t ^ 2 / 2 * c₂ + t ^ 4 / 24 * c₄) = t ^ 2 * ((β - c₂ / 2) - t ^ 2 * (c₄ / 24)) := by ring
    have h4 : 0 < t ^ 2 := pow_pos ht.1 2
    rw [h3, abs_mul, abs_of_pos h4] at h2
    refine le_of_mul_le_mul_left (h2.trans_eq ?_) h4
    ring
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hlim {F : ℝ → ℝ} (hF : Continuous F) : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h5 : β - c₂ / 2 = 0 := by
    have h6 := le_of_tendsto_of_tendsto (hlim (F := fun t => |(β - c₂ / 2) - t ^ 2 * (c₄ / 24)|) (by fun_prop)) (hlim (F := fun t => M * t ^ 4) (by fun_prop))
      (hmem.mono h1)
    simpa using h6
  have h7 : c₄ / 24 = 0 := by
    have h8 (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : |c₄ / 24| ≤ M * t ^ 2 := by
      have h9 := h1 t ht
      have h4 : 0 < t ^ 2 := pow_pos ht.1 2
      rw [h5, zero_sub, abs_neg, abs_mul, abs_of_pos h4] at h9
      refine le_of_mul_le_mul_left (h9.trans_eq ?_) h4
      ring
    have h6 := ge_of_tendsto (hlim (F := fun t => M * t ^ 2) (by fun_prop)) (hmem.mono h8)
    simpa using h6
  linarith

/-- **`W_*` is not quadratic**, for one `ε`. -/
theorem fixedW_not_quadratic {ε : ℝ} (hχ : 0 < fixedMass ε / cutMass ε 1) (hg : 0 < fixedCoupling ε)
    (hmass : fixedShape ε 2 Set.univ = ENNReal.ofReal (6 * fixedCoupling ε))
    (hcum : ∀ q : Fin (2 * 2) → Space → ℝ, (∀ i, IsCc (q i)) →
      fixedWDeriv ε 0 q = (-1) ^ (2 - 1) * (fixedMass ε / cutMass ε 1) ^ (2 * 2) * ∫ z, (∫ a : Space, ∏ i, q i (a + z i)) ∂fixedShape ε 2)
    (htaylor : ∀ q : Space → ℝ, IsC2c q → ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |fixedW ε (t • q) - (t ^ 2 / 2 * fixedWDeriv ε 0 (fun _ : Fin (2 * 1) => q) + t ^ 4 / 24 * fixedWDeriv ε 0 (fun _ : Fin (2 * 2) => q))| ≤ M * t ^ 6) :
    ¬ ∃ B : (Space → ℝ) →ₗ[ℝ] (Space → ℝ) →ₗ[ℝ] ℝ, ∀ f : Space → ℝ, IsC2c f → fixedW ε f = B f f := by
  rintro ⟨B, hB⟩
  have hfin : IsFiniteMeasure (fixedShape ε 2) := ⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩
  have hne : fixedShape ε 2 ≠ 0 := fun h => by
    rw [h, Measure.coe_zero, Pi.zero_apply] at hmass
    exact (ENNReal.ofReal_pos.2 (by positivity : 0 < 6 * fixedCoupling ε)).ne hmass
  obtain ⟨q, hq, hpos⟩ := exists_test (by norm_num) (fixedShape ε 2) hne
  obtain ⟨M, hM⟩ := htaylor q hq
  have h1 : fixedWDeriv ε 0 (fun _ : Fin (2 * 2) => q) = 0 := by
    refine quartic_eq_zero (β := B q q) (c₂ := fixedWDeriv ε 0 (fun _ : Fin (2 * 1) => q)) (M := M) fun t ht => ?_
    have h2 := hM t ht
    rw [hB (t • q) ⟨hq.1.const_smul t, hq.2.smul_left⟩] at h2
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h2
    rwa [← mul_assoc, ← sq] at h2
  rw [hcum _ fun _ => ⟨hq.1.continuous, hq.2⟩] at h1
  have h3 := mul_pos (pow_pos hχ (2 * 2)) hpos
  norm_num at h1 h3
  rcases h1 with h1 | h1
  · exact absurd h1 (by simpa using ⟨(div_ne_zero_iff.1 hχ.ne').1, (div_ne_zero_iff.1 hχ.ne').2⟩)
  · exact absurd h1 hpos.ne'

end Phi44Eps.Proofs.TheoremC
