module

public import KPZ.Defs.TrialOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import KPZ.Proofs.Sec06.Expansion.CoefficientLimit
import KPZ.Proofs.Sec06.Expansion.Variation
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Tools for paper 1, Lemma 6.5 (`KPZ.Weak.coefficientsFromPolynomials`): elementary facts about
total variation, the torus projection, and the choice of a recursion length. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.Weak.Coefficients

open Expansion Foundations

public theorem variation_sub_comm {n : ℕ} (ν ρ : PositionMeasures n) :
    weightedVariation 1 (ν - ρ) = weightedVariation 1 (ρ - ν) := by
  rw [show ν - ρ = (-1 : ℝ) • (ρ - ν) by rw [neg_one_smul ℝ (ρ - ν), neg_sub],
    weightedVariation_smul,
    abs_neg, abs_one, ENNReal.ofReal_one, one_mul]

/-- Three-term triangle inequality in total variation. -/
public theorem variation_triangle {n : ℕ} (ν ρ σ τ : PositionMeasures n) :
    weightedVariation 1 (ν - τ) ≤
      weightedVariation 1 (ν - ρ) + weightedVariation 1 (ρ - σ) + weightedVariation 1 (σ - τ) := by
  rw [show ν - τ = (ν - ρ) + (ρ - σ) + (σ - τ) by abel]
  exact (weightedVariation_add 1 _ _).trans (add_le_add_left (weightedVariation_add 1 _ _) _)

/-- The norm is at most the distance plus the norm. -/
public theorem variation_le_of_sub {n : ℕ} (ν ρ : PositionMeasures n) :
    weightedVariation 1 ν ≤ weightedVariation 1 (ν - ρ) + weightedVariation 1 ρ := by
  rw [show ν = (ν - ρ) + ρ by abel]
  simpa only [add_sub_cancel_right] using weightedVariation_add 1 (ν - ρ) ρ

public theorem map_sub_projection {n : ℕ} (l : ℝ≥0∞) (ν ρ : PositionMeasures n) :
    (ν - ρ).map (projectPositions l) = ν.map (projectPositions l) - ρ.map (projectPositions l) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ ρ, VectorMeasure.map_add, VectorMeasure.map_smul,
    sub_eq_add_neg (VectorMeasure.map ν _)]
  congr 1
  ext S hS
  simp only [smul_apply, neg_apply, smul_eq_mul, neg_one_mul]

/-- The projection onto the torus does not increase the total variation. -/
public theorem variation_map_le {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) {n : ℕ}
    (ν : PositionMeasures n) :
    weightedVariation 1 (ν.map (projectPositions l)) ≤ weightedVariation 1 ν := by
  obtain ⟨hπ, -, -, -, hvar, -⟩ := projectedPositionVariation.1 l hl hlt n
  rw [ordinaryVariation_mass, ordinaryVariation_mass]
  refine (hvar ν Set.univ).trans_eq ?_
  rw [Measure.map_apply hπ MeasurableSet.univ, Set.preimage_univ]

/-- Total variation along a projection tends to the planar total variation. -/
public theorem variation_map_tendsto {n : ℕ} (ν : PositionMeasures n) :
    Tendsto (fun L : ℝ => weightedVariation 1 (ν.map (projectPositions (ENNReal.ofReal L))))
      atTop (𝓝 (weightedVariation 1 ν)) :=
  projectedPositionVariation.2 n ν

private theorem tendsto_signed_eval {n : ℕ} (P : ℕ → PositionMeasures n) (B : PositionMeasures n)
    (hP : Tendsto (fun N => weightedVariation 1 (P N - B)) atTop (𝓝 0))
    (S : Set (Fin n → Plane)) : Tendsto (fun N => P N S) atTop (𝓝 (B S)) := by
  have he : Tendsto (fun N => (weightedVariation 1 (P N - B)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hP
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hε))
  refine ⟨N, fun p hp => ?_⟩
  rw [dist_eq_norm]
  exact ((SignedMeasure.norm_le_totalVariation (P p - B) S).trans
    (ENNReal.toReal_mono (measure_ne_top (P p - B).totalVariation _)
      (measure_mono (Set.subset_univ S)))).trans_lt (by
        simpa only [ordinaryVariation_mass] using hN p hp)

/-- A limit in total variation of measures on the torus is a measure on the torus. -/
public theorem projected_of_tendsto {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) {n : ℕ}
    (P : ℕ → PositionMeasures n) (B : PositionMeasures n)
    (hP : Tendsto (fun N => weightedVariation 1 (P N - B)) atTop (𝓝 0))
    (hproj : ∀ᶠ N in atTop, IsProjectedMeasure l (P N)) :
    IsProjectedMeasure l B := by
  change B.map (projectPositions l) = B
  ext S hS
  have hπ := (projectedPositionVariation.1 l hl hlt n).1
  rw [VectorMeasure.map_apply _ hπ hS]
  apply tendsto_nhds_unique (tendsto_signed_eval P B hP (projectPositions l ⁻¹' S))
  apply (tendsto_signed_eval P B hP S).congr'
  filter_upwards [hproj] with N hN
  rw [← VectorMeasure.map_apply _ hπ hS, hN]

/-- For large `N` the interval `(0, e^{-bN}]` lies below `u₀` and `e^{-bN} (2 + N) ≤ c₀`. -/
public theorem eventually_small_step {b c₀ u₀ : ℝ} (hb : 0 < b) (hc₀ : 0 < c₀)
    (hu₀ : 0 < u₀) :
    ∀ᶠ N : ℕ in atTop, Real.exp (-b * N) ≤ u₀ ∧ Real.exp (-b * N) * (2 + N) ≤ c₀ := by
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hb))
  have ht₀ : Tendsto (fun N : ℕ => Real.exp (-b * N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_comm b] using ht
  have ht₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb).comp
    (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  have ht₂ : Tendsto (fun N : ℕ => Real.exp (-b * N) * (2 + N)) atTop (𝓝 0) := by
    have hh := ht₁.const_mul (Real.exp (2 * b))
    rw [mul_zero] at hh
    refine hh.congr fun N => ?_
    simp only [Function.comp_apply, Real.rpow_one]
    rw [← mul_assoc, mul_comm (Real.exp (2 * b)), mul_assoc, ← Real.exp_add, add_comm (N : ℝ),
      mul_comm (2 + (N : ℝ))]
    congr 2
    ring
  exact ((ht₀.eventually (gt_mem_nhds hu₀)).and (ht₂.eventually (gt_mem_nhds hc₀))).mono
    fun _ h => ⟨h.1.le, h.2.le⟩

/-- The power of the cutoff or of the reciprocal period at the last admissible length
(Step 3 of the proof of Lemma 6.5): with `N` the largest integer such that `d ≤ e^{-C₀N}` and
`L ≥ e^{C₀N}`, `e^{-θN} ≤ M (d^{θ/C₀} + L^{-θ/C₀})`; if `N < N₀`, the right side is at least one. -/
public theorem select_length {θ C₀ : ℝ} (hθ : 0 < θ) (hC₀ : 0 < C₀) (N₀ : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {d L : ℝ}, 0 < d → d ≤ 1 → 1 ≤ L →
      (∃ N : ℕ, N₀ ≤ N ∧ d ≤ Real.exp (-(C₀ * N)) ∧ Real.exp (C₀ * N) ≤ L ∧
        Real.exp (-(θ * N)) ≤ M * (d ^ (θ / C₀) + L ^ (-(θ / C₀)))) ∨
      1 ≤ M * (d ^ (θ / C₀) + L ^ (-(θ / C₀))) := by
  refine ⟨Real.exp (θ * (N₀ + 1)), Real.exp_pos _, ?_⟩
  intro d L hd hd₁ hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let m := min (Real.log (1 / d)) (Real.log L)
  have hlogd : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((one_le_div hd).mpr hd₁)
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hm : 0 ≤ m := le_min hlogd hlogL
  have hE : 0 ≤ d ^ (θ / C₀) + L ^ (-(θ / C₀)) := by positivity
  -- the key bound `e^{-θ m / C₀} ≤ d^{θ/C₀} + L^{-θ/C₀}`
  have hkey : Real.exp (-(θ * (m / C₀))) ≤ d ^ (θ / C₀) + L ^ (-(θ / C₀)) := by
    rcases le_total (Real.log (1 / d)) (Real.log L) with h | h
    · have hmd : m = Real.log (1 / d) := min_eq_left h
      have he : Real.exp (-(θ * (m / C₀))) = d ^ (θ / C₀) := by
        rw [Real.rpow_def_of_pos hd, hmd, one_div, Real.log_inv]
        congr 1
        ring
      rw [he]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hL₀.le _)
    · have hmL : m = Real.log L := min_eq_right h
      have he : Real.exp (-(θ * (m / C₀))) = L ^ (-(θ / C₀)) := by
        rw [Real.rpow_def_of_pos hL₀, hmL]
        congr 1
        ring
      rw [he]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hd.le _)
  let N := ⌊m / C₀⌋₊
  have hN₁ : (N : ℝ) ≤ m / C₀ := Nat.floor_le (div_nonneg hm hC₀.le)
  have hN₂ : m / C₀ < N + 1 := Nat.lt_floor_add_one _
  have hCN : C₀ * N ≤ m := by
    have := mul_le_mul_of_nonneg_left hN₁ hC₀.le
    rwa [mul_div_cancel₀ _ hC₀.ne'] at this
  by_cases hN : N₀ ≤ N
  · left
    refine ⟨N, hN, ?_, ?_, ?_⟩
    · calc d = Real.exp (-Real.log (1 / d)) := by
            rw [one_div, Real.log_inv, neg_neg, Real.exp_log hd]
        _ ≤ Real.exp (-(C₀ * N)) :=
            Real.exp_le_exp.mpr (neg_le_neg (hCN.trans (min_le_left _ _)))
    · calc Real.exp (C₀ * N) ≤ Real.exp (Real.log L) :=
            Real.exp_le_exp.mpr (hCN.trans (min_le_right _ _))
        _ = L := Real.exp_log hL₀
    · calc Real.exp (-(θ * N)) ≤ Real.exp (θ * (N₀ + 1)) * Real.exp (-(θ * (m / C₀))) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have h0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
            nlinarith only [hN₂, hθ, h0]
        _ ≤ _ := mul_le_mul_of_nonneg_left hkey (Real.exp_pos _).le
  · right
    have hlt : (N : ℝ) + 1 ≤ N₀ := by exact_mod_cast Nat.lt_of_not_le hN
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (θ * (N₀ + 1)) * Real.exp (-(θ * (m / C₀))) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith only [hN₂, hθ, hlt]
      _ ≤ _ := mul_le_mul_of_nonneg_left hkey (Real.exp_pos _).le

end KPZ.Weak.Coefficients
