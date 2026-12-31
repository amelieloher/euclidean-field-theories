module

public import SigmaModel.Proofs.Point.EarlyWeight.WeightedNorm
public import SigmaModel.Proofs.Point.EarlyWeight.Scales
public import SigmaModel.Proofs.Point.EarlyWeight.TorusPropagation

/-! Uniform squared weighted energies from the halving-time estimate at L7760–L7767. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.PointEarlyWeightTools

/-- An exponential with a strictly smaller rate is bounded by an arbitrarily small
multiple of the faster exponential plus a uniform constant. -/
theorem exp_sq_interpolation {ε : ℝ} (hε : 0 < ε) :
    ∃ D > 0, ∀ u v : ℝ, 0 ≤ u → (4 / 3 : ℝ) * u ≤ v →
      Real.exp u ^ 2 ≤ ε * Real.exp v ^ 2 + D := by
  let T := max 0 (-(3 / 2 : ℝ) * Real.log ε)
  refine ⟨Real.exp (2 * T), Real.exp_pos _, fun u v hu hv => ?_⟩
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  by_cases h : u ≤ T
  · exact (Real.exp_le_exp.mpr (by exact_mod_cast (mul_le_mul_of_nonneg_left h
      (by norm_num : (0 : ℝ) ≤ 2)))).trans (le_add_of_nonneg_left (by positivity))
  · have hT := le_max_right (0 : ℝ) (-(3 / 2 : ℝ) * Real.log ε)
    have ht : 2 * u ≤ Real.log ε + 2 * v := by
      linarith [le_of_not_ge h]
    have hh := Real.exp_le_exp.mpr ht
    rw [Real.exp_add, Real.exp_log hε] at hh
    exact hh.trans (le_add_of_nonneg_right (Real.exp_nonneg _))

variable {R n : ℕ} [NeZero R] {μ : Measure (Config (Site R R) n)}
  {I : Type*} [Fintype I]

/-- Sum of the real weighted squared norms, which are finite on a finite torus. -/
noncomputable def weightedEnergy (x : Site R R) (r : ℝ) (d : I → FormL2 μ) : ℝ :=
  ∑ i, (rangeWeightedNorm (fun z => Real.exp ((siteDist x z : ℝ) / r)) (d i) ^ 2).toReal

theorem weightedEnergy_eq (x : Site R R) (r : ℝ) (d : I → FormL2 μ) :
    (∑ i, rangeWeightedNorm (fun z => Real.exp ((siteDist x z : ℝ) / r)) (d i) ^ 2) =
      ENNReal.ofReal (weightedEnergy x r d) := weighted_sum_eq _ _

theorem weightedEnergy_half {β s ε D : ℝ} (hs : 2 < β * s)
    (h : ∀ u v : ℝ, 0 ≤ u → (4 / 3 : ℝ) * u ≤ v →
      Real.exp u ^ 2 ≤ ε * Real.exp v ^ 2 + D)
    (x : Site R R) (d : I → FormL2 μ) :
    weightedEnergy x (pointLength β s) d ≤
      ε * weightedEnergy x (pointLength β (s / 2)) d + D * ∑ i, ‖d i‖ ^ 2 := by
  let r := pointLength β s
  let r' := pointLength β (s / 2)
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (diffusion_length_ge_one _ _)
  have hr' : 0 < r' := lt_of_lt_of_le zero_lt_one (diffusion_length_ge_one _ _)
  have he : r = Real.sqrt 2 * r' := diffusion_length_half hs
  have hsqrt : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hweight (z : Site R R) :
      Real.exp ((siteDist x z : ℝ) / r) ^ 2 ≤
        ε * Real.exp ((siteDist x z : ℝ) / r') ^ 2 + D := by
    apply h _ _ (by positivity)
    rw [he, ← mul_div_assoc]
    apply (div_le_div_iff₀ (mul_pos (Real.sqrt_pos.2 (by norm_num)) hr') hr').mpr
    have hh := mul_le_mul_of_nonneg_right hsqrt (Nat.cast_nonneg (siteDist x z))
    nlinarith only [mul_le_mul_of_nonneg_right hh hr'.le]
  unfold weightedEnergy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => weighted_sq_le _ _ _ ε D hweight

/-- Propagation over any subinterval of a diffusion time costs at most exp(8) in norm. -/
theorem weightedEnergy_propagation {β : ℝ} (hβ : 0 < β) (hn : 2 ≤ n)
    (x : Site R R) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (f : I → FunL2 (torusLaw β R R n)) (d e : I → FormL2 (torusLaw β R R n))
    (hd : ∀ i, WithLp.toLp 2 (heat _ s (f i), d i) ∈ gradGraph _)
    (he : ∀ i, WithLp.toLp 2 (heat _ t (f i), e i) ∈ gradGraph _) :
    weightedEnergy x (pointLength β t) e ≤
      Real.exp 8 ^ 2 * weightedEnergy x (pointLength β t) d := by
  let r := pointLength β t
  have hr : 1 ≤ r := diffusion_length_ge_one _ _
  have hr0 : 0 < r := by linarith
  have hα : 0 ≤ 1 / r := by positivity
  have hα' : 1 / r ≤ 1 := (div_le_iff₀ hr0).mpr (by simpa using hr)
  have hfac : 8 * β * (1 / r) ^ 2 * (t - s) ≤ 8 := by
    have h := diffusion_length_sq hβ.le (hs.trans hst)
    have h' : β * (t - s) ≤ r ^ 2 := by nlinarith [mul_nonneg hβ.le hs]
    rw [div_pow, one_pow]
    rw [show 8 * β * (1 / r ^ 2) * (t - s) = 8 * (β * (t - s) / r ^ 2) by ring]
    have hh : β * (t - s) / r ^ 2 ≤ 1 :=
      (div_le_iff₀ (sq_pos_of_pos hr0)).mpr (by simpa using h')
    linarith
  unfold weightedEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply weighted_sq_propagation _ _ _ (Real.exp_nonneg _)
  have hp := torus_heat_propagation hn β hβ.le x (1 / r) hα hα'
    s t hs hst (f i) (d i) (e i) (hd i) (he i)
  have hweights : (fun z : Site R R => Real.exp (1 / r * (siteDist x z : ℝ))) =
      fun z => Real.exp ((siteDist x z : ℝ) / r) := by funext z; congr 1; ring
  rw [hweights] at hp
  exact hp.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hfac)) le_rfl)

omit [NeZero R] in
/-- A supported initial field has its ordinary energy under the exponential weight. -/
theorem weightedEnergy_initial (x : Site R R) (r : ℝ) (d : I → FormL2 μ)
    (hd : ∀ i, ∀ᵐ z ∂μ.prod Measure.count, z.2 ≠ x → d i z = 0) :
    weightedEnergy x r d = ∑ i, ‖d i‖ ^ 2 := by
  unfold weightedEnergy
  apply Finset.sum_congr rfl
  intro i _
  rw [weighted_of_supported _ _ x (by simp [(Bg.PathGeometry.dist_zero_iff x x).mpr rfl])
    (hd i), ENNReal.toReal_pow, ENNReal.toReal_ofReal (norm_nonneg _)]

end SigmaModel.PointEarlyWeightTools
