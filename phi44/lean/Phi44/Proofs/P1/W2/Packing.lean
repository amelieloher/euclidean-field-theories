module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Uniform row sums for the separated frequencies in paper line 3375. -/

public noncomputable section

open MeasureTheory Metric
open scoped ENNReal

namespace Phi44.Proofs.W2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem unitBall_translate (p : E) : μ (ball p 1) = μ (ball 0 1) := by
  have h : (fun x : E => x + p) ⁻¹' ball p 1 = ball 0 1 := by
    ext x
    simp only [Set.mem_preimage, mem_ball]
    simpa only [zero_add] using congrArg (fun t : ℝ => t < 1) (dist_add_right x 0 p) |>.to_iff
  have hb : NullMeasurableSet (ball p 1) μ := measurableSet_ball.nullMeasurableSet
  have he := (measurePreserving_add_right μ p).measure_preimage hb
  rw [h] at he
  exact he.symm

include μ in
/-- The sum of a radial integrable envelope over any `2`-separated family
is uniformly bounded. Each term is compared with the integral on its unit ball. -/
theorem separatedEnvelopeSum {r : ℝ} (hr : (Module.finrank ℝ E : ℝ) < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ι : Type} (I : Finset ι) (p : ι → E),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → 2 ≤ dist (p i) (p j)) →
      ∀ q : E, (∑ i ∈ I, (1 + ‖q - p i‖) ^ (-r)) ≤ B := by
  let β := μ (ball (0 : E) 1)
  let F (x : E) := ENNReal.ofReal ((1 + ‖x‖) ^ (-r))
  let J := ∫⁻ x, F x ∂μ
  have hβ : β ≠ 0 := (measure_ball_pos μ 0 zero_lt_one).ne'
  have hβ' : β ≠ ⊤ := measure_ball_lt_top.ne
  have hr₀ : 0 ≤ r := le_trans (by positivity) hr.le
  have hJ : J ≠ ⊤ := by
    have hi := (integrable_one_add_norm (μ := μ) hr).2
    rw [hasFiniteIntegral_iff_enorm, lintegral_enorm_of_nonneg
      (fun x : E => Real.rpow_nonneg (by positivity : 0 ≤ 1 + ‖x‖) (-r))] at hi
    exact hi.ne
  let B₀ := ENNReal.ofReal (2 ^ r) * J / β
  have hB : B₀ ≠ ⊤ := ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ) hβ
  refine ⟨B₀.toReal, ENNReal.toReal_nonneg, fun I p hp q => ?_⟩
  let D (i : _) := ball (p i) 1
  have hd : Set.PairwiseDisjoint (↑I) D := by
    intro i hi j hj hij
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have hile := dist_triangle (p i) x (p j)
    have hi' : dist (p i) x < 1 := (dist_comm _ _).trans_lt (show dist x (p i) < 1 from hx)
    exact (not_lt_of_ge (hp i hi j hj hij)) (hile.trans_lt (by linarith [show dist x (p j) < 1 from hx']))
  have hpoint (i : _) (x : E) (hx : x ∈ D i) : F (q - p i) ≤ ENNReal.ofReal (2 ^ r) * F (q - x) := by
    have hxp : ‖x - p i‖ < 1 := by simpa only [D, mem_ball, dist_eq_norm] using hx
    have htri := norm_add_le (q - p i) (p i - x)
    rw [sub_add_sub_cancel, norm_sub_rev (p i) x] at htri
    have hh : 1 + ‖q - x‖ ≤ 2 * (1 + ‖q - p i‖) := by
      linarith [norm_nonneg (q - p i)]
    have he := Real.rpow_le_rpow_of_nonpos (by positivity) hh (neg_nonpos.mpr hr₀)
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_neg (by norm_num)] at he
    have hpow : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) _
    rw [inv_mul_eq_div] at he
    have h := (div_le_iff₀ hpow).mp he
    rw [mul_comm] at h
    exact (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_mul hpow.le)
  have hsum : (∑ i ∈ I, F (q - p i)) * β ≤ ENNReal.ofReal (2 ^ r) * J := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ i ∈ I, ∫⁻ x in D i, ENNReal.ofReal (2 ^ r) * F (q - x) ∂μ := by
        refine Finset.sum_le_sum fun i _ => ?_
        change F (q - p i) * μ (ball (0 : E) 1) ≤ _
        rw [← unitBall_translate (μ := μ) (p i), ← setLIntegral_const]
        have hmem : ∀ᵐ x ∂μ.restrict (D i), x ∈ D i := self_mem_ae_restrict measurableSet_ball
        exact lintegral_mono_ae (hmem.mono (hpoint i))
      _ = ∫⁻ x in ⋃ i ∈ I, D i, ENNReal.ofReal (2 ^ r) * F (q - x) ∂μ :=
        (lintegral_biUnion_finset hd (fun _ _ => measurableSet_ball) _).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (2 ^ r) * F (q - x) ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        have hm : Measurable (fun x => F (q - x)) := by unfold F; fun_prop
        rw [lintegral_const_mul _ hm]
        congr 1
        simp_rw [F, norm_sub_rev q]
        simpa only [sub_eq_add_neg, F, J] using
          (lintegral_add_right_eq_self (μ := μ) F (-q))
  have h := (ENNReal.le_div_iff_mul_le (.inl hβ) (.inl hβ')).mpr hsum
  have hh := ENNReal.toReal_mono hB h
  rw [show (∑ i ∈ I, F (q - p i)) = ENNReal.ofReal (∑ i ∈ I, (1 + ‖q - p i‖) ^ (-r)) by
    exact (ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)).symm,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)] at hh
  exact hh

end Phi44.Proofs.W2
