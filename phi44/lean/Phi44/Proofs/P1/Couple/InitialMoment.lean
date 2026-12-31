module

public import Phi44.Proofs.P1.Couple.LinkBound
import Phi44.Proofs.P1.Couple.LinkMarginals

/-! Finiteness of the initial discrepancy in the link estimate,
as used when choosing the link times at paper line 3322. -/

namespace Phi44.Proofs

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

/-- Finite second moments of the mean, the lower field, and the Gaussian
residual bound the initial independent-link discrepancy. -/
public theorem coupling_initialDiscrepancy_lt_top {X : Type} [Fintype X] [DecidableEq X]
    (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ) (hV : Measurable V)
    (ρ : Measure (X → ℝ)) [IsProbabilityMeasure ρ]
    (hD : ∀ᵐ a ∂ρ, HasGibbsDensity fun φ =>
      (1 / 2) * ((φ - a) ⬝ᵥ (S⁻¹ *ᵥ (φ - a))) + V φ)
    (hm : (∫⁻ a, ENNReal.ofReal (∑ x, a x ^ 2) ∂ρ) < ⊤)
    (hx : (∫⁻ a, ∫⁻ x, ENNReal.ofReal (∑ z, x z ^ 2) ∂linkLaw S V a ∂ρ) < ⊤)
    (hG : (∫⁻ y, ENNReal.ofReal (∑ x, y x ^ 2) ∂centredGaussian S) < ⊤) :
    couplingInitialDiscrepancy S V ρ < ⊤ := by
  let G := centredGaussian S
  have hGprob : IsProbabilityMeasure G := by
    unfold G centredGaussian
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  let n (x : X → ℝ) := ENNReal.ofReal (∑ z, x z ^ 2)
  have hn : Measurable n := by unfold n; fun_prop
  let J := ∫⁻ y, n y ∂G
  let I (a : X → ℝ) := ∫⁻ x, n x ∂linkLaw S V a
  let W (a x : X → ℝ) := (1 / 2) * ((x - a) ⬝ᵥ (S⁻¹ *ᵥ (x - a))) + V x
  have hW : Measurable (Function.uncurry W) := by
    unfold Function.uncurry W Matrix.mulVec dotProduct
    fun_prop
  have hI : Measurable I := coupling_lintegral_gibbsLaw_measurable hW hn
  have hpoint (x a y : X → ℝ) :
      ENNReal.ofReal (∑ z, (x z - (a z + y z)) ^ 2) ≤ 3 * n x + 3 * n a + 3 * n y := by
    have hh : (∑ z, (x z - (a z + y z)) ^ 2) ≤
        3 * ∑ z, x z ^ 2 + 3 * ∑ z, a z ^ 2 + 3 * ∑ z, y z ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun z _ => by
        nlinarith only [sq_nonneg (x z + a z), sq_nonneg (x z + y z), sq_nonneg (a z - y z)]
    have ht := ENNReal.ofReal_le_ofReal hh
    simp only [ENNReal.ofReal_add (by positivity : 0 ≤ 3 * ∑ z, x z ^ 2 + 3 * ∑ z, a z ^ 2)
      (by positivity : 0 ≤ 3 * ∑ z, y z ^ 2),
      ENNReal.ofReal_add (by positivity : 0 ≤ 3 * ∑ z, x z ^ 2) (by positivity : 0 ≤ 3 * ∑ z, a z ^ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat] at ht
    exact ht
  have hinner (x a : X → ℝ) :
      (∫⁻ y, ENNReal.ofReal (∑ z, (x z - (a z + y z)) ^ 2) ∂G) ≤
        3 * n x + 3 * n a + 3 * J := by
    refine (lintegral_mono (hpoint x a)).trans_eq ?_
    have he := lintegral_add_left (μ := G) (f := fun _ : X → ℝ => 3 * n x + 3 * n a)
      measurable_const (fun y => 3 * n y)
    rw [he, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ hn]
  have hdouble : ∀ᵐ a ∂ρ,
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (∑ z, (x z - (a z + y z)) ^ 2) ∂G ∂linkLaw S V a) ≤
        3 * I a + 3 * n a + 3 * J := by
    filter_upwards [hD] with a ha
    have : IsProbabilityMeasure (linkLaw S V a) := ha.isProbabilityMeasure
    refine (lintegral_mono fun x => hinner x a).trans_eq ?_
    have he : (fun x => 3 * n x + 3 * n a + 3 * J) =
        fun x => 3 * n x + (3 * n a + 3 * J) := funext fun _ => add_assoc _ _ _
    have hm3 : Measurable fun x => (3 : ℝ≥0∞) * n x := measurable_const.mul hn
    rw [he, lintegral_add_left hm3 (fun _ => 3 * n a + 3 * J), lintegral_const,
      measure_univ, mul_one, lintegral_const_mul _ hn, add_assoc]
  have hout := lintegral_mono_ae hdouble
  have hsum : (∫⁻ a, 3 * I a + 3 * n a + 3 * J ∂ρ) =
      3 * (∫⁻ a, I a ∂ρ) + 3 * (∫⁻ a, n a ∂ρ) + 3 * J := by
    have hI3 : Measurable (fun a => (3 : ℝ≥0∞) * I a) := measurable_const.mul hI
    have hn3 : Measurable (fun a => (3 : ℝ≥0∞) * n a) := measurable_const.mul hn
    have hsum3 : Measurable (fun a => (3 : ℝ≥0∞) * I a + 3 * n a) := hI3.add hn3
    rw [lintegral_add_left hsum3 (fun _ => 3 * J), lintegral_add_left hI3 (fun a => 3 * n a),
      lintegral_const_mul _ hI, lintegral_const_mul _ hn, lintegral_const, measure_univ, mul_one]
  rw [hsum] at hout
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mpr
    (hout.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hx, ENNReal.mul_lt_top ENNReal.ofNat_lt_top hm⟩,
      ENNReal.mul_lt_top ENNReal.ofNat_lt_top hG⟩))

end Phi44.Proofs
