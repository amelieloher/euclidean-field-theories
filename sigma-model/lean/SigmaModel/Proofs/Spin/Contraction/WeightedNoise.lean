module

public import SigmaModel.Defs.Spin.Window
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import SigmaModel.Proofs.Spin.Contraction.GaussianMarginals
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Weighted Gaussian fluctuations for SpinCentredContraction

L3445. The supremum of the centered fluctuations divided by squared
distance has uniform finite moments, even on expanding windows.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory
open scoped ENNReal

private theorem lattice_weight_summable (p : ℕ) (hp : 2 ≤ p) :
    Summable (fun z : Lattice => (euclNorm z)⁻¹ ^ (2 * p)) := by
  have hq : (2 : ℝ) < (2 * p : ℕ) := by exact_mod_cast (by omega : 2 < 2 * p)
  have h := EisensteinSeries.summable_one_div_norm_rpow hq
  refine h.of_nonneg_of_le (fun z => pow_nonneg (inv_nonneg.mpr
    (ObsTorus.euclNorm_nonneg z)) _) fun z => ?_
  have hnorm : ‖z‖ ≤ euclNorm z :=
    (pi_norm_le_iff_of_nonneg (ObsTorus.euclNorm_nonneg z)).2 fun i => by
      rw [Int.norm_eq_abs]
      exact ObsTorus.coord_abs_le z i
  by_cases hz : z = 0
  · subst z
    have hp' : 2 * p ≠ 0 := by omega
    have hzero : euclNorm (0 : Lattice) = 0 := by simp [euclNorm]
    rw [hzero, inv_zero, zero_pow hp']
    exact Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]
  exact (inv_le_inv₀ (pow_pos ((norm_pos_iff.mpr hz).trans_le hnorm) _)
    (pow_pos (norm_pos_iff.mpr hz) _)).2 (pow_le_pow_left₀ (norm_nonneg _) hnorm _)

/-- A finite weighted maximum is bounded by the summable full-lattice weights. -/
theorem weighted_noise_moment (p : ℕ) (hp : 2 ≤ p) {C : ℝ} (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {X : Type*} [MeasurableSpace X] {S : Finset Lattice} (o : S) (μ : Measure X)
      (f : S → X → ℝ),
      (∀ y, Measurable (f y)) → (∀ y z, 0 ≤ f y z) →
      (∀ y, Integrable (fun z => f y z ^ p) μ ∧ ∫ z, f y z ^ p ∂μ ≤ C) →
      let η := fun z => (⨆ y : {y : S // y ≠ o},
        ENNReal.ofReal (f y.1 z / euclNorm (y.1.1 - o.1) ^ 2)).toReal
      Measurable η ∧ Integrable (fun z => η z ^ p) μ ∧ (∫ z, η z ^ p ∂μ) ≤ B := by
  classical
  let w (v : Lattice) := (euclNorm v)⁻¹ ^ (2 * p)
  have hw : Summable w := lattice_weight_summable p hp
  have hw₀ (v : Lattice) : 0 ≤ w v :=
    pow_nonneg (inv_nonneg.mpr (ObsTorus.euclNorm_nonneg v)) _
  let T := ∑' v, w v
  refine ⟨C * T, mul_nonneg hC (tsum_nonneg hw₀), ?_⟩
  intro X _ S o μ f hfm hf₀ hf η
  let I := {y : S // y ≠ o}
  let d (y : I) := y.1.1 - o.1
  let D (y : I) := euclNorm (d y) ^ 2
  have hD (y : I) : 0 ≤ D y := sq_nonneg _
  let F (y : I) (z : X) := f y.1 z / D y
  have hF₀ (y : I) (z : X) : 0 ≤ F y z := div_nonneg (hf₀ _ _) (hD _)
  have hF (y : I) : Measurable (F y) := (hfm _).div_const _
  have hη : Measurable η := (Measurable.iSup fun y : I => (hF y).ennreal_ofReal).ennreal_toReal
  let G (z : X) := ∑ y : I, F y z ^ p
  have heq (y : I) : (fun z => F y z ^ p) = fun z => w (d y) * f y.1 z ^ p := by
    funext z
    simp only [F, D, w, div_eq_mul_inv, mul_pow, inv_pow]
    rw [← pow_mul]
    ring
  have hG : Integrable G μ := by
    apply integrable_finsetSum
    intro y _
    rw [heq]
    exact ((hf y.1).1).const_mul _
  have hle (z : X) : η z ^ p ≤ G z := by
    have hn : 0 ≤ η z := ENNReal.toReal_nonneg
    obtain h | h := isEmpty_or_nonempty I
    · have := h
      have hp' : p ≠ 0 := by omega
      simp [η, I, hp', G]
    · have := h
      obtain ⟨y, hy⟩ := exists_eq_ciSup_of_finite (f := fun y : I =>
        ENNReal.ofReal (F y z))
      change ((⨆ y : I, ENNReal.ofReal (F y z)).toReal) ^ p ≤ G z
      rw [← hy, ENNReal.toReal_ofReal (hF₀ _ _)]
      exact Finset.single_le_sum (f := fun y : I => F y z ^ p)
        (fun y _ => pow_nonneg (hF₀ _ _) _) (Finset.mem_univ _)
  have hi : Integrable (fun z => η z ^ p) μ :=
    hG.mono' (hη.pow_const p).aestronglyMeasurable (ae_of_all μ fun z => by
      rw [Real.norm_of_nonneg (show 0 ≤ η z ^ p from pow_nonneg ENNReal.toReal_nonneg _)]
      exact hle z)
  refine ⟨hη, hi, (integral_mono hi hG hle).trans ?_⟩
  have hs : (∑ y : I, w (d y)) ≤ T := by
    let e : I ↪ Lattice := ⟨d, fun y y' he => Subtype.ext (Subtype.ext (sub_left_inj.mp he))⟩
    change (∑ y : I, w (e y)) ≤ T
    rw [← Finset.sum_map]
    exact hw.sum_le_tsum _ (fun z _ => hw₀ z)
  unfold G
  rw [integral_finsetSum _ (fun y _ => by rw [heq]; exact ((hf y.1).1).const_mul _)]
  calc
    _ ≤ ∑ y : I, w (d y) * C := by
      apply Finset.sum_le_sum
      intro y _
      rw [heq, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hf y.1).2 (hw₀ _)
    _ = C * ∑ y : I, w (d y) := by rw [Finset.mul_sum]; simp only [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hC

end SigmaModel.SpinContraction

