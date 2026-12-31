module

public import SigmaModel.Proofs.Euclid.Noise.GaussianProduct
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Summable bounds for Gaussian mesh increments
P2:L2570, L2635. A fourth-power majorant gives summability in every finite Lp.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal Topology

namespace SigmaModel.EuclidNoiseProof

noncomputable section

theorem gaussianReal_map_sqrt_mul (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun x => Real.sqrt (v : ℝ) * x) = gaussianReal 0 v := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  apply NNReal.eq
  exact Real.sq_sqrt v.coe_nonneg

private theorem fourth_norm (v : ℝ≥0) (p : ℝ≥0∞) :
    eLpNorm (fun x : ℝ => ‖x‖^4) p (gaussianReal 0 v) =
      (v : ℝ≥0∞)^2 * eLpNorm (fun x : ℝ => ‖x‖^4) p (gaussianReal 0 1) := by
  rw [← gaussianReal_map_sqrt_mul v, eLpNorm_map_measure (by fun_prop) (by fun_prop)]
  have h : (fun x : ℝ => ‖x‖^4) ∘ (fun x => Real.sqrt (v : ℝ) * x) =
      (v : ℝ)^2 • (fun x : ℝ => ‖x‖^4) := by
    funext x
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (Real.sqrt_nonneg _), Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [show Real.sqrt (v : ℝ)^4 = (v : ℝ)^2 by
      rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt v.coe_nonneg]]
  rw [h, eLpNorm_const_smul]
  congr 1
  simp [Real.enorm_eq_ofReal_abs, abs_of_nonneg]

private theorem fourth_finite (p : ℝ≥0∞) (_hp : 1 ≤ p) (hpt : p ≠ ∞) :
    eLpNorm (fun x : ℝ => ‖x‖^4) p (gaussianReal 0 1) < ∞ := by
  have h := memLp_id_gaussianReal' (μ := 0) (v := 1) (p*4)
    (ENNReal.mul_ne_top hpt (by norm_num))
  have h' := h.norm_rpow_div 4
  rw [ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)] at h'
  simpa using h'.eLpNorm_lt_top

/-- A summable majorant for all single increments in a dyadic mesh. -/
def dyadicBound {Ω : Type*} (F : ℕ → ℕ → Ω → ℝ) (M n : ℕ) (ξ : Ω) : ℝ :=
  (9/10 : ℝ)^n + ((10/9 : ℝ)^3)^n * ∑ k ∈ range (M * 2^n), ‖F n k ξ‖^4

theorem dyadicBound_nonneg {Ω : Type*} (F : ℕ → ℕ → Ω → ℝ) (M n : ℕ) (ξ : Ω) :
    0 ≤ dyadicBound F M n ξ := by
  unfold dyadicBound
  positivity

theorem le_dyadicBound {Ω : Type*} (F : ℕ → ℕ → Ω → ℝ) (M n k : ℕ)
    (ξ : Ω) (hk : k < M * 2^n) : ‖F n k ξ‖ ≤ dyadicBound F M n ξ := by
  let a := (9/10 : ℝ)^n
  have ha : 0 < a := by dsimp [a]; positivity
  have hpow : ((10/9 : ℝ)^3)^n = a⁻¹^3 := by
    dsimp [a]
    rw [← pow_mul, mul_comm 3 n, pow_mul, ← inv_pow]
    norm_num
  have hs : ‖F n k ξ‖^4 ≤ ∑ j ∈ range (M * 2^n), ‖F n j ξ‖^4 :=
    single_le_sum (f := fun j => ‖F n j ξ‖^4) (fun i _ => by positivity) (mem_range.mpr hk)
  unfold dyadicBound
  rw [hpow]
  by_cases h : ‖F n k ξ‖ ≤ a
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have h' : a^3 ≤ ‖F n k ξ‖^3 := pow_le_pow_left₀ ha.le (le_of_not_ge h) _
    have hh : ‖F n k ξ‖ ≤ a⁻¹^3 * ‖F n k ξ‖^4 := by
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc
        ‖F n k ξ‖ * a^3 ≤ ‖F n k ξ‖ * ‖F n k ξ‖^3 :=
          mul_le_mul_of_nonneg_left h' (norm_nonneg _)
        _ = _ := by ring
    exact hh.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans
      (le_add_of_nonneg_left ha.le))

theorem measurable_dyadicBound {Ω : Type*} [MeasurableSpace Ω]
    (F : ℕ → ℕ → Ω → ℝ) (hF : ∀ n k, Measurable (F n k)) (M n : ℕ) :
    Measurable (dyadicBound F M n) := by
  unfold dyadicBound
  exact measurable_const.add (measurable_const.mul
    (Finset.measurable_sum _ fun k _ => (hF n k).norm.pow_const _))

private theorem bound_eLpNorm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : ℕ → ℕ → Ω → ℝ)
    (v : ℝ≥0) (hF : ∀ n k, HasLaw (F n k) (gaussianReal 0 (v / 2^n)) μ)
    (M n : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    eLpNorm (dyadicBound F M n) p μ ≤
      (9/10 : ℝ≥0∞)^n +
        ((M : ℝ≥0∞) * (v : ℝ≥0∞)^2 *
          eLpNorm (fun x : ℝ => ‖x‖^4) p (gaussianReal 0 1)) * (500/729 : ℝ≥0∞)^n := by
  let C := eLpNorm (fun x : ℝ => ‖x‖^4) p (gaussianReal 0 1)
  have hn (k : ℕ) : eLpNorm (fun ξ => ‖F n k ξ‖^4) p μ =
      (v : ℝ≥0∞)^2 * ((1/4 : ℝ≥0∞)^n * C) := by
    change eLpNorm ((fun x : ℝ => ‖x‖^4) ∘ F n k) p μ = _
    rw [← eLpNorm_map_measure (g := fun x : ℝ => ‖x‖^4)
      (by fun_prop) (hF n k).aemeasurable, (hF n k).map_eq, fourth_norm]
    change ((↑(v / 2^n) : ℝ≥0∞)^2) * C = _
    push_cast
    rw [ENNReal.div_eq_inv_mul, ENNReal.inv_pow, mul_pow, ← pow_mul,
      mul_comm n 2, pow_mul, ← ENNReal.inv_pow]
    rw [show (2 : ℝ≥0∞)^2 = 4 by norm_num, ← one_div]
    ac_rfl
  have hh : dyadicBound F M n = (fun _ => (9/10 : ℝ)^n) +
      ((10/9 : ℝ)^3)^n • ∑ k ∈ range (M*2^n), (fun ξ => ‖F n k ξ‖^4) := by
    funext ξ
    simp [dyadicBound, Finset.sum_apply]
  rw [hh]
  apply (eLpNorm_add_le hp).trans
  rw [eLpNorm_const _ (ne_of_gt (zero_lt_one.trans_le hp))
    (IsProbabilityMeasure.ne_zero μ),
    measure_univ, ENNReal.one_rpow, mul_one, eLpNorm_const_smul]
  have hconst : ‖(9/10 : ℝ)^n‖ₑ = (9/10 : ℝ≥0∞)^n := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (by norm_num)]
    congr 1
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hcoef : ‖((10/9 : ℝ)^3)^n‖ₑ = (1000/729 : ℝ≥0∞)^n := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [show ((10/9 : ℝ)^3) = 1000/729 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [hconst,hcoef]
  apply add_le_add_right
  apply le_trans (b := (1000/729 : ℝ≥0∞)^n *
    ∑ k ∈ range (M*2^n), eLpNorm (fun ξ => ‖F n k ξ‖^4) p μ)
  · gcongr
    exact eLpNorm_sum_le hp
  simp only [hn, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  change (1000/729 : ℝ≥0∞)^n * ((M : ℝ≥0∞) * 2^n *
    ((v : ℝ≥0∞)^2 * ((1/4 : ℝ≥0∞)^n * C))) ≤ _
  have he : (500/729 : ℝ≥0∞) = (1000/729 : ℝ≥0∞) * 2 * (1/4) := by
    have hh' : (500/729 : ℝ≥0) = (1000/729 : ℝ≥0) * 2 * (1/4) := by norm_num
    have he' := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hh'
    simp only [ENNReal.coe_div (by norm_num : (729 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat,
      ENNReal.coe_mul, ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0), ENNReal.coe_one] at he'
    exact he'
  rw [he, mul_pow, mul_pow]
  change _ ≤ (M : ℝ≥0∞) * (v : ℝ≥0∞)^2 * C *
    ((1000/729 : ℝ≥0∞)^n * 2^n * (1/4 : ℝ≥0∞)^n)
  apply le_of_eq
  ac_rfl

theorem dyadicBound_summableLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : ℕ → ℕ → Ω → ℝ)
    (v : ℝ≥0) (hF : ∀ n k, HasLaw (F n k) (gaussianReal 0 (v / 2^n)) μ)
    (M : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) (hpt : p ≠ ∞) :
    ∑' n, eLpNorm (dyadicBound F M n) p μ ≠ ∞ := by
  apply ne_of_lt
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun n => bound_eLpNorm F v hF M n p hp))
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.tsum_geometric]
  apply ENNReal.add_lt_top.mpr
  constructor
  · apply ENNReal.inv_ne_top.mpr _ |>.lt_top
    exact ne_of_gt (tsub_pos_of_lt (ENNReal.div_lt_of_lt_mul (by norm_num)))
  · apply ENNReal.mul_lt_top
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp))
        (fourth_finite p hp hpt)
    · apply ENNReal.inv_ne_top.mpr _ |>.lt_top
      exact ne_of_gt (tsub_pos_of_lt (ENNReal.div_lt_of_lt_mul (by norm_num)))

/-- Summability of seminorms yields a pointwise sum in Lp. -/
theorem memLp_tsum_of_summable_eLpNorm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (F : ℕ → Ω → ℝ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hs : ∑' n, eLpNorm (F n) p μ ≠ ∞) :
    MemLp (fun ξ => ∑' n, F n ξ) p μ := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  have hm (n : ℕ) : MemLp (F n) p μ :=
    (ENNReal.le_tsum n).trans_lt hs.lt_top
  let G := fun n => (hm n).toLp (F n)
  have hG : ∑' n, ‖G n‖ₑ ≠ ∞ := by
    simpa only [G, Lp.enorm_toLp] using hs
  have h := Lp.coeFn_tsum hG
  have he : ∀ᵐ ξ ∂μ, ∀ n, G n ξ = F n ξ :=
    ae_all_iff.mpr fun n => (hm n).coeFn_toLp
  exact (memLp_congr_ae (h.trans (he.mono fun ξ hξ => by simp [hξ]))).mp
    (Lp.memLp (∑' n, G n))

end
end SigmaModel.EuclidNoiseProof
