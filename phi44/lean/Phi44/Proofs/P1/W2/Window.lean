module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! Weighted Fourier-window inequalities for `e.window` (paper lines 3370–3379). -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.W2

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Peetre's inequality for the squared Japanese bracket. -/
private theorem bracket_le (q p : E) :
    1 + ‖p‖ ^ 2 ≤ 2 * (1 + ‖q‖ ^ 2) * (1 + ‖q - p‖ ^ 2) := by
  have h : ‖p‖ ≤ ‖q‖ + ‖q - p‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le q (q - p)
  have hs := pow_le_pow_left₀ (norm_nonneg p) h 2
  nlinarith only [hs, sq_nonneg (‖q‖ - ‖q - p‖), sq_nonneg ‖q‖,
    sq_nonneg ‖q - p‖, mul_nonneg (sq_nonneg ‖q‖) (sq_nonneg ‖q - p‖)]

/-- The negative-order weight at `q` can be split into weights at `p` and `q - p`. -/
theorem peetreWeight {s : ℝ} (hs : 0 ≤ s) (q p : E) :
    (1 + ‖q‖ ^ 2) ^ (-s) ≤
      2 ^ s * (1 + ‖p‖ ^ 2) ^ (-s) * (1 + ‖q - p‖ ^ 2) ^ s := by
  have hp := Real.rpow_le_rpow (by positivity) (bracket_le q p) hs
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)] at hp
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  have hq : 0 < (1 + ‖q‖ ^ 2) ^ s := Real.rpow_pos_of_pos (by positivity) _
  have hp' : 0 < (1 + ‖p‖ ^ 2) ^ s := Real.rpow_pos_of_pos (by positivity) _
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_mul_eq_mul_div,
    div_le_div_iff₀ hq hp']
  linarith only [show (1 + ‖p‖ ^ 2) ^ s ≤
    (2 ^ s * (1 + ‖q - p‖ ^ 2) ^ s) * (1 + ‖q‖ ^ 2) ^ s by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hp]

private theorem weightedCauchySchwarz {ι : Type*} (I : Finset ι) (γ K : ι → ℂ) :
    ‖∑ i ∈ I, γ i * K i‖ ^ 2 ≤
      (∑ i ∈ I, ‖K i‖) * ∑ i ∈ I, ‖γ i‖ ^ 2 * ‖K i‖ := by
  have h : ‖∑ i ∈ I, γ i * K i‖ ≤ ∑ i ∈ I, ‖γ i‖ * ‖K i‖ := by
    simpa only [norm_mul] using norm_sum_le I (fun i => γ i * K i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (I.sum_sq_le_sum_mul_sum_of_sq_le_mul (fun _ _ => norm_nonneg _)
      (fun _ _ => by positivity) (fun i _ => by ring_nf; exact le_rfl))

/-- The factor `(1 + |q|²)^s` in the squared Sobolev norm. -/
@[expose] def windowWeight (s : ℝ) (q : E) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + ‖q‖ ^ 2) ^ s)

/-- The finite-sum window bound, in the Fourier variables of paper line 3375.
The two cutoff bounds from lines 3375 and 3379 are inputs here. -/
theorem windowFinset {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddRightInvariant]
    {s : ℝ} (hs : 0 ≤ s) (I : Finset ι) (γ : ι → ℂ) (p : ι → V)
    {K : V → ℂ} (hK : Measurable K) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ q, ∑ i ∈ I, ‖K (q - p i)‖ ≤ B) :
    ∫⁻ q, windowWeight (-s) q * ENNReal.ofReal (‖∑ i ∈ I, γ i * K (q - p i)‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (B * 2 ^ s) * (∫⁻ q, windowWeight s q * ‖K q‖ₑ ∂μ) *
        ∑ i ∈ I, ENNReal.ofReal (‖γ i‖ ^ 2) * windowWeight (-s) (p i) := by
  let a : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (B * 2 ^ s) *
    (ENNReal.ofReal (‖γ i‖ ^ 2) * windowWeight (-s) (p i))
  let f : V → ℝ≥0∞ := fun q => windowWeight s q * ‖K q‖ₑ
  have hf : Measurable f := by
    change Measurable fun q => ENNReal.ofReal ((1 + ‖q‖ ^ 2) ^ s) * ‖K q‖ₑ
    exact (by fun_prop : Measurable fun q : V => ENNReal.ofReal ((1 + ‖q‖ ^ 2) ^ s)).mul hK.enorm
  calc
    _ ≤ ∫⁻ q, ∑ i ∈ I, a i * f (q - p i) ∂μ := by
      apply lintegral_mono
      intro q
      have hw := (weightedCauchySchwarz I γ (fun i => K (q - p i))).trans
        (mul_le_mul_of_nonneg_right (hrow q) (by positivity))
      refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hw) _).trans ?_
      rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
        ← mul_assoc, Finset.mul_sum]
      · apply Finset.sum_le_sum
        intro i _
        have hp := ENNReal.ofReal_le_ofReal (peetreWeight hs q (p i))
        simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ s),
          ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ s * (1 + ‖p i‖ ^ 2) ^ (-s))] at hp
        change windowWeight (-s) q ≤ _ at hp
        rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_norm]
        calc
          _ ≤ (ENNReal.ofReal (2 ^ s) * windowWeight (-s) (p i) * windowWeight s (q - p i) *
              ENNReal.ofReal B) * (ENNReal.ofReal (‖γ i‖ ^ 2) * ‖K (q - p i)‖ₑ) := by
                gcongr
                exact hp
          _ = _ := by
            dsimp only [a, f]
            rw [ENNReal.ofReal_mul hB]
            ac_rfl
    _ = _ := by
      have hm (i : ι) : Measurable (fun q => a i * f (q - p i)) :=
        (hf.comp (measurable_id.sub_const _)).const_mul _
      rw [lintegral_finsetSum I (fun i _ => hm i), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hfi : Measurable (fun q => f (q - p i)) := hf.comp (measurable_id.sub_const _)
      rw [lintegral_const_mul _ hfi]
      have ht : ∫⁻ q, f (q - p i) ∂μ = ∫⁻ q, f q ∂μ := by
        simpa only [sub_eq_add_neg] using lintegral_add_right_eq_self (μ := μ) f (-p i)
      rw [ht]
      dsimp only [a]
      change _ = (ENNReal.ofReal (B * 2 ^ s) * (∫⁻ q, f q ∂μ)) *
        (ENNReal.ofReal (‖γ i‖ ^ 2) * windowWeight (-s) (p i))
      ac_rfl

open Filter Topology

/-- The window estimate for a countable Fourier series in the frequency
variables. Fatou's lemma passes the finite-window estimate to the series. -/
theorem windowTsum {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddRightInvariant]
    [Countable ι] {s : ℝ} (hs : 0 ≤ s) (γ : ι → ℂ) (p : ι → V)
    {K : V → ℂ} (hK : Measurable K) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ q (I : Finset ι), ∑ i ∈ I, ‖K (q - p i)‖ ≤ B)
    (hsum : ∀ q, Summable fun i => γ i * K (q - p i)) :
    ∫⁻ q, windowWeight (-s) q * ENNReal.ofReal (‖∑' i, γ i * K (q - p i)‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (B * 2 ^ s) * (∫⁻ q, windowWeight s q * ‖K q‖ₑ ∂μ) *
        ∑' i, ENNReal.ofReal (‖γ i‖ ^ 2) * windowWeight (-s) (p i) := by
  let F (I : Finset ι) (q : V) :=
    windowWeight (-s) q * ENNReal.ofReal (‖∑ i ∈ I, γ i * K (q - p i)‖ ^ 2)
  have hF (I : Finset ι) : Measurable (F I) := by
    change Measurable fun q => ENNReal.ofReal ((1 + ‖q‖ ^ 2) ^ (-s)) * _
    apply (by fun_prop : Measurable fun q : V => ENNReal.ofReal ((1 + ‖q‖ ^ 2) ^ (-s))).mul
    exact (Finset.measurable_sum _ fun i _ => (hK.comp (measurable_id.sub_const _)).const_mul _).norm
      |>.pow_const 2 |>.ennreal_ofReal
  have hlim q : liminf (fun I => F I q) atTop =
      windowWeight (-s) q * ENNReal.ofReal (‖∑' i, γ i * K (q - p i)‖ ^ 2) := by
    have h := (hsum q).hasSum
    have hc : Continuous (fun z : ℂ => windowWeight (-s) q * ENNReal.ofReal (‖z‖ ^ 2)) :=
      by
        unfold windowWeight
        simp_rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + ‖q‖ ^ 2) ^ (-s))]
        exact ENNReal.continuous_ofReal.comp (by fun_prop)
    exact ((hc.tendsto _).comp h).liminf_eq
  simp_rw [← hlim]
  refine (lintegral_liminf_le hF).trans ?_
  refine liminf_le_of_le (h := fun d hd => ?_)
  obtain ⟨I, hI⟩ := hd.exists
  exact hI.trans ((windowFinset (μ := μ) hs I γ p hK hB (fun q => hrow q I)).trans
    (mul_le_mul_right (ENNReal.sum_le_tsum I) _))

end Phi44.Proofs.W2
