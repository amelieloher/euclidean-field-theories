module

public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The capped-weight Chebyshev bound of Step 2 of the proof of Lemma 9.22. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace KPZ.IntervalLocal

variable {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem bounded_memLp {X : Ω → ℝ} (hX : Measurable X)
    (hX₀ : ∀ ω, 0 ≤ X ω) (hX₁ : ∀ ω, X ω ≤ 1) :
    MemLp X 2 P :=
  (memLp_const (1 : ℝ)).mono hX.aestronglyMeasurable (.of_forall fun ω => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hX₀ ω), abs_one] using hX₁ ω)

private theorem bounded_covariance {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hX₀ : ∀ ω, 0 ≤ X ω) (hX₁ : ∀ ω, X ω ≤ 1)
    (hY₀ : ∀ ω, 0 ≤ Y ω) (hY₁ : ∀ ω, Y ω ≤ 1) : cov[X, Y; P] ≤ 1 := by
  rw [covariance_eq_sub hX hY]
  have hmean : 0 ≤ (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) :=
    mul_nonneg (integral_nonneg hX₀) (integral_nonneg hY₀)
  have hmul := integral_mono (hX.integrable_mul hY) (integrable_const (1 : ℝ))
    (fun ω => (mul_le_mul_of_nonneg_right (hX₁ ω) (hY₀ ω)).trans (by simpa using hY₁ ω))
  simp only [integral_const, probReal_univ, one_smul] at hmul
  linarith only [hmul, hmean]

private theorem variance_capped (S : Finset ι) (near : ι → Finset ι) (N : ℕ)
    (hN : ∀ i, (near i).card ≤ N) (Z : ι → Ω → ℝ) (w : ι → ℝ) (cap : ℝ)
    (hcap : 0 ≤ cap) (hw₀ : ∀ i ∈ S, 0 ≤ w i) (hw₁ : ∀ i ∈ S, w i ≤ cap)
    (hZ : ∀ i ∈ S, MemLp (Z i) 2 P)
    (hZ₀ : ∀ i ∈ S, ∀ ω, 0 ≤ Z i ω) (hZ₁ : ∀ i ∈ S, ∀ ω, Z i ω ≤ 1)
    (hind : ∀ i ∈ S, ∀ j ∈ S, j ∉ near i → IndepFun (Z i) (Z j) P) :
    variance (fun ω => ∑ i ∈ S, w i * Z i ω) P ≤ N * cap * ∑ i ∈ S, w i := by
  classical
  have hW (i) (hi : i ∈ S) : MemLp (fun ω => w i * Z i ω) 2 P := (hZ i hi).const_mul _
  have hf : MemLp (fun ω => ∑ i ∈ S, w i * Z i ω) 2 P := by
    convert memLp_finsetSum' S hW using 1
    funext ω
    rw [Finset.sum_apply]
  rw [← covariance_self hf.aemeasurable, covariance_fun_sum_fun_sum' hW hW, mul_comm,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw₀ i hi)
  calc
    _ ≤ ∑ j ∈ S, if j ∈ near i then cap else 0 := by
      refine Finset.sum_le_sum fun j hj => ?_
      split
      · exact (mul_le_of_le_one_right (hw₀ j hj)
          (bounded_covariance (hZ i hi) (hZ j hj) (hZ₀ i hi) (hZ₁ i hi)
            (hZ₀ j hj) (hZ₁ j hj))).trans (hw₁ j hj)
      · rename_i hnot
        rw [(hind i hi j hj hnot).covariance_eq_zero (hZ i hi) (hZ j hj), mul_zero]
    _ = ((S.filter fun j => j ∈ near i).card : ℝ) * cap := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * cap :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast
        (Finset.card_le_card (fun j hj => (Finset.mem_filter.1 hj).2)).trans (hN i)) hcap

/-- If the sum of the capped weights over a finite set exceeds the threshold,
the weighted successes exceed half their mean lower bound with probability at least one half. -/
public theorem capped_trials (S : Finset ι) (near : ι → Finset ι) (N : ℕ)
    (hN : ∀ i, (near i).card ≤ N) (Z : ι → Ω → ℝ) (w : ι → ℝ)
    {cap τ κ : ℝ} (hcap : 0 ≤ cap) (hτ : 0 < τ) (hκ : 0 < κ)
    (hweights : τ < ∑ i ∈ S, w i)
    (hsmall : (N : ℝ) * cap ≤ κ ^ 2 * τ / 8)
    (hw₀ : ∀ i ∈ S, 0 ≤ w i) (hw₁ : ∀ i ∈ S, w i ≤ cap)
    (hZ : ∀ i ∈ S, Measurable (Z i))
    (hZ₀ : ∀ i ∈ S, ∀ ω, 0 ≤ Z i ω) (hZ₁ : ∀ i ∈ S, ∀ ω, Z i ω ≤ 1)
    (hmeans : ∀ i ∈ S, 0 < w i → κ ≤ ∫ ω, Z i ω ∂P)
    (hind : ∀ i ∈ S, ∀ j ∈ S, j ∉ near i → IndepFun (Z i) (Z j) P) :
    1 / 2 ≤ P.real {ω | κ * τ / 2 < ∑ i ∈ S, w i * Z i ω} := by
  let X (ω : Ω) := ∑ i ∈ S, w i * Z i ω
  let W := ∑ i ∈ S, w i
  have hW : 0 < W := hτ.trans hweights
  have hZLp i hi : MemLp (Z i) 2 P := bounded_memLp (hZ i hi) (hZ₀ i hi) (hZ₁ i hi)
  have hWLp i hi : MemLp (fun ω => w i * Z i ω) 2 P := (hZLp i hi).const_mul _
  have hX : MemLp X 2 P := by
    have hx : X = ∑ i ∈ S, (fun ω => w i * Z i ω) := by
      funext ω
      rw [Finset.sum_apply]
    rw [hx]
    exact memLp_finsetSum' S hWLp
  have hmean : κ * W ≤ ∫ ω, X ω ∂P := by
    rw [show (∫ ω, X ω ∂P) = ∑ i ∈ S, ∫ ω, w i * Z i ω ∂P from
      integral_finsetSum _ fun i hi => (hWLp i hi).integrable (by simp)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [integral_const_mul, mul_comm κ]
    rcases (hw₀ i hi).eq_or_lt with hz | hp
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (hmeans i hi hp) hp.le
  let Bad := {ω | X ω ≤ κ * τ / 2}
  have hB : MeasurableSet Bad := measurableSet_le
    (Finset.measurable_sum _ fun i hi => (hZ i hi).const_mul _) measurable_const
  have hsub : Bad ⊆ {ω | κ * W / 2 ≤ |X ω - ∫ w, X w ∂P|} := by
    intro ω hω
    change X ω ≤ κ * τ / 2 at hω
    have hh := mul_le_mul_of_nonneg_left hweights.le hκ.le
    exact (by linarith only [hmean, hω, hh] : κ * W / 2 ≤ -(X ω - ∫ w, X w ∂P)).trans
      (neg_le_abs _)
  have hvar := variance_capped S near N hN Z w cap hcap hw₀ hw₁ hZLp hZ₀ hZ₁ hind
  have hvar' : variance X P / (κ * W / 2) ^ 2 ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity)).2
    have hh := mul_le_mul_of_nonneg_right hsmall hW.le
    have hh' := mul_le_mul_of_nonneg_right hweights.le (show 0 ≤ κ ^ 2 * W by positivity)
    dsimp only [X] at *
    nlinarith only [hvar, hh, hh']
  have hb : P Bad ≤ ENNReal.ofReal (1 / 2) :=
    ((measure_mono hsub).trans (meas_ge_le_variance_div_sq hX (by positivity))).trans
      (ENNReal.ofReal_le_ofReal hvar')
  have hb' : P.real Bad ≤ 1 / 2 := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      ENNReal.toReal_mono (by simp) hb
  have he : Badᶜ = {ω | κ * τ / 2 < ∑ i ∈ S, w i * Z i ω} := by
    ext ω
    change (¬ X ω ≤ κ * τ / 2) ↔ κ * τ / 2 < X ω
    exact not_le
  rw [← he]
  rw [measureReal_compl hB, probReal_univ]
  linarith only [hb']

end KPZ.IntervalLocal
