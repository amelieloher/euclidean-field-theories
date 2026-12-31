module

public import KPZ.Proofs.Sec09b.Partition.Lattice
import KPZ.Proofs.Sec09b.Partition.Counting
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.Linarith

/-!
# Weighted tail bound

Jensen's inequality for the weighted count in Step 1 of the proof of Lemma 9.19.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Partition

public theorem exp_integral_le_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (hm : Measurable f)
    {A : ℝ} (h : (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ) ≤ ENNReal.ofReal (Real.exp A)) :
    (∫ x, f x ∂μ) ≤ A := by
  have he : Integrable (fun x => Real.exp (f x)) μ := by
    refine ⟨hm.exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      h.trans_lt ENNReal.ofReal_lt_top
  have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) hf he
  apply Real.exp_le_exp.mp
  refine hJ.trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    he.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

/-- Bound for high segments in terms of the mean total length of the increments. -/
public theorem partition_weighted_tail {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {n : ℕ} (X : α → Fin (n + 1) → Plane)
    (hX : ∀ i, Measurable (fun ω => X ω i)) (hstart : ∀ᵐ ω ∂μ, X ω 0 = 0)
    {r : ℝ} (hr : 0 < r)
    (hinc : ∀ j : Fin n, Integrable (fun ω => ‖X ω j.succ - X ω j.castSucc‖) μ)
    (H : Fin n → Set α) (hH : ∀ j, MeasurableSet (H j))
    (E : Fin n → Option ((ℤ × ℤ) × (ℤ × ℤ)) → Set α)
    (hE : ∀ j, E j none = Set.univ) (hEm : ∀ j u, MeasurableSet (E j u))
    (hmark : ∀ᵐ ω ∂μ, ∀ j, ω ∈ H j →
      ω ∈ E j (some (boxIndex r (X ω j.castSucc), boxIndex r (X ω j.succ))))
    {p : ℝ} (hp : 0 ≤ p) {ζ : ℝ} (hζ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    (hprob : ∀ a : Fin n → Option ((ℤ × ℤ) × (ℤ × ℤ)), μ (⋂ j, E j (a j)) ≤
      ∏ j : Fin n, (a j).elim 1 (fun _ => ENNReal.ofReal p)) :
    Real.log 2 * (∑ j : Fin n, (μ (H j)).toReal) ≤
      ζ * (2 * n + 2 * (∑ j : Fin n, ∫ ω, ‖X ω j.succ - X ω j.castSucc‖ ∂μ) / r) +
        n * ((4 / ζ) ^ 4 * p) := by
  let I (j : Fin n) : α → ℝ := (H j).indicator (fun _ => 1)
  let N (ω : α) := ∑ j : Fin n, I j ω
  let D (j : Fin n) (ω : α) := ‖X ω j.succ - X ω j.castSucc‖
  let V (ω : α) := 2 * n + 2 * (∑ j : Fin n, D j ω) / r
  let f (ω : α) := Real.log 2 * N ω - ζ * V ω
  have hI (j : Fin n) : Integrable (I j) μ :=
    (integrable_const _).indicator (hH j)
  have hNI : Integrable N μ := integrable_finsetSum _ (fun j _ => hI j)
  have hVI : Integrable V μ := (integrable_const _).add
    (((integrable_finsetSum _ (fun j _ => hinc j)).const_mul 2).div_const r)
  have hf : Integrable f μ := (hNI.const_mul _).sub (hVI.const_mul _)
  have hm : Measurable f := by
    have hNm : Measurable N := Finset.measurable_sum _ fun j _ => measurable_const.indicator (hH j)
    have hDm (j : Fin n) : Measurable (D j) := ((hX _).sub (hX _)).norm
    have hVm : Measurable V := measurable_const.add
      (((Finset.measurable_sum _ fun j _ => hDm j).const_mul 2).div_const r)
    exact (hNm.const_mul _).sub (hVm.const_mul _)
  let y (ω : α) (j : Fin (n + 1)) := boxIndex r (X ω j)
  let w := latticeWeight ζ
  let W := ∑' b, w (0, 0) b
  have hW : W ≤ ENNReal.ofReal ((4 / ζ) ^ 2) := latticeWeight_sum_le hζ hζ₁
  have hcount := lintegral_partition_weight μ (latticeWeight_row ζ) (latticeWeight_triangle hζ.le)
    (latticeWeight_le_one hζ.le) (latticeWeight_self ζ) E hE hEm (ENNReal.ofReal p) hprob (0, 0) y
  have hpoint : ∀ᵐ ω ∂μ, ENNReal.ofReal (Real.exp (f ω)) ≤
      w (0, 0) (y ω 0) * (∏ j : Fin n, w (y ω j.castSucc) (y ω j.succ) *
        (1 + (E j (some (y ω j.castSucc, y ω j.succ))).indicator (fun _ => 1) ω)) := by
    filter_upwards [hstart, hmark] with ω hω hmarkω
    have hinit : y ω 0 = (0, 0) := by simp [y, hω, boxIndex]
    rw [hinit, show w (0, 0) (0, 0) = 1 from latticeWeight_self ζ _, one_mul]
    have hV : (∑ j : Fin n, latticeDistance (y ω j.castSucc) (y ω j.succ)) ≤ V ω := by
      calc
        _ ≤ ∑ j : Fin n, (2 + 2 * D j ω / r) := Finset.sum_le_sum fun j _ => by
          simpa only [D, norm_sub_rev] using
            latticeDistance_index_le hr (X ω j.castSucc) (X ω j.succ)
        _ = _ := by
          simp only [V, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
          ring
    have he (j : Fin n) : ENNReal.ofReal (Real.exp (Real.log 2 * I j ω)) ≤
        1 + (E j (some (y ω j.castSucc, y ω j.succ))).indicator (fun _ => 1) ω := by
      by_cases hj : ω ∈ H j
      · rw [show I j ω = 1 from Set.indicator_of_mem hj _, mul_one, Real.exp_log (by norm_num),
          Set.indicator_of_mem (hmarkω j hj)]
        norm_num
      · rw [show I j ω = 0 from Set.indicator_of_notMem hj _, mul_zero, Real.exp_zero,
          ENNReal.ofReal_one]
        exact le_add_of_nonneg_right zero_le
    calc
      _ ≤ ENNReal.ofReal (Real.exp (∑ j : Fin n,
          (-(ζ * latticeDistance (y ω j.castSucc) (y ω j.succ)) + Real.log 2 * I j ω))) := by
        apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        simp only [f, N, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
        linarith only [mul_le_mul_of_nonneg_left hV hζ.le]
      _ = ∏ j : Fin n, w (y ω j.castSucc) (y ω j.succ) *
          ENNReal.ofReal (Real.exp (Real.log 2 * I j ω)) := by
        rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        rfl
      _ ≤ _ := Finset.prod_le_prod fun j _ => mul_le_mul_of_nonneg_left (he j) zero_le
  have hfbound := (lintegral_mono_ae hpoint).trans hcount
  have he : (1 + W ^ 2 * ENNReal.ofReal p) ^ n ≤
      ENNReal.ofReal (Real.exp (n * ((4 / ζ) ^ 4 * p))) := by
    refine (pow_le_pow_left' (add_le_add_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left' hW 2) zero_le) 1) n).trans ?_
    have hK : 0 ≤ (4 / ζ) ^ 4 * p := by positivity
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← pow_mul,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) hK, ← ENNReal.ofReal_pow (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((4 / ζ) ^ 4 * p)]) _
  have hj := exp_integral_le_of_lintegral hf hm (hfbound.trans he)
  simp only [f, N, V, D, I, integral_sub (hNI.const_mul _) (hVI.const_mul _),
    integral_const_mul, integral_finsetSum _ (fun j _ => hI j), integral_indicator (hH _),
    measureReal_def, Measure.restrict_apply_univ, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one, integral_add (integrable_const _)
      (((integrable_finsetSum _ (fun j _ => hinc j)).const_mul 2).div_const r),
    integral_const, integral_div, integral_finsetSum _ (fun j _ => hinc j),
    sub_le_iff_le_add] at hj
  simpa only [one_mul, add_comm] using hj

end KPZ.Partition
