module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Orthogonality in the forecast test

For Step 3 of the proof of Lemma 9.11, split the tests into classes in which
distinct members are orthogonal. Cauchy–Schwarz across the classes pays
one factor equal to the number of classes in the second moment.
-/

open Filter MeasureTheory ProbabilityTheory

namespace KPZ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem integral_sq_sum_of_orthogonal {J : Type*} {S : Finset J} {f : J → Ω → ℝ}
    (hf : ∀ j ∈ S, MemLp (f j) 2 P)
    (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (∫ ω, f i ω * f j ω ∂P) = 0) :
    (∫ ω, (∑ j ∈ S, f j ω) ^ 2 ∂P) = ∑ j ∈ S, ∫ ω, f j ω ^ 2 ∂P := by
  classical
  have hint (i : J) (hi : i ∈ S) :
      Integrable (fun ω => ∑ j ∈ S, f i ω * f j ω) P :=
    integrable_finsetSum _ fun j hj => (hf i hi).integrable_mul (hf j hj)
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ hint]
  apply Finset.sum_congr rfl
  intro i hi
  have hh (j : J) (hj : j ∈ S) : Integrable (fun ω => f i ω * f j ω) P :=
    (hf i hi).integrable_mul (hf j hj)
  rw [integral_finsetSum _ hh,
    Finset.sum_eq_single_of_mem i hi (fun j hj h => horth i hi j hj h.symm)]

/-- Bound a second moment by decomposing its sum into orthogonal classes. -/
public theorem forecastTwo_color_second {J C : Type*} [Fintype C] [DecidableEq C]
    {S : Finset J} (color : J → C) {f : J → Ω → ℝ}
    (hf : ∀ j ∈ S, MemLp (f j) 2 P)
    (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → color i = color j →
      (∫ ω, f i ω * f j ω ∂P) = 0) :
    (∫ ω, (∑ j ∈ S, f j ω) ^ 2 ∂P) ≤ (Fintype.card C : ℝ) *
      ∑ j ∈ S, ∫ ω, f j ω ^ 2 ∂P := by
  let T (c : C) := S.filter fun j => color j = c
  let V (c : C) (ω : Ω) := ∑ j ∈ T c, f j ω
  have hTm (c : C) {j : J} (hj : j ∈ T c) : j ∈ S := (Finset.mem_filter.mp hj).1
  have hV₂ (c : C) : MemLp (V c) 2 P :=
    memLp_finsetSum _ fun j hj => hf j (hTm c hj)
  have heq (ω : Ω) : ∑ c, V c ω = ∑ j ∈ S, f j ω := by
    exact (Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset C)) (g := color)
      (s := S) (fun _ _ => Finset.mem_univ _)) _
  have hb (ω : Ω) : (∑ j ∈ S, f j ω) ^ 2 ≤
      (Fintype.card C : ℝ) * ∑ c, V c ω ^ 2 := by
    rw [← heq]
    simpa only [Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun c => V c ω))
  have hs : MemLp (fun ω => ∑ j ∈ S, f j ω) 2 P := memLp_finsetSum _ hf
  have hv (c : C) : Integrable (fun ω => V c ω ^ 2) P := by
    simp_rw [pow_two]
    exact (hV₂ c).integrable_mul (hV₂ c)
  have hs₂ : Integrable (fun ω => (∑ j ∈ S, f j ω) ^ 2) P := by
    simp_rw [pow_two]
    exact hs.integrable_mul hs
  have H := integral_mono hs₂ ((integrable_finsetSum _ fun c _ => hv c).const_mul _) hb
  rw [integral_const_mul, integral_finsetSum _ fun c _ => hv c] at H
  refine H.trans_eq ?_
  congr 1
  calc
    _ = ∑ c, ∑ j ∈ T c, ∫ ω, f j ω ^ 2 ∂P := by
      apply Finset.sum_congr rfl
      intro c _
      apply integral_sq_sum_of_orthogonal (fun j hj => hf j (hTm c hj))
      intro i hi j hj hij
      exact horth i (hTm c hi) j (hTm c hj) hij
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    _ = _ := (Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset C)) (g := color)
      (s := S) (fun _ _ => Finset.mem_univ _)) _

/-- Pairing with a conditionally centred test yields zero for a variable
already measurable in the conditioning σ-field. -/
public theorem forecastTwo_centered_product {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {F V : Ω → ℝ} (hF : AEStronglyMeasurable[m] F μ)
    (hF₂ : MemLp F 2 μ) (hV₂ : MemLp V 2 μ) (hV : condExp m μ V =ᵐ[μ] 0) :
    ∫ ω, F ω * V ω ∂μ = 0 := by
  rw [← integral_condExp (f := fun ω => F ω * V ω) hm]
  have h0 : F * condExp m μ V =ᵐ[μ] (0 : Ω → ℝ) := by
    filter_upwards [hV] with ω hw
    simp only [Pi.mul_apply, hw, Pi.zero_apply, mul_zero]
  change (∫ ω, condExp m μ (F * V) ω ∂μ) = 0
  rw [integral_congr_ae ((condExp_mul_of_aestronglyMeasurable_left hF
    (hF₂.integrable_mul hV₂) (hV₂.integrable one_le_two)).trans h0)]
  exact integral_zero _ _

/-- Pair the height with a finite family of centred tests. -/
public theorem forecastTwo_color_covariance [IsProbabilityMeasure P]
    {J C : Type*} [Fintype C] [DecidableEq C]
    {S : Finset J} (color : J → C) {f : J → Ω → ℝ} {F : Ω → ℝ}
    (hF : MemLp F 2 P) (hf : ∀ j ∈ S, MemLp (f j) 2 P)
    (hmean : ∀ j ∈ S, ∫ ω, f j ω ∂P = 0)
    (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → color i = color j →
      (∫ ω, f i ω * f j ω ∂P) = 0) :
    (∑ j ∈ S, ∫ ω, F ω * f j ω ∂P) ≤ Real.sqrt (variance F P) *
      Real.sqrt ((Fintype.card C : ℝ) * ∑ j ∈ S, ∫ ω, f j ω ^ 2 ∂P) := by
  let G (ω : Ω) := F ω - ∫ w, F w ∂P
  let V (ω : Ω) := ∑ j ∈ S, f j ω
  have hG : MemLp G 2 P := hF.sub (memLp_const _)
  have hV : MemLp V 2 P := memLp_finsetSum _ hf
  have hU : (∫ ω, V ω ∂P) = 0 := by
    rw [show (∫ ω, V ω ∂P) = ∑ j ∈ S, ∫ ω, f j ω ∂P from
      integral_finsetSum _ fun j hj => (hf j hj).integrable one_le_two]
    exact Finset.sum_eq_zero hmean
  have heq : (∫ ω, G ω * V ω ∂P) = ∑ j ∈ S, ∫ ω, F ω * f j ω ∂P := by
    simp only [G, sub_mul]
    have hi : Integrable (fun ω => F ω * V ω) P := hF.integrable_mul hV
    rw [integral_sub hi ((hV.integrable one_le_two).const_mul _), integral_const_mul,
      hU, mul_zero, sub_zero]
    simp only [V, Finset.mul_sum]
    exact integral_finsetSum _ (fun j hj => show Integrable (fun ω => F ω * f j ω) P
      from hF.integrable_mul (hf j hj))
  have hholder : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hbound := integral_mul_norm_le_Lp_mul_Lq hholder
    (by simpa using hG : MemLp G (ENNReal.ofReal 2) P)
    (by simpa using hV : MemLp V (ENNReal.ofReal 2) P)
  have hcs : (∫ ω, G ω * V ω ∂P) ≤ Real.sqrt (variance F P) *
      Real.sqrt (∫ ω, V ω ^ 2 ∂P) := by
    rw [variance_eq_integral hF.aemeasurable]
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
    simpa only [← Real.sqrt_eq_rpow, G, Real.norm_eq_abs, Real.rpow_two, sq_abs, abs_mul] using hbound
  rw [← heq]
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (forecastTwo_color_second color hf horth)) (Real.sqrt_nonneg _))

end KPZ
