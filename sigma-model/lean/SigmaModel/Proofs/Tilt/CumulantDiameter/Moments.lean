module

public import SigmaModel.Proofs.Tilt.CumulantDiameter.Footprint
import Mathlib.Algebra.Order.Chebyshev

/-! Fixed-order moment bounds for `TiltCumulantDiameter`, P2:L5251. -/

public section

open Finset MeasureTheory SigmaModel.Tilt

namespace SigmaModel.TiltCumulantDiameter

/-- A continuous test on a compact space is integrable for every finite measure. -/
theorem integrable_continuous_compact {Ω E : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Pointwise estimate for the second moment of any subproduct of `p` factors. -/
theorem sq_norm_prod_le_sum_pow {ι : Type*} (s : Finset ι) (f : ι → ℂ) {p : ℕ}
    (hp : s.card ≤ p) :
    ‖∏ i ∈ s, f i‖ ^ 2 ≤ 1 + ∑ i ∈ s, ‖f i‖ ^ (2 * p) := by
  classical
  let T := insert (1 : ℝ) (s.image fun i => ‖f i‖)
  obtain ⟨R, hR, hmax⟩ := exists_max_image T id (show T.Nonempty from ⟨1, mem_insert_self _ _⟩)
  have h₁ : 1 ≤ R := hmax 1 (mem_insert_self _ _)
  have hpos : 0 ≤ R := by linarith
  have hf (i : ι) (hi : i ∈ s) : ‖f i‖ ≤ R :=
    hmax _ (mem_insert_of_mem (mem_image_of_mem _ hi))
  have hprod : ‖∏ i ∈ s, f i‖ ≤ R ^ s.card :=
    (Finset.norm_prod_le _ _).trans (by
      rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) hf)
  calc
    _ ≤ (R ^ s.card) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hprod _
    _ ≤ R ^ (2 * p) := by rw [← pow_mul, mul_comm s.card]; gcongr
    _ ≤ _ := by
      rcases mem_insert.mp hR with rfl | hR
      · simp only [one_pow, le_add_iff_nonneg_right]
        positivity
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hR
        have h := single_le_sum (f := fun i => ‖f i‖ ^ (2 * p)) (fun _ _ => by positivity) hi
        linarith

/-- Uniform moments of each microscopic linear test from the corresponding moments
of its block averages. -/
theorem integral_complexTest_pow_le {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m V : ℕ} {X : Ω → Site V V → Amb n}
    (hX : ∀ z, Continuous (fun q => X q z)) (L j : ℕ) (A : Finset (Site 0 0))
    (u : A × Fin n → ℂ) {U T : ℝ} (hU : 0 ≤ U) (hu : ∀ a, ‖u a‖ ≤ U)
    (x : Site m m) (k : ℕ) (hM : ∀ z, (∫ q, ‖X q z‖ ^ (k + 1) ∂μ) ≤ T) :
    let N := Fintype.card (A × Fin n)
    (∫ q, ‖complexTest L j A X u x q‖ ^ (k + 1) ∂μ) ≤
      U ^ (k + 1) * N ^ k * (N * max 0 T) := by
  let f (a : A × Fin n) (q : Ω) := ‖X q (placed L j x a.1)‖
  let N := Fintype.card (A × Fin n)
  let K := U ^ (k + 1) * (N : ℝ) ^ k
  have hfc (a : A × Fin n) : Continuous (fun q => f a q ^ (k + 1)) :=
    (hX _).norm.pow _
  have hf (q : Ω) : ‖complexTest L j A X u x q‖ ≤ U * ∑ a, f a q := by
    unfold complexTest profile
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
    rw [norm_mul, Complex.norm_real]
    apply mul_le_mul (hu a) _ (norm_nonneg _) hU
    exact PiLp.norm_apply_le (X q (placed L j x a.1)) a.2
  have hPow (q : Ω) : ‖complexTest L j A X u x q‖ ^ (k + 1) ≤
      K * ∑ a, f a q ^ (k + 1) := by
    calc
      _ ≤ (U * ∑ a, f a q) ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) (hf q) _
      _ = U ^ (k + 1) * (∑ a, f a q) ^ (k + 1) := mul_pow _ _ _
      _ ≤ _ := by
        dsimp [K, N]
        rw [mul_assoc, ← card_univ (α := A × Fin n)]
        exact mul_le_mul_of_nonneg_left
          (pow_sum_le_card_mul_sum_pow (fun a _ => norm_nonneg (X q (placed L j x a.1))) k)
          (by positivity)
  change _ ≤ K * (N * max 0 T)
  calc
    _ ≤ ∫ q, K * ∑ a, f a q ^ (k + 1) ∂μ := by
      exact integral_mono
        (integrable_continuous_compact
          ((continuous_complexTest hX L j A u x).norm.pow _))
        (integrable_continuous_compact (continuous_const.mul
          (continuous_finsetSum _ fun a _ => hfc a))) hPow
    _ ≤ _ := by
      rw [integral_const_mul,
        integral_finsetSum _ (fun a _ => integrable_continuous_compact (hfc a))]
      apply mul_le_mul_of_nonneg_left _ (by dsimp [K]; positivity)
      simpa [N] using
        (sum_le_sum (s := (univ : Finset (A × Fin n))) fun a _ =>
          (hM (placed L j x a.1)).trans (le_max_right 0 T))

/-- Uniform first and second moments for all subproducts from order-`2p` moments
of the individual factors. -/
theorem subproduct_moments {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} (Y : Fin p → Ω → ℂ) (hY : ∀ i, Continuous (Y i))
    {T : ℝ} (hT : 0 ≤ T) (hm : ∀ i, (∫ q, ‖Y i q‖ ^ (2 * p) ∂μ) ≤ T)
    (s : Finset (Fin p)) :
    let B := 1 + p * T
    let g := fun q => ∏ i ∈ s, Y i q
    Integrable g μ ∧ Integrable (fun q => ‖g q‖ ^ 2) μ ∧
      (∫ q, ‖g q‖ ^ 2 ∂μ) ≤ B ∧ ‖∫ q, g q ∂μ‖ ≤ 1 + B := by
  dsimp only
  let g := fun q => ∏ i ∈ s, Y i q
  have hc : Continuous g := continuous_finsetProd _ fun i _ => hY i
  have hg := integrable_continuous_compact (μ := μ) hc
  have h2 : Integrable (fun q => ‖g q‖ ^ 2) μ :=
    integrable_continuous_compact (hc.norm.pow 2)
  have hpow (i : Fin p) : Integrable (fun q => ‖Y i q‖ ^ (2 * p)) μ :=
    integrable_continuous_compact (μ := μ) ((hY i).norm.pow (2 * p))
  have hs : s.card ≤ p := by simpa using card_le_univ s
  have hsq : (∫ q, ‖g q‖ ^ 2 ∂μ) ≤ 1 + p * T := by
    calc
      _ ≤ ∫ q, 1 + ∑ i ∈ s, ‖Y i q‖ ^ (2 * p) ∂μ := integral_mono h2
        ((integrable_const _).add (integrable_finsetSum _ fun i _ => hpow i))
        (fun q => sq_norm_prod_le_sum_pow s (fun i => Y i q) hs)
      _ = 1 + ∑ i ∈ s, ∫ q, ‖Y i q‖ ^ (2 * p) ∂μ := by
        rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hpow i),
          integral_finsetSum _ (fun i _ => hpow i)]
        simp
      _ ≤ _ := by
        gcongr
        calc
          _ ≤ ∑ i ∈ s, T := sum_le_sum fun i _ => hm i
          _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr
  refine ⟨hg, h2, hsq, (norm_integral_le_integral_norm _).trans ?_⟩
  calc
    _ ≤ ∫ q, 1 + ‖g q‖ ^ 2 ∂μ := integral_mono hg.norm ((integrable_const _).add h2)
      (fun q => by nlinarith [sq_nonneg (‖g q‖ - 1)])
    _ ≤ _ := by rw [integral_add (integrable_const _) h2]; simpa using hsq

end SigmaModel.TiltCumulantDiameter
