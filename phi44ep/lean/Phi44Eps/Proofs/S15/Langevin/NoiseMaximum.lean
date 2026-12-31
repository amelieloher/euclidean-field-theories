module

public import Mathlib.Probability.BrownianMotion.Basic
import Phi44Eps.Proofs.Foundations.InteractionWeight.Chaining
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The expectation of the maximum of a Brownian motion

The maximum of `|B|` over `[0,T]` has a measurable majorant whose expectation is a finite number that depends only on `T` (`exists_maximum_bound`). In Step 2 of the proof of
Proposition 15.6 (`paper/phi44eps.tex`, lines 5698–5706) it bounds the noise at the sites outside a cube, uniformly in the torus. The chaining is that of
`Phi44Eps.Proofs.Foundations.InteractionWeight.Noise`, where the lemmas are private; they are repeated here.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Phi44Eps.Proofs.TorusLimit

/-! ### The fourth moment -/

private noncomputable def gaussFour : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (z ^ 4) ∂gaussianReal 0 1

private theorem gaussFour_lt_top : gaussFour < ⊤ := by
  have h := ((memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)).lintegral_lt_top
  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) h
  simp only [id, Real.norm_eq_abs, pow_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private theorem lintegral_pow_four_gaussian (v : ℝ≥0) :
    ∫⁻ z, ENNReal.ofReal (z ^ 4) ∂gaussianReal 0 v = ENNReal.ofReal ((v : ℝ) ^ 2) * gaussFour := by
  have h1 : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp
  rw [h1, lintegral_map (by fun_prop) (by fun_prop), gaussFour, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_pow, show (√(v : ℝ)) ^ 4 = (√(v : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt v.coe_nonneg]

/-! ### The majorant of the maximum -/

private noncomputable def scale (n : ℕ) : ℝ := (9 / 10) ^ n

private theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

/-- The bound for the increments of the path `b` on the `n`-th grid of `[0,T]`. -/
private noncomputable def levelBound (T : ℝ≥0) (n : ℕ) (b : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (scale n) + ENNReal.ofReal (scale n ^ 3)⁻¹ *
    ∑ k ∈ Finset.range (2 ^ n), ENNReal.ofReal ((b ((k + 1) * T / 2 ^ n) - b (k * T / 2 ^ n)) ^ 4)

private noncomputable def maxMajorant (T : ℝ≥0) (b : ℝ≥0 → ℝ) : ℝ≥0∞ := ∑' n, levelBound T n b

private theorem abs_le_scale (d : ℝ) {a : ℝ} (ha : 0 < a) : |d| ≤ a + (a ^ 3)⁻¹ * d ^ 4 := by
  have hd : 0 ≤ (a ^ 3)⁻¹ * d ^ 4 := by positivity
  rcases le_total |d| a with h | h
  · linarith
  · have h1 : a ^ 3 ≤ |d| ^ 3 := pow_le_pow_left₀ ha.le h 3
    have h2 : |d| ≤ (a ^ 3)⁻¹ * d ^ 4 := by
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), show d ^ 4 = |d| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
      calc |d| * a ^ 3 ≤ |d| * |d| ^ 3 := by gcongr
        _ = |d| ^ 4 := by ring
    linarith

private theorem abs_le_maxMajorant {b : ℝ≥0 → ℝ} (hb0 : b 0 = 0) (hc : Continuous b) {s T : ℝ≥0} (hs : s ≤ T) :
    ENNReal.ofReal |b s| ≤ maxMajorant T b := by
  refine DynWeight.abs_le_tsum hb0 hc (fun n k hk => ?_) hs
  refine (ENNReal.ofReal_le_ofReal (abs_le_scale _ (scale_pos n))).trans ?_
  have ha := scale_pos n
  rw [ENNReal.ofReal_add ha.le (by positivity), ENNReal.ofReal_mul (by positivity), levelBound]
  gcongr
  exact Finset.single_le_sum (f := fun k : ℕ => ENNReal.ofReal ((b ((k + 1) * T / 2 ^ n) - b (k * T / 2 ^ n)) ^ 4))
    (fun _ _ => zero_le) (Finset.mem_range.2 hk)

/-- The expectation of the majorant for a Brownian motion. -/
private noncomputable def maxBound (T : ℝ≥0) : ℝ≥0∞ :=
  ∑' n, (ENNReal.ofReal (scale n) + ENNReal.ofReal ((T : ℝ) ^ 2 * (500 / 729) ^ n) * gaussFour)

private theorem maxBound_lt_top (T : ℝ≥0) : maxBound T < ⊤ := by
  have h1 : Summable scale := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : Summable fun n : ℕ => (T : ℝ) ^ 2 * (500 / 729) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [maxBound, ENNReal.tsum_add, ENNReal.tsum_mul_right]
  exact ENNReal.add_lt_top.2 ⟨h1.tsum_ofReal_lt_top, ENNReal.mul_lt_top h2.tsum_ofReal_lt_top gaussFour_lt_top⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem aemeasurable_increment {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (s t : ℝ≥0) :
    AEMeasurable (fun ω => ENNReal.ofReal ((B s ω - B t ω) ^ 4)) P :=
  (((hB.aemeasurable s).sub (hB.aemeasurable t)).pow_const 4).ennreal_ofReal

omit [IsProbabilityMeasure P] in
private theorem aemeasurable_levelBound {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (T : ℝ≥0) (n : ℕ) :
    AEMeasurable (fun ω => levelBound T n fun t => B t ω) P :=
  ((Finset.aemeasurable_fun_sum _ fun _ _ => aemeasurable_increment hB _ _).const_mul _).const_add _

omit [IsProbabilityMeasure P] in
private theorem aemeasurable_maxMajorant {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (T : ℝ≥0) :
    AEMeasurable (fun ω => maxMajorant T fun t => B t ω) P :=
  AEMeasurable.tsum fun n => aemeasurable_levelBound hB T n

omit [IsProbabilityMeasure P] in
private theorem lintegral_increment {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (s d : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal ((B (s + d) ω - B s ω) ^ 4) ∂P = ENNReal.ofReal ((d : ℝ) ^ 2) * gaussFour := by
  have h := (hB.hasLaw_sub (s + d) s).lintegral_comp (f := fun z => ENNReal.ofReal (z ^ 4)) (by fun_prop)
  rw [lintegral_pow_four_gaussian] at h
  refine h.trans ?_
  congr 3
  simp

private theorem lintegral_levelBound {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (T : ℝ≥0) (n : ℕ) :
    ∫⁻ ω, levelBound T n (fun t => B t ω) ∂P = ENNReal.ofReal (scale n) + ENNReal.ofReal ((T : ℝ) ^ 2 * (500 / 729) ^ n) * gaussFour := by
  have hk (k : ℕ) : ∫⁻ ω, ENNReal.ofReal ((B ((k + 1) * T / 2 ^ n) ω - B (k * T / 2 ^ n) ω) ^ 4) ∂P =
      ENNReal.ofReal (((T : ℝ) / 2 ^ n) ^ 2) * gaussFour := by
    rw [show ((k : ℝ≥0) + 1) * T / 2 ^ n = k * T / 2 ^ n + T / 2 ^ n by ring, lintegral_increment hB]
    push_cast
    rfl
  unfold levelBound
  rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum' _ fun _ _ => aemeasurable_increment hB _ _, Finset.sum_congr rfl fun k _ => hk k, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, measure_univ, mul_one, ← mul_assoc, ← mul_assoc]
  congr 2
  have ha := scale_pos n
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : (500 / 729 : ℝ) ^ n * (scale n ^ 3 * 2 ^ n) = 1 := by
    rw [scale, ← pow_mul, mul_comm n 3, pow_mul, ← mul_pow, ← mul_pow]
    norm_num
  push_cast
  field_simp
  linear_combination (-(T : ℝ) ^ 2) * h1

private theorem lintegral_maxMajorant {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (T : ℝ≥0) :
    ∫⁻ ω, maxMajorant T (fun t => B t ω) ∂P = maxBound T := by
  unfold maxMajorant maxBound
  rw [lintegral_tsum fun n => aemeasurable_levelBound hB T n]
  exact tsum_congr fun n => lintegral_levelBound hB T n

/-- The maximum of a Brownian motion over `[0,T]` has a majorant whose expectation is bounded by a number that depends only on `T`. -/
theorem exists_maximum_bound (T : ℝ≥0) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ),
    IsBrownianReal B P → ∃ m : Ω → ℝ≥0∞, AEMeasurable m P ∧ ∫⁻ ω, m ω ∂P ≤ ENNReal.ofReal K ∧ ∀ᵐ ω ∂P, ∀ s ≤ T, ENNReal.ofReal |B s ω| ≤ m ω := by
  refine ⟨(maxBound T).toReal, ENNReal.toReal_nonneg, fun Ω _ P _ B hB => ⟨fun ω => maxMajorant T fun t => B t ω, aemeasurable_maxMajorant hB T, ?_, ?_⟩⟩
  · rw [lintegral_maxMajorant hB T, ENNReal.ofReal_toReal (maxBound_lt_top T).ne]
  · filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero] with ω hc h0 s hs
    exact abs_le_maxMajorant h0 hc hs

end Phi44Eps.Proofs.TorusLimit
